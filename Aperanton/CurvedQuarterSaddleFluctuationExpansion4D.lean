import Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D

set_option linter.style.header false

/-!
# Zero-`A_bg` Curved Plaquette Fluctuation Expansion, Covariant Wilson Equation-of-Motion
# Cancellation, and Exact `(1 / 8) * S_W(V)` Stapled-Wire Variance (`CQSF1`–`CQSF4`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 67 (`5030a89cca`), strictly before creating any file in `LEAN/`.
`W = 0` on classical unitary conjugation invariance of the Frobenius norm, discrete covariant
integration by parts on a torus, and Rademacher orthogonality over `{false, true}^3`.

## Contents

1. **`CQSF1`:** Exact zero-`A_bg` curved-background plaquette fluctuation two-sided expansion
   (`covPlaq_fluctuation_twoSided_expansion_noAbg`,
   `wilsonDeficit_fluctuation_twoSided_expansion_noAbg`) for every compact Lie group `G`, every
   faithful carrier `F`, and every background `U : Link4D N → G` (zero small-link `A_bg`
   hypothesis!), plus exact gauge invariance of `‖covPlaqCurl‖_F` and `covPlaqTadpole`
   (`covPlaqCurl_and_tadpole_gauge_inv`).
2. **`CQSF2`:** Exact discrete covariant Yang–Mills equation-of-motion operator `covWilsonEom`,
   exact integration-by-parts identity `wilsonCovTadpole_eq_sum_link_eom`, and cancellation of the
   `O(√δ_V)` Wilson linear tadpole to `O(η_g + δ_V)` on both `covSmoothQuarterConfig` and
   tree-fixed `covSmoothQuarterNonTree` (`covSmoothQuarter_wilsonCovTadpole_cancel_le`).
3. **`CQSF3`:** Exact non-Abelian `fwdTransPath` and `V(x, μ)` cancellation in `stapledPathHolonomy`
   (`covSmoothQuarter_stapledPath_exact_reduction`) and exact `(1 / 8) S_W(V) + O(|P_c| δ_V^{3/2})`
   stapled-wire variance at `covSmoothQuarterNonTree` on covariantly constant `V`
   (`covSmoothQuarter_stapledWireDeficit_eighth_le`).
   **`CQSF3a′`, `CQSF3b′`:** the two statements with a bound `η_g` of the covariant differences
   of the coarse curvature in the place of their constancy
   (`covSmoothQuarter_stapledPath_reduction_of_gradBound`,
   `covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound`): the forward transport of the
   next block, carried back by the coarse link, is within `8 * η_g` of the forward transport of
   the block; the Wilson character of a stapled path is within
   `8 * η_g * ‖ρ (E E') - 1‖ + (8 * η_g) ^ 2 / 2` of the one of the two exponentials along the
   coarse link; the stapled-wire deficit is within
   `400 * a * |P_c| * δ_V^{3/2} + a * |L_c| * (64 * η_g * sqrt (2 * δ_V) + 32 * η_g ^ 2)` of
   `(a / 8) * S_W(V)`.
4. **`CQSF4`:** Shifted-ball pullback via `faithfulNonTreeSaddlePullback` at
   `W_sad = covSmoothQuarterNonTree F hNf V`, local `Λᶜ` chart nesting (`fineCellSmallCutoff = 1`),
   two-sided zero-`A_bg` curved fine Wilson action envelope on the shifted ball, and exact
   `(β + a / 8) * S_W(V)` total bare+wire saddle action
   (`covSmoothQuarter_shiftedBall_pullback_and_action_envelope`).

## From which hypotheses

Each statement takes the hypotheses it names.  `CQSF2b` bounds the linear term under a bound
`η_g` of the covariant differences of the coarse curvature, a hypothesis; `CQSF3a`, `CQSF3b`
and `CQSF4` take `covCurvGrad F V z α a b = 0` at every site as a hypothesis; `CQSF3a′` and
`CQSF3b′` take the bound `frobNorm (covCurvGrad F V z α a b) ≤ η_g` in its place.  A lower bound of
the quadratic form `(1 / 2) ∑_p ‖covPlaqCurl F U_nt X_ζ p‖²` plus the stapled term, and the
Gaussian integral of the fluctuation, are not among the statements of this file.

## Origin

A text of the working directory of 2026-11-26, the fifteenth of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`CurvedQuarterSaddleFluctuationExpansion4D.lean`.  As found it did not compile (98 errors on
the repaired texts below it).  The repairs of 2026-12-14 (the scripts `chain_generic.cjs` to
`chain_generic8.cjs`, `chain_frob.cjs`, `chain_transplant.cjs`, `chain_warnfix.cjs`,
`chain15_fix1.cjs` to `chain15_fix7.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the Frobenius norm instances of
the library opened; in proof bodies: the product of two exponentials with every product
distributed, the two products of perturbed links through one stated identity, the square of a
sum of three matrices by its nine inner products, the conjugation step with the products of the
carrier written out, the shift bijection as a local definition, the sums over the ordered pairs
through the filter, the sign change of a sum under the flip of one parity through
`Finset.sum_equiv`, a Taylor comparison through the bound `(2 / 5) ‖X‖² ≤ δ_V`, a coefficient
bound through `√2 ≤ 3 / 2`, five private lemmas by the repaired proofs of the two texts below,
and the repairs that recur.  Statements: the private `repUnitary_cqsf` and `repUnits_cqsf` are
definitions (as found lemmas whose types are not propositions); every other statement is as
found.  `CQSF1a`, `CQSF1c` and `CQSF3b` are compiled with a budget of 1600000 heartbeats.
-/

set_option autoImplicit false

namespace Aperanton.CurvedQuarterSaddleFluctuationExpansion4D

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
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D

open scoped Matrix.Norms.Frobenius

noncomputable section

/-! ## Section 1 (`CQSF1`): Zero-`A_bg` Curved Plaquette Fluctuation Expansion -/

section CQSF1

private lemma abs_frobInner_le_mul_cqsf {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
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
    have hsimp : frobNorm B ^ 2 - t * frobInner A B -
          (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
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

/-- Right-multiplicative Lie-algebra perturbation `U e * expEucl (X e)` on `Link4D N → G`. -/
def rightExpPerturb
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    Link4D N → G := fun e ↦
  U e * (faithfulHomeomorph F).symm
    (expEucl (faithfulRange F) (isClosed_faithfulRange F) (X e))

/-- Parallel-transported covariant plaquette curl `Z₁ + Z₂ - Z₃ - Z₄` in the local site-`p.1`
    frame, with zero small-link `A_bg` requirement on `U`. -/
def covPlaqCurl
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (p : Plaquette4D N) : Matrix (Fin d) (Fin d) ℂ :=
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let y := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  let u₁ := U (y, μ)
  let u₂ := U (shiftSite4D y μ, ν)
  let u₃ := U (shiftSite4D y ν, μ)
  let u₄ := U (y, ν)
  let A : Link4D N → Matrix (Fin d) (Fin d) ℂ := fun e ↦ (chartToLie H hCl (X e)).1
  F.rep.ρ u₁ * A (y, μ) * F.rep.ρ u₁⁻¹ +
    F.rep.ρ (u₁ * u₂) * A (shiftSite4D y μ, ν) * F.rep.ρ (u₁ * u₂)⁻¹ -
    F.rep.ρ (u₄ * u₃) * A (shiftSite4D y ν, μ) * F.rep.ρ (u₄ * u₃)⁻¹ -
    F.rep.ρ u₄ * A (y, ν) * F.rep.ρ u₄⁻¹

/-- Local covariant linear tadpole `⟨ρ(P₀(p)) - 1, covPlaqCurl F U X p⟩_F` at plaquette `p`. -/
def covPlaqTadpole
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (p : Plaquette4D N) : ℝ :=
  frobInner (F.rep.ρ (plaquetteHolonomy4D U p) - 1) (covPlaqCurl F U X p)

/-- Torus-summed covariant Wilson linear tadpole `∑ p, covPlaqTadpole F U X p`. -/
def wilsonCovTadpole
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    ℝ :=
  ∑ p : Plaquette4D N, covPlaqTadpole F U X p

private def repUnitary_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private def repUnits_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
  ⟨F.rep.ρ g, F.rep.ρ g⁻¹,
    by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
    by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma rep_inv_eq_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma rep_conjTranspose_eq_inv_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    (F.rep.ρ g)ᴴ = F.rep.ρ g⁻¹ := by
  calc (F.rep.ρ g)ᴴ = (F.rep.ρ g)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (F.rep.ρ g)ᴴ * (F.rep.ρ g * F.rep.ρ g⁻¹) := by rw [(rep_inv_eq_cqsf F g).1]
    _ = ((F.rep.ρ g)ᴴ * F.rep.ρ g) * F.rep.ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * F.rep.ρ g⁻¹ := by rw [F.rep.ρ_conjTranspose_mul g]
    _ = F.rep.ρ g⁻¹ := Matrix.one_mul _

private lemma exp_conj_rep_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (F.rep.ρ h * M * F.rep.ρ h⁻¹) =
      F.rep.ρ h * NormedSpace.exp M * F.rep.ρ h⁻¹ :=
  Matrix.exp_units_conj (repUnits_cqsf F h) M

private lemma frobNorm_rep_mul_left_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_cqsf F g) A

private lemma frobNorm_rep_mul_right_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_cqsf F g)

private lemma frobNorm_rep_conj_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ h * A * F.rep.ρ h⁻¹) = frobNorm A := by
  rw [frobNorm_rep_mul_right_cqsf F _ h⁻¹, frobNorm_rep_mul_left_cqsf F h _]

private lemma frobInner_rep_conj_right_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h : G) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (F.rep.ρ h * B * F.rep.ρ h⁻¹) =
      frobInner (F.rep.ρ h⁻¹ * A * F.rep.ρ h) B := by
  unfold frobInner
  congr 1
  have h1 : (F.rep.ρ h⁻¹ * A * F.rep.ρ h)ᴴ = F.rep.ρ h⁻¹ * Aᴴ * F.rep.ρ h := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rep_conjTranspose_eq_inv_cqsf F h,
      rep_conjTranspose_eq_inv_cqsf F h⁻¹, inv_inv, Matrix.mul_assoc]
  rw [h1]
  calc Matrix.trace (Aᴴ * (F.rep.ρ h * B * F.rep.ρ h⁻¹))
      = Matrix.trace ((Aᴴ * F.rep.ρ h * B) * F.rep.ρ h⁻¹) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (F.rep.ρ h⁻¹ * (Aᴴ * F.rep.ρ h * B)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (F.rep.ρ h⁻¹ * Aᴴ * F.rep.ρ h * B) := by simp [Matrix.mul_assoc]

private lemma frobInner_rep_conj_both_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h : G) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (F.rep.ρ h * A * F.rep.ρ h⁻¹) (F.rep.ρ h * B * F.rep.ρ h⁻¹) =
      frobInner A B := by
  rw [frobInner_rep_conj_right_cqsf F h]
  have heq : F.rep.ρ h⁻¹ * (F.rep.ρ h * A * F.rep.ρ h⁻¹) * F.rep.ρ h = A := by
    calc F.rep.ρ h⁻¹ * (F.rep.ρ h * A * F.rep.ρ h⁻¹) * F.rep.ρ h
        = (F.rep.ρ h⁻¹ * F.rep.ρ h) * A * (F.rep.ρ h⁻¹ * F.rep.ρ h) := by simp [Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [(rep_inv_eq_cqsf F h).2]
      _ = A := by simp
  rw [heq]

private lemma frobInner_self_mul_skew_eq_zero_cqsf {d : ℕ}
    (Δ K : Matrix (Fin d) (Fin d) ℂ) (hskew : Kᴴ = -K) :
    frobInner Δ (K * Δ) = 0 := by
  have hre : frobInner Δ (K * Δ) = -frobInner Δ (K * Δ) := by
    unfold frobInner
    have hconj : (Δᴴ * (K * Δ))ᴴ = -(Δᴴ * (K * Δ)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hskew]
      simp [Matrix.mul_assoc]
    have htr : Matrix.trace (Δᴴ * (K * Δ)) = -(star (Matrix.trace (Δᴴ * (K * Δ)))) := by
      have h1 : Matrix.trace ((Δᴴ * (K * Δ))ᴴ) = star (Matrix.trace (Δᴴ * (K * Δ))) :=
        Matrix.trace_conjTranspose _
      rw [hconj, Matrix.trace_neg] at h1
      calc Matrix.trace (Δᴴ * (K * Δ))
          = -(-Matrix.trace (Δᴴ * (K * Δ))) := by abel
        _ = -(star (Matrix.trace (Δᴴ * (K * Δ)))) := by rw [h1]
    have hre1 := congrArg Complex.re htr
    simpa [Complex.neg_re, Complex.star_def, Complex.conj_re] using hre1
  linarith

private lemma exp_quad_rem_le_cqsf {d : ℕ} {M₀ : ℝ} (hM₀ : M₀ ≤ 1 / 8)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : frobNorm A ≤ M₀) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * frobNorm A ^ 2 ∧
    frobNorm (NormedSpace.exp A - 1) ≤ 2 * frobNorm A ∧
    frobNorm (A + (NormedSpace.exp A - 1 - A)) ≤ (5 / 4 : ℝ) * frobNorm A := by
  have hA_half : frobNorm A ≤ 1 / 2 := hA.trans (by linarith)
  have hA0 := frobNorm_nonneg A
  have hr : frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * frobNorm A ^ 2 := by
    have h := exp_sub_exp_sub_linear_bound A 0
    simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at h
    have hexp : Real.exp (frobNorm A) ≤ 2 := exp_le_two_of_le_half hA_half
    have hmul : frobNorm A * Real.exp (frobNorm A) * frobNorm A ≤ 2 * frobNorm A ^ 2 := by
      have h1 : frobNorm A * Real.exp (frobNorm A) ≤ 2 * frobNorm A := by nlinarith
      nlinarith
    exact h.trans hmul
  have hdev : frobNorm (NormedSpace.exp A - 1) ≤ 2 * frobNorm A :=
    frobNorm_exp_sub_one_le hA_half
  have hsq : frobNorm A ^ 2 ≤ (1 / 8 : ℝ) * frobNorm A := by
    have h1 := mul_le_mul_of_nonneg_right (hA.trans hM₀) hA0
    nlinarith
  have h54 : frobNorm (A + (NormedSpace.exp A - 1 - A)) ≤ (5 / 4 : ℝ) * frobNorm A :=
    (frobNorm_add_le A (NormedSpace.exp A - 1 - A)).trans (by linarith)
  exact ⟨hr, hdev, h54⟩

private lemma two_exp_mul_quad_cqsf {d : ℕ} {M₀ : ℝ} (hM₀ : M₀ ≤ 1 / 8)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℂ}
    (hZ₁ : frobNorm Z₁ ≤ M₀) (hZ₂ : frobNorm Z₂ ≤ M₀) :
    let r₁ := NormedSpace.exp Z₁ - 1 - Z₁
    let r₂ := NormedSpace.exp Z₂ - 1 - Z₂
    let q := r₁ + r₂ + (Z₁ + r₁) * (NormedSpace.exp Z₂ - 1)
    NormedSpace.exp Z₁ * NormedSpace.exp Z₂ = 1 + (Z₁ + Z₂) + q ∧
      frobNorm q ≤ 5 * (frobNorm Z₁ ^ 2 + frobNorm Z₂ ^ 2) := by
  intro r₁ r₂ q
  obtain ⟨hr₁, _, hxr₁⟩ := exp_quad_rem_le_cqsf hM₀ hZ₁
  obtain ⟨hr₂, hdev₂, _⟩ := exp_quad_rem_le_cqsf hM₀ hZ₂
  have heq : NormedSpace.exp Z₁ * NormedSpace.exp Z₂ = 1 + (Z₁ + Z₂) + q := by
    have he1 : NormedSpace.exp Z₁ = 1 + (Z₁ + r₁) := by dsimp [r₁]; abel
    have he2 : NormedSpace.exp Z₂ = 1 + (NormedSpace.exp Z₂ - 1) := by abel
    have hq : q = r₁ + (NormedSpace.exp Z₂ - 1 - Z₂) +
        (Z₁ + r₁) * (NormedSpace.exp Z₂ - 1) := rfl
    rw [hq]
    conv_lhs => rw [he1, he2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  have ht3 : frobNorm ((Z₁ + r₁) * (NormedSpace.exp Z₂ - 1)) ≤
      3 * (frobNorm Z₁ ^ 2 + frobNorm Z₂ ^ 2) := by
    have h1 := (frobNorm_mul_le (Z₁ + r₁) (NormedSpace.exp Z₂ - 1)).trans
      (mul_le_mul hxr₁ hdev₂ (frobNorm_nonneg _)
        (mul_nonneg (by norm_num) (frobNorm_nonneg Z₁)))
    nlinarith [sq_nonneg (frobNorm Z₁ - frobNorm Z₂)]
  have ha1 := frobNorm_add_le (r₁ + r₂) ((Z₁ + r₁) * (NormedSpace.exp Z₂ - 1))
  have ha2 := frobNorm_add_le r₁ r₂
  exact ⟨heq, by dsimp [q]; linarith⟩

set_option maxHeartbeats 1600000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CQSF1a` (`covPlaq_fluctuation_twoSided_expansion_noAbg`):**
    Exact zero-`A_bg` two-sided curved plaquette fluctuation expansion for ANY compact Lie group
    `G`, ANY faithful carrier `F`, and ANY background `U : Link4D N → G` (zero small-link `A_bg`
    assumption!): with `∀ p, frobNorm (ρ (plaquetteHolonomy4D U p) - 1) ≤ F_bg ≤ 1` and
    `∀ e, ‖X e‖ ≤ M₀ ≤ 1 / 8`,
    `|(D(U · e^X, p) - D(U, p)) - (covPlaqTadpole F U X p + (1 / 2) ‖covPlaqCurl F U X p‖²)| ≤
      40 * (F_bg + M₀) * (‖X_1‖² + ‖X_2‖² + ‖X_3‖² + ‖X_4‖²)`. -/
theorem covPlaq_fluctuation_twoSided_expansion_noAbg
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    {F_bg M₀ : ℝ} (hF_nn : 0 ≤ F_bg) (hF_le : F_bg ≤ 1)
    (hM₀_nn : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hF_bdd : ∀ q : Plaquette4D N, frobNorm (F.rep.ρ (plaquetteHolonomy4D U q) - 1) ≤ F_bg)
    (hX_bdd : ∀ e : Link4D N, ‖X e‖ ≤ M₀)
    (p : Plaquette4D N) :
    let y := p.1
    let μ := p.2.1.1
    let ν := p.2.1.2
    let S_sq := ‖X (y, μ)‖ ^ 2 + ‖X (shiftSite4D y μ, ν)‖ ^ 2 +
      ‖X (shiftSite4D y ν, μ)‖ ^ 2 + ‖X (y, ν)‖ ^ 2
    |(((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U X) p)) -
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) -
      (covPlaqTadpole F U X p + (1 / 2 : ℝ) * frobNorm (covPlaqCurl F U X p) ^ 2)| ≤
      40 * (F_bg + M₀) * S_sq := by
  intro y μ ν S_sq
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  set u₁ := U (y, μ)
  set u₂ := U (shiftSite4D y μ, ν)
  set u₃ := U (shiftSite4D y ν, μ)
  set u₄ := U (y, ν)
  let A : Link4D N → Matrix (Fin d) (Fin d) ℂ := fun e ↦ (chartToLie H hCl (X e)).1
  set Z₁ := F.rep.ρ u₁ * A (y, μ) * F.rep.ρ u₁⁻¹
  set Z₂ := F.rep.ρ (u₁ * u₂) * A (shiftSite4D y μ, ν) * F.rep.ρ (u₁ * u₂)⁻¹
  set Z₃ := F.rep.ρ (u₄ * u₃) * A (shiftSite4D y ν, μ) * F.rep.ρ (u₄ * u₃)⁻¹
  set Z₄ := F.rep.ρ u₄ * A (y, ν) * F.rep.ρ u₄⁻¹
  have hZ₁_norm : frobNorm Z₁ = ‖X (y, μ)‖ := by
    dsimp only [Z₁, A]; rw [frobNorm_rep_conj_cqsf F, frobNorm_chartToLie]
  have hZ₂_norm : frobNorm Z₂ = ‖X (shiftSite4D y μ, ν)‖ := by
    dsimp only [Z₂, A]; rw [frobNorm_rep_conj_cqsf F, frobNorm_chartToLie]
  have hZ₃_norm : frobNorm Z₃ = ‖X (shiftSite4D y ν, μ)‖ := by
    dsimp only [Z₃, A]; rw [frobNorm_rep_conj_cqsf F, frobNorm_chartToLie]
  have hZ₄_norm : frobNorm Z₄ = ‖X (y, ν)‖ := by
    dsimp only [Z₄, A]; rw [frobNorm_rep_conj_cqsf F, frobNorm_chartToLie]
  have hZ₁_le : frobNorm Z₁ ≤ M₀ := by rw [hZ₁_norm]; exact hX_bdd _
  have hZ₂_le : frobNorm Z₂ ≤ M₀ := by rw [hZ₂_norm]; exact hX_bdd _
  have hZ₃_le : frobNorm Z₃ ≤ M₀ := by rw [hZ₃_norm]; exact hX_bdd _
  have hZ₄_le : frobNorm Z₄ ≤ M₀ := by rw [hZ₄_norm]; exact hX_bdd _
  have hrep_exp : ∀ e : Link4D N,
      F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (X e))) = NormedSpace.exp (A e) :=
    fun e ↦ by
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (X e))
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
  -- Exact local site-`y` unitary identity for `frobNorm (ρ(P(U_X)) - 1)`.
  have hnorm_eq :
      frobNorm (F.rep.ρ (plaquetteHolonomy4D (rightExpPerturb F U X) p) - 1) =
      frobNorm (NormedSpace.exp Z₁ * NormedSpace.exp Z₂ * F.rep.ρ (plaquetteHolonomy4D U p) -
        NormedSpace.exp Z₄ * NormedSpace.exp Z₃) := by
    set g_f := rightExpPerturb F U X (y, μ) * rightExpPerturb F U X (shiftSite4D y μ, ν)
    set g_b := rightExpPerturb F U X (y, ν) * rightExpPerturb F U X (shiftSite4D y ν, μ)
    have hplaq_X : plaquetteHolonomy4D (rightExpPerturb F U X) p = g_f * g_b⁻¹ := by
      unfold plaquetteHolonomy4D; dsimp only [g_f, g_b, y, μ, ν]; group
    have hplaq_0 : plaquetteHolonomy4D U p = (u₁ * u₂) * (u₄ * u₃)⁻¹ := by
      unfold plaquetteHolonomy4D; dsimp only [u₁, u₂, u₃, u₄, y, μ, ν]; group
    have hprod : ∀ (a b : G) (P Q : Matrix (Fin d) (Fin d) ℂ),
        F.rep.ρ a * P * (F.rep.ρ b * Q) =
          (F.rep.ρ a * P * F.rep.ρ a⁻¹) * (F.rep.ρ (a * b) * Q * F.rep.ρ (a * b)⁻¹) *
            F.rep.ρ (a * b) := fun a b P Q ↦ by
      have h1 : F.rep.ρ a⁻¹ * F.rep.ρ a = 1 := (rep_inv_eq_cqsf F a).2
      have h2 : F.rep.ρ (a * b)⁻¹ * F.rep.ρ (a * b) = 1 := (rep_inv_eq_cqsf F (a * b)).2
      have h3 : F.rep.ρ (a * b) = F.rep.ρ a * F.rep.ρ b := F.rep.ρ_mul a b
      calc F.rep.ρ a * P * (F.rep.ρ b * Q)
          = F.rep.ρ a * P * ((F.rep.ρ a⁻¹ * F.rep.ρ a) * F.rep.ρ b * Q *
              (F.rep.ρ (a * b)⁻¹ * F.rep.ρ (a * b))) := by
            rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
        _ = (F.rep.ρ a * P * F.rep.ρ a⁻¹) * (F.rep.ρ (a * b) * Q * F.rep.ρ (a * b)⁻¹) *
              F.rep.ρ (a * b) := by
            rw [h3]; simp only [Matrix.mul_assoc]
    have hgf_mat : F.rep.ρ g_f = NormedSpace.exp Z₁ * NormedSpace.exp Z₂ * F.rep.ρ (u₁ * u₂) := by
      have hgf : g_f = u₁ * (faithfulHomeomorph F).symm (expEucl H hCl (X (y, μ))) *
          (u₂ * (faithfulHomeomorph F).symm (expEucl H hCl (X (shiftSite4D y μ, ν)))) := rfl
      have hz1 : NormedSpace.exp Z₁ = F.rep.ρ u₁ * NormedSpace.exp (A (y, μ)) * F.rep.ρ u₁⁻¹ :=
        exp_conj_rep_cqsf F u₁ (A (y, μ))
      have hz2 : NormedSpace.exp Z₂ = F.rep.ρ (u₁ * u₂) *
          NormedSpace.exp (A (shiftSite4D y μ, ν)) * F.rep.ρ (u₁ * u₂)⁻¹ :=
        exp_conj_rep_cqsf F (u₁ * u₂) (A (shiftSite4D y μ, ν))
      have hl : F.rep.ρ g_f = F.rep.ρ u₁ * NormedSpace.exp (A (y, μ)) *
          (F.rep.ρ u₂ * NormedSpace.exp (A (shiftSite4D y μ, ν))) := by
        rw [hgf, F.rep.ρ_mul, F.rep.ρ_mul u₁, F.rep.ρ_mul u₂, hrep_exp, hrep_exp]
      rw [hl, hz1, hz2]
      exact hprod u₁ u₂ _ _
    have hgb_mat : F.rep.ρ g_b = NormedSpace.exp Z₄ * NormedSpace.exp Z₃ * F.rep.ρ (u₄ * u₃) := by
      have hgb : g_b = u₄ * (faithfulHomeomorph F).symm (expEucl H hCl (X (y, ν))) *
          (u₃ * (faithfulHomeomorph F).symm (expEucl H hCl (X (shiftSite4D y ν, μ)))) := rfl
      have hz4 : NormedSpace.exp Z₄ = F.rep.ρ u₄ * NormedSpace.exp (A (y, ν)) * F.rep.ρ u₄⁻¹ :=
        exp_conj_rep_cqsf F u₄ (A (y, ν))
      have hz3 : NormedSpace.exp Z₃ = F.rep.ρ (u₄ * u₃) *
          NormedSpace.exp (A (shiftSite4D y ν, μ)) * F.rep.ρ (u₄ * u₃)⁻¹ :=
        exp_conj_rep_cqsf F (u₄ * u₃) (A (shiftSite4D y ν, μ))
      have hl : F.rep.ρ g_b = F.rep.ρ u₄ * NormedSpace.exp (A (y, ν)) *
          (F.rep.ρ u₃ * NormedSpace.exp (A (shiftSite4D y ν, μ))) := by
        rw [hgb, F.rep.ρ_mul, F.rep.ρ_mul u₄, F.rep.ρ_mul u₃, hrep_exp, hrep_exp]
      rw [hl, hz4, hz3]
      exact hprod u₄ u₃ _ _
    rw [hplaq_X, F.rep.ρ_mul]
    have hstep1 : F.rep.ρ g_f * F.rep.ρ g_b⁻¹ - 1 =
        (F.rep.ρ g_f - F.rep.ρ g_b) * F.rep.ρ g_b⁻¹ := by
      rw [Matrix.sub_mul, (rep_inv_eq_cqsf F g_b).1]
    rw [hstep1, frobNorm_rep_mul_right_cqsf F _ g_b⁻¹,
      ← frobNorm_rep_mul_right_cqsf F (F.rep.ρ g_f - F.rep.ρ g_b) (u₄ * u₃)⁻¹]
    have hfin : (F.rep.ρ g_f - F.rep.ρ g_b) * F.rep.ρ (u₄ * u₃)⁻¹ =
        NormedSpace.exp Z₁ * NormedSpace.exp Z₂ * F.rep.ρ (plaquetteHolonomy4D U p) -
          NormedSpace.exp Z₄ * NormedSpace.exp Z₃ := by
      rw [Matrix.sub_mul, hgf_mat, hgb_mat, hplaq_0, F.rep.ρ_mul (u₁ * u₂) (u₄ * u₃)⁻¹,
        Matrix.mul_assoc (NormedSpace.exp Z₄ * NormedSpace.exp Z₃),
        (rep_inv_eq_cqsf F (u₄ * u₃)).1, Matrix.mul_one,
        Matrix.mul_assoc (NormedSpace.exp Z₁ * NormedSpace.exp Z₂)]
    rw [hfin]
  -- Expand using `two_exp_mul_quad_cqsf`.
  obtain ⟨hf_eq, hqf_le⟩ := two_exp_mul_quad_cqsf hM₀_le hZ₁_le hZ₂_le
  obtain ⟨hb_eq, hqb_le⟩ := two_exp_mul_quad_cqsf hM₀_le hZ₄_le hZ₃_le
  set q_f := (NormedSpace.exp Z₁ - 1 - Z₁) + (NormedSpace.exp Z₂ - 1 - Z₂) +
    (Z₁ + (NormedSpace.exp Z₁ - 1 - Z₁)) * (NormedSpace.exp Z₂ - 1)
  set q_b := (NormedSpace.exp Z₄ - 1 - Z₄) + (NormedSpace.exp Z₃ - 1 - Z₃) +
    (Z₄ + (NormedSpace.exp Z₄ - 1 - Z₄)) * (NormedSpace.exp Z₃ - 1)
  set P₀ := F.rep.ρ (plaquetteHolonomy4D U p)
  set Δ₀ := P₀ - 1
  set C := covPlaqCurl F U X p
  set R_lin := (Z₁ + Z₂) * Δ₀
  set R_q := q_f * P₀ - q_b
  set R := R_lin + R_q
  have hP0_eq : P₀ = 1 + Δ₀ := by dsimp only [Δ₀]; abel
  have hC_eq : C = Z₁ + Z₂ - Z₃ - Z₄ := rfl
  have htot : NormedSpace.exp Z₁ * NormedSpace.exp Z₂ * P₀ -
      NormedSpace.exp Z₄ * NormedSpace.exp Z₃ = Δ₀ + C + R := by
    have hR : R = (Z₁ + Z₂) * Δ₀ + (q_f * P₀ - q_b) := rfl
    have h1 : (1 + (Z₁ + Z₂) + q_f) * P₀ = P₀ + (Z₁ + Z₂) * P₀ + q_f * P₀ := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
    have h2 : (Z₁ + Z₂) * P₀ = (Z₁ + Z₂) + (Z₁ + Z₂) * Δ₀ := by
      rw [hP0_eq, Matrix.mul_add, Matrix.mul_one]
    rw [hf_eq, hb_eq, hC_eq, hR, h1, h2, hP0_eq]
    abel
  -- Exact vanishing of `⟨Δ₀, (Z₁ + Z₂) * Δ₀⟩ = 0` since `Z₁ + Z₂` is skew-Hermitian.
  have hZ12_skew : (Z₁ + Z₂)ᴴ = -(Z₁ + Z₂) := by
    have hsk : ∀ (g : G) (e : Link4D N),
        (F.rep.ρ g * A e * F.rep.ρ g⁻¹)ᴴ = -(F.rep.ρ g * A e * F.rep.ρ g⁻¹) := fun g e ↦ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rep_conjTranspose_eq_inv_cqsf F g⁻¹,
        inv_inv, rep_conjTranspose_eq_inv_cqsf F g, (chartToLie H hCl (X e)).2.1]
      simp [Matrix.mul_assoc]
      rfl
    rw [Matrix.conjTranspose_add, hsk, hsk, neg_add]
  have hRlin_orth : frobInner Δ₀ R_lin = 0 :=
    frobInner_self_mul_skew_eq_zero_cqsf Δ₀ (Z₁ + Z₂) hZ12_skew
  -- Norm bounds on `Δ₀`, `C`, `R_lin`, `R_q`, `R`.
  have hΔ_le : frobNorm Δ₀ ≤ F_bg := hF_bdd p
  have hS_eq : frobNorm Z₁ ^ 2 + frobNorm Z₂ ^ 2 + frobNorm Z₃ ^ 2 + frobNorm Z₄ ^ 2 = S_sq := by
    dsimp only [S_sq]; rw [hZ₁_norm, hZ₂_norm, hZ₃_norm, hZ₄_norm]
  have hS_nn : 0 ≤ S_sq := by dsimp only [S_sq]; positivity
  have hS_le_M : S_sq ≤ 4 * M₀ ^ 2 := by
    dsimp only [S_sq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hX_bdd (y, μ)) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hX_bdd (shiftSite4D y μ, ν)) 2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hX_bdd (shiftSite4D y ν, μ)) 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hX_bdd (y, ν)) 2
    linarith
  set D_Z := frobNorm Z₁ + frobNorm Z₂ + frobNorm Z₃ + frobNorm Z₄
  have hDZ_nn : 0 ≤ D_Z := by
    dsimp only [D_Z]; linarith [frobNorm_nonneg Z₁, frobNorm_nonneg Z₂,
      frobNorm_nonneg Z₃, frobNorm_nonneg Z₄]
  have hDZ_sq : D_Z ^ 2 ≤ 4 * S_sq := by
    rw [← hS_eq]; dsimp only [D_Z]
    nlinarith [sq_nonneg (frobNorm Z₁ - frobNorm Z₂), sq_nonneg (frobNorm Z₁ - frobNorm Z₃),
      sq_nonneg (frobNorm Z₁ - frobNorm Z₄), sq_nonneg (frobNorm Z₂ - frobNorm Z₃),
      sq_nonneg (frobNorm Z₂ - frobNorm Z₄), sq_nonneg (frobNorm Z₃ - frobNorm Z₄)]
  have hDZ_M : D_Z ≤ 4 * M₀ := by dsimp only [D_Z]; linarith
  have hC_le_DZ : frobNorm C ≤ D_Z := by
    rw [hC_eq]; dsimp only [D_Z]
    linarith [frobNorm_sub_le (Z₁ + Z₂ - Z₃) Z₄, frobNorm_sub_le (Z₁ + Z₂) Z₃,
      frobNorm_add_le Z₁ Z₂]
  have hRlin_le : frobNorm R_lin ≤ D_Z * F_bg := by
    dsimp only [R_lin]
    have h1 := (frobNorm_mul_le (Z₁ + Z₂) Δ₀).trans
      (mul_le_mul ((frobNorm_add_le Z₁ Z₂).trans (by
        dsimp only [D_Z]; linarith [frobNorm_nonneg Z₃, frobNorm_nonneg Z₄]))
        hΔ_le (frobNorm_nonneg _) hDZ_nn)
    exact h1
  have hRq_le : frobNorm R_q ≤ 5 * S_sq := by
    dsimp only [R_q]
    have h1 := frobNorm_sub_le (q_f * P₀) q_b
    have h2 : frobNorm (q_f * P₀) = frobNorm q_f :=
      frobNorm_rep_mul_right_cqsf F q_f (plaquetteHolonomy4D U p)
    rw [h2] at h1
    rw [← hS_eq]; linarith
  have hΔRq : |frobInner Δ₀ R_q| ≤ 5 * F_bg * S_sq :=
    (abs_frobInner_le_mul_cqsf Δ₀ R_q).trans
      ((mul_le_mul hΔ_le hRq_le (frobNorm_nonneg _) hF_nn).trans_eq (by ring))
  have hCRlin : |frobInner C R_lin| ≤ 4 * F_bg * S_sq := by
    have h1 := (abs_frobInner_le_mul_cqsf C R_lin).trans
      (mul_le_mul hC_le_DZ hRlin_le (frobNorm_nonneg _) hDZ_nn)
    have h2 : D_Z * (D_Z * F_bg) = D_Z ^ 2 * F_bg := by ring
    rw [h2] at h1
    exact h1.trans (by nlinarith)
  have hCRq : |frobInner C R_q| ≤ 20 * M₀ * S_sq := by
    have h1 := (abs_frobInner_le_mul_cqsf C R_q).trans
      (mul_le_mul (hC_le_DZ.trans hDZ_M) hRq_le (frobNorm_nonneg _) (by positivity))
    exact h1.trans_eq (by ring)
  have hR_sq : (1 / 2 : ℝ) * frobNorm R ^ 2 ≤ (4 * F_bg + 13 * M₀) * S_sq := by
    have hR_tri : frobNorm R ≤ D_Z * F_bg + 5 * S_sq :=
      (frobNorm_add_le R_lin R_q).trans (by linarith)
    have hsq1 : frobNorm R ^ 2 ≤ (D_Z * F_bg + 5 * S_sq) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hR_tri 2
    have hsq2 : (D_Z * F_bg + 5 * S_sq) ^ 2 ≤ 2 * (D_Z * F_bg) ^ 2 + 2 * (5 * S_sq) ^ 2 := by
      nlinarith [sq_nonneg (D_Z * F_bg - 5 * S_sq)]
    have ht1 : (D_Z * F_bg) ^ 2 ≤ 4 * F_bg * S_sq := by
      have hF2 : F_bg ^ 2 ≤ F_bg := by nlinarith
      have h1 : (D_Z * F_bg) ^ 2 = D_Z ^ 2 * F_bg ^ 2 := by ring
      rw [h1]
      exact (mul_le_mul hDZ_sq hF2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : 25 * S_sq ^ 2 ≤ 13 * M₀ * S_sq := by
      have hM2 : 100 * M₀ ^ 2 ≤ 13 * M₀ := by nlinarith
      have h1 : 25 * S_sq ^ 2 = (25 * S_sq) * S_sq := by ring
      rw [h1]
      have h2 : 25 * S_sq ≤ 13 * M₀ := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 hS_nn
    linarith
  -- Assemble the exact Wilson deficit difference identity.
  have hid_X := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
    (plaquetteHolonomy4D (rightExpPerturb F U X) p)
  have hid_0 := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (plaquetteHolonomy4D U p)
  rw [hs1] at hid_X hid_0
  rw [hid_X, hid_0, hnorm_eq, htot]
  have hexp_sq :
      (1 / 2 : ℝ) * frobNorm (Δ₀ + C + R) ^ 2 - (1 / 2 : ℝ) * frobNorm Δ₀ ^ 2 -
        (covPlaqTadpole F U X p + (1 / 2 : ℝ) * frobNorm C ^ 2) =
      frobInner Δ₀ R_q + frobInner C R_lin + frobInner C R_q + (1 / 2 : ℝ) * frobNorm R ^ 2 := by
    have htad : covPlaqTadpole F U X p = frobInner Δ₀ C := rfl
    have hRsplit : R = R_lin + R_q := rfl
    have hΔR : frobInner Δ₀ R = frobInner Δ₀ R_q := by
      rw [hRsplit, frobInner_add_right, hRlin_orth, zero_add]
    have hCR : frobInner C R = frobInner C R_lin + frobInner C R_q := by
      rw [hRsplit, frobInner_add_right]
    have hexp : frobNorm (Δ₀ + C + R) ^ 2 =
        frobNorm Δ₀ ^ 2 + frobNorm C ^ 2 + frobNorm R ^ 2 +
          2 * frobInner Δ₀ C + 2 * frobInner Δ₀ R + 2 * frobInner C R := by
      rw [← frobInner_self_eq_frobNorm_sq (Δ₀ + C + R), ← frobInner_self_eq_frobNorm_sq Δ₀,
        ← frobInner_self_eq_frobNorm_sq C, ← frobInner_self_eq_frobNorm_sq R,
        frobInner_add_left (Δ₀ + C) R (Δ₀ + C + R), frobInner_add_right (Δ₀ + C) (Δ₀ + C) R,
        frobInner_add_right R (Δ₀ + C) R, frobInner_add_left Δ₀ C (Δ₀ + C),
        frobInner_add_right Δ₀ Δ₀ C, frobInner_add_right C Δ₀ C, frobInner_add_left Δ₀ C R,
        frobInner_add_right R Δ₀ C, frobInner_symm C Δ₀, frobInner_symm R Δ₀, frobInner_symm R C]
      ring
    rw [htad, hexp, hΔR, hCR]; ring
  rw [hexp_sq]
  have h1 := abs_le.mp hΔRq
  have h2 := abs_le.mp hCRlin
  have h3 := abs_le.mp hCRq
  have hR_nn : 0 ≤ (1 / 2 : ℝ) * frobNorm R ^ 2 := by positivity
  have hFS : 0 ≤ F_bg * S_sq := mul_nonneg hF_nn hS_nn
  have hMS : 0 ≤ M₀ * S_sq := mul_nonneg hM₀_nn hS_nn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_plaq_four_norm_sq_cqsf {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (f : Link4D N → ℝ) :
    (∑ p : Plaquette4D N,
      (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) =
      6 * ∑ e : Link4D N, f e := by
  have hshift_sum : ∀ (μ ν : Fin 4),
      (∑ y : Site4D N, f (shiftSite4D y μ, ν)) = ∑ y : Site4D N, f (y, ν) := fun μ ν ↦ by
    let sh : Site4D N ≃ Site4D N :=
      { toFun := fun y ↦ shiftSite4D y μ
        invFun := fun y ↦ Function.update y μ (y μ - 1)
        left_inv := fun y ↦ by
          funext ρ; by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h]
        right_inv := fun y ↦ by
          funext ρ; by_cases h : ρ = μ
          · subst h; simp [shiftSite4D]
          · simp [shiftSite4D, h] }
    exact Equiv.sum_comp sh (fun y : Site4D N ↦ f (y, ν))
  unfold Plaquette4D
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ y : Site4D N,
        (f (y, pq.1.1) + f (shiftSite4D y pq.1.1, pq.1.2) +
          f (shiftSite4D y pq.1.2, pq.1.1) + f (y, pq.1.2))) =
      2 * (∑ x : Site4D N, f (x, pq.1.1)) + 2 * (∑ x : Site4D N, f (x, pq.1.2)) := fun pq ↦ by
    simp only [Finset.sum_add_distrib, hshift_sum]; ring
  simp_rw [hinner]
  have h6 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (2 * (∑ x : Site4D N, f (x, pq.1.1)) + 2 * (∑ x : Site4D N, f (x, pq.1.2)))) =
      6 * ∑ μ : Fin 4, ∑ x : Site4D N, f (x, μ) := by
    let g : Fin 4 → ℝ := fun μ ↦ ∑ x : Site4D N, f (x, μ)
    change (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (2 * g pq.1.1 + 2 * g pq.1.2)) =
      6 * ∑ μ : Fin 4, g μ
    have hsub : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (2 * g pq.1.1 + 2 * g pq.1.2)) =
        ∑ x ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2), (2 * g x.1 + 2 * g x.2) :=
      (Finset.sum_subtype (p := fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) (fun p ↦ by simp)
        (fun p ↦ 2 * g p.1 + 2 * g p.2)).symm
    rw [hsub]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  rw [h6]
  unfold Link4D
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **`CQSF1b` (`wilsonDeficit_fluctuation_twoSided_expansion_noAbg`):**
    Torus-summed zero-`A_bg` two-sided curved Wilson deficit fluctuation expansion:
    `|(S_W(U · e^X) - S_W(U)) - (wilsonCovTadpole F U X + (1 / 2) ∑_p ‖covPlaqCurl F U X p‖²)| ≤
      240 * (F_bg + M₀) * ∑ e, ‖X e‖²`. -/
theorem wilsonDeficit_fluctuation_twoSided_expansion_noAbg
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    {F_bg M₀ : ℝ} (hF_nn : 0 ≤ F_bg) (hF_le : F_bg ≤ 1)
    (hM₀_nn : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hF_bdd : ∀ q : Plaquette4D N, frobNorm (F.rep.ρ (plaquetteHolonomy4D U q) - 1) ≤ F_bg)
    (hX_bdd : ∀ e : Link4D N, ‖X e‖ ≤ M₀) :
    |((∑ p : Plaquette4D N,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U X) p))) -
      (∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) -
      (wilsonCovTadpole F U X +
        (1 / 2 : ℝ) * ∑ p : Plaquette4D N, frobNorm (covPlaqCurl F U X p) ^ 2)| ≤
      240 * (F_bg + M₀) * ∑ e : Link4D N, ‖X e‖ ^ 2 := by
  unfold wilsonCovTadpole
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ p : Plaquette4D N,
          |(((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U X) p)) -
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) -
            (covPlaqTadpole F U X p + (1 / 2 : ℝ) * frobNorm (covPlaqCurl F U X p) ^ 2)|)
      ≤ ∑ p : Plaquette4D N,
          40 * (F_bg + M₀) * (‖X (p.1, p.2.1.1)‖ ^ 2 + ‖X (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ ^ 2 +
            ‖X (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ ^ 2 + ‖X (p.1, p.2.1.2)‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦
          covPlaq_fluctuation_twoSided_expansion_noAbg F U X hF_nn hF_le hM₀_nn hM₀_le hF_bdd
            hX_bdd p
    _ = 40 * (F_bg + M₀) * (6 * ∑ e : Link4D N, ‖X e‖ ^ 2) := by
        rw [← Finset.mul_sum, sum_plaq_four_norm_sq_cqsf (fun e ↦ ‖X e‖ ^ 2)]
    _ = 240 * (F_bg + M₀) * ∑ e : Link4D N, ‖X e‖ ^ 2 := by ring

set_option maxHeartbeats 1600000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CQSF1c` (`covPlaqCurl_and_tadpole_gauge_inv`):**
    Exact gauge covariance of `covPlaqCurl` and exact gauge invariance of `‖covPlaqCurl‖_F` and
    `covPlaqTadpole` under arbitrary gauge transformations `U' = gaugeTransform4D g U` with
    endpoint-`Ad_g`-conjugated fluctuations `X'`. -/
theorem covPlaqCurl_and_tadpole_gauge_inv
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (g : Site4D N → G) (U : Link4D N → G)
    (X X' : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (hX' : ∀ e : Link4D N,
      (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X' e)).1 =
        F.rep.ρ (g (shiftSite4D e.1 e.2)) *
          (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 *
          F.rep.ρ (g (shiftSite4D e.1 e.2))⁻¹)
    (p : Plaquette4D N) :
    covPlaqCurl F (gaugeTransform4D g U) X' p =
      F.rep.ρ (g p.1) * covPlaqCurl F U X p * F.rep.ρ (g p.1)⁻¹ ∧
    frobNorm (covPlaqCurl F (gaugeTransform4D g U) X' p) = frobNorm (covPlaqCurl F U X p) ∧
    covPlaqTadpole F (gaugeTransform4D g U) X' p = covPlaqTadpole F U X p := by
  set y := p.1
  set μ := p.2.1.1
  set ν := p.2.1.2
  have hconj_step : ∀ (a b c : G) (M : Matrix (Fin d) (Fin d) ℂ),
      F.rep.ρ (a * b * c⁻¹) * (F.rep.ρ c * M * F.rep.ρ c⁻¹) * F.rep.ρ (a * b * c⁻¹)⁻¹ =
        F.rep.ρ a * (F.rep.ρ b * M * F.rep.ρ b⁻¹) * F.rep.ρ a⁻¹ := fun a b c M ↦ by
    have hinv : (a * b * c⁻¹)⁻¹ = c * b⁻¹ * a⁻¹ := by group
    have hc : F.rep.ρ c⁻¹ * F.rep.ρ c = 1 := (rep_inv_eq_cqsf F c).2
    rw [hinv, F.rep.ρ_mul (a * b) c⁻¹, F.rep.ρ_mul a b, F.rep.ρ_mul (c * b⁻¹) a⁻¹,
      F.rep.ρ_mul c b⁻¹]
    calc F.rep.ρ a * F.rep.ρ b * F.rep.ρ c⁻¹ * (F.rep.ρ c * M * F.rep.ρ c⁻¹) *
          (F.rep.ρ c * F.rep.ρ b⁻¹ * F.rep.ρ a⁻¹)
        = F.rep.ρ a * F.rep.ρ b * ((F.rep.ρ c⁻¹ * F.rep.ρ c) * M *
            (F.rep.ρ c⁻¹ * F.rep.ρ c)) * F.rep.ρ b⁻¹ * F.rep.ρ a⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = F.rep.ρ a * (F.rep.ρ b * M * F.rep.ρ b⁻¹) * F.rep.ρ a⁻¹ := by
          rw [hc, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hcurl : covPlaqCurl F (gaugeTransform4D g U) X' p =
      F.rep.ρ (g y) * covPlaqCurl F U X p * F.rep.ρ (g y)⁻¹ := by
    unfold covPlaqCurl gaugeTransform4D
    dsimp only [y, μ, ν]
    rw [hX' (y, μ), hX' (shiftSite4D y μ, ν), hX' (shiftSite4D y ν, μ), hX' (y, ν)]
    have h12 : g y * U (y, μ) * (g (shiftSite4D y μ))⁻¹ *
        (g (shiftSite4D y μ) * U (shiftSite4D y μ, ν) *
          (g (shiftSite4D (shiftSite4D y μ) ν))⁻¹) =
        g y * (U (y, μ) * U (shiftSite4D y μ, ν)) *
          (g (shiftSite4D (shiftSite4D y μ) ν))⁻¹ := by group
    have h43 : g y * U (y, ν) * (g (shiftSite4D y ν))⁻¹ *
        (g (shiftSite4D y ν) * U (shiftSite4D y ν, μ) *
          (g (shiftSite4D (shiftSite4D y ν) μ))⁻¹) =
        g y * (U (y, ν) * U (shiftSite4D y ν, μ)) *
          (g (shiftSite4D (shiftSite4D y ν) μ))⁻¹ := by group
    rw [h12, h43, hconj_step, hconj_step, hconj_step, hconj_step]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
    rfl
  refine ⟨hcurl, ?_, ?_⟩
  · rw [hcurl, frobNorm_rep_conj_cqsf F]
  · unfold covPlaqTadpole
    rw [hcurl, plaquetteHolonomy4D_gaugeTransform]
    have hΔ : F.rep.ρ (g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹) - 1 =
        F.rep.ρ (g p.1) * (F.rep.ρ (plaquetteHolonomy4D U p) - 1) * F.rep.ρ (g p.1)⁻¹ := by
      rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        (rep_inv_eq_cqsf F (g p.1)).1]
    rw [hΔ, frobInner_rep_conj_both_cqsf F]

end CQSF1

/-! ## Section 2 (`CQSF2`): Covariant Wilson Equation-of-Motion & Tadpole Cancellation -/

section CQSF2

/-- Exact discrete covariant Yang–Mills equation-of-motion residual `d_U^* (ρ(P₀) - 1)` at fine
    link `e = (y, α)`, conjugated by `U(y, α)⁻¹` into the right-perturbation tangent frame. -/
def covWilsonEom
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U : Link4D N → G) (e : Link4D N) : Matrix (Fin d) (Fin d) ℂ :=
  let y := e.1
  let α := e.2
  F.rep.ρ (U (y, α))⁻¹ *
    (∑ β ∈ Finset.univ.erase α,
      let y_b := Function.update y β (y β - 1)
      let D_plus :=
        if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(α, β), hlt⟩)) - 1
        else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(β, α), hgt⟩)) - 1)
        else 0
      let D_minus :=
        if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U (y_b, ⟨(α, β), hlt⟩)) - 1
        else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U (y_b, ⟨(β, α), hgt⟩)) - 1)
        else 0
      D_plus - F.rep.ρ (U (y_b, β))⁻¹ * D_minus * F.rep.ρ (U (y_b, β))) *
    F.rep.ρ (U (y, α))

/-- **`CQSF2a` (`wilsonCovTadpole_eq_sum_link_eom`):**
    Exact discrete covariant integration-by-parts identity on every 4D torus:
    `wilsonCovTadpole F U X = ∑ e, frobInner (covWilsonEom F U e) (chartToLie (X e)).1`. -/
theorem wilsonCovTadpole_eq_sum_link_eom
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    wilsonCovTadpole F U X =
      ∑ e : Link4D N,
        frobInner (covWilsonEom F U e)
          (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let A : Link4D N → Matrix (Fin d) (Fin d) ℂ := fun e ↦ (chartToLie H hCl (X e)).1
  let hsh_equiv : ∀ β : Fin 4, Site4D N ≃ Site4D N := fun β ↦
    { toFun := fun y ↦ Function.update y β (y β - 1)
      invFun := fun z ↦ shiftSite4D z β
      left_inv := fun y ↦ by
        funext ρ; by_cases h : ρ = β
        · subst h; simp [shiftSite4D]
        · simp [shiftSite4D, h]
      right_inv := fun z ↦ by
        funext ρ; by_cases h : ρ = β
        · subst h; simp [shiftSite4D]
        · simp [shiftSite4D, h] }
  have hconj_inv : ∀ (g : G) (M B : Matrix (Fin d) (Fin d) ℂ),
      frobInner M (F.rep.ρ g * B * F.rep.ρ g⁻¹) =
        frobInner (F.rep.ρ g⁻¹ * M * F.rep.ρ g) B := fun g M B ↦
    frobInner_rep_conj_right_cqsf F g M B
  have hconj_mul : ∀ (a b : G) (M B : Matrix (Fin d) (Fin d) ℂ),
      frobInner M (F.rep.ρ (a * b) * B * F.rep.ρ (a * b)⁻¹) =
        frobInner (F.rep.ρ b⁻¹ * (F.rep.ρ a⁻¹ * M * F.rep.ρ a) * F.rep.ρ b) B := fun a b M B ↦ by
    rw [hconj_inv (a * b)]
    have heq : F.rep.ρ (a * b)⁻¹ * M * F.rep.ρ (a * b) =
        F.rep.ρ b⁻¹ * (F.rep.ρ a⁻¹ * M * F.rep.ρ a) * F.rep.ρ b := by
      rw [_root_.mul_inv_rev, F.rep.ρ_mul, F.rep.ρ_mul]; simp [Matrix.mul_assoc]
    rw [heq]
  -- Expand LHS by pairs `(μ < ν)` and shift the `+μ`, `+ν` terms to align with link `(y, α)`.
  have hlhs_pair : ∀ (μ ν : Fin 4) (hlt : μ < ν),
      (∑ z : Site4D N, covPlaqTadpole F U X (z, ⟨(μ, ν), hlt⟩)) =
      (∑ y : Site4D N,
        frobInner (F.rep.ρ (U (y, μ))⁻¹ *
          ((F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)) - 1) -
            F.rep.ρ (U (Function.update y ν (y ν - 1), ν))⁻¹ *
              (F.rep.ρ (plaquetteHolonomy4D U (Function.update y ν (y ν - 1), ⟨(μ, ν), hlt⟩)) - 1) *
              F.rep.ρ (U (Function.update y ν (y ν - 1), ν))) *
          F.rep.ρ (U (y, μ))) (A (y, μ))) +
      (∑ y : Site4D N,
        frobInner (F.rep.ρ (U (y, ν))⁻¹ *
          (-(F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)) - 1) -
            F.rep.ρ (U (Function.update y μ (y μ - 1), μ))⁻¹ *
              (-(F.rep.ρ
                (plaquetteHolonomy4D U (Function.update y μ (y μ - 1), ⟨(μ, ν), hlt⟩)) - 1)) *
              F.rep.ρ (U (Function.update y μ (y μ - 1), μ))) *
          F.rep.ρ (U (y, ν))) (A (y, ν))) := fun μ ν hlt ↦ by
    have hsplit : ∀ z : Site4D N,
        covPlaqTadpole F U X (z, ⟨(μ, ν), hlt⟩) =
        frobInner (F.rep.ρ (U (z, μ))⁻¹ *
            (F.rep.ρ (plaquetteHolonomy4D U (z, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (z, μ)))
          (A (z, μ)) +
        frobInner (F.rep.ρ (U (shiftSite4D z μ, ν))⁻¹ *
            (F.rep.ρ (U (z, μ))⁻¹ *
              (F.rep.ρ (plaquetteHolonomy4D U (z, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (z, μ))) *
            F.rep.ρ (U (shiftSite4D z μ, ν)))
          (A (shiftSite4D z μ, ν)) -
        frobInner (F.rep.ρ (U (shiftSite4D z ν, μ))⁻¹ *
            (F.rep.ρ (U (z, ν))⁻¹ *
              (F.rep.ρ (plaquetteHolonomy4D U (z, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (z, ν))) *
            F.rep.ρ (U (shiftSite4D z ν, μ)))
          (A (shiftSite4D z ν, μ)) -
        frobInner (F.rep.ρ (U (z, ν))⁻¹ *
            (F.rep.ρ (plaquetteHolonomy4D U (z, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (z, ν)))
          (A (z, ν)) := fun z ↦ by
      unfold covPlaqTadpole covPlaqCurl
      dsimp only [A]
      rw [frobInner_sub_right, frobInner_sub_right, frobInner_add_right,
        hconj_inv, hconj_mul, hconj_mul, hconj_inv]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsh_μ :
        (∑ z : Site4D N,
          frobInner (F.rep.ρ (U (shiftSite4D z μ, ν))⁻¹ *
              (F.rep.ρ (U (z, μ))⁻¹ *
                (F.rep.ρ (plaquetteHolonomy4D U (z, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (z, μ))) *
              F.rep.ρ (U (shiftSite4D z μ, ν)))
            (A (shiftSite4D z μ, ν))) =
        ∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, ν))⁻¹ *
              (F.rep.ρ (U (Function.update y μ (y μ - 1), μ))⁻¹ *
                (F.rep.ρ
                  (plaquetteHolonomy4D U (Function.update y μ (y μ - 1), ⟨(μ, ν), hlt⟩)) - 1) *
                F.rep.ρ (U (Function.update y μ (y μ - 1), μ))) *
              F.rep.ρ (U (y, ν)))
            (A (y, ν)) := by
      rw [← (hsh_equiv μ).sum_comp]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : shiftSite4D ((hsh_equiv μ) y) μ = y := (hsh_equiv μ).left_inv y
      dsimp only [hsh_equiv] at h1 ⊢
      rw [h1]
      rfl
    have hsh_ν :
        (∑ z : Site4D N,
          frobInner (F.rep.ρ (U (shiftSite4D z ν, μ))⁻¹ *
              (F.rep.ρ (U (z, ν))⁻¹ *
                (F.rep.ρ (plaquetteHolonomy4D U (z, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (z, ν))) *
              F.rep.ρ (U (shiftSite4D z ν, μ)))
            (A (shiftSite4D z ν, μ))) =
        ∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, μ))⁻¹ *
              (F.rep.ρ (U (Function.update y ν (y ν - 1), ν))⁻¹ *
                (F.rep.ρ
                  (plaquetteHolonomy4D U (Function.update y ν (y ν - 1), ⟨(μ, ν), hlt⟩)) - 1) *
                F.rep.ρ (U (Function.update y ν (y ν - 1), ν))) *
              F.rep.ρ (U (y, μ)))
            (A (y, μ)) := by
      rw [← (hsh_equiv ν).sum_comp]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : shiftSite4D ((hsh_equiv ν) y) ν = y := (hsh_equiv ν).left_inv y
      dsimp only [hsh_equiv] at h1 ⊢
      rw [h1]
      rfl
    rw [hsh_μ, hsh_ν]
    have hm_combine : ∀ (y : Site4D N) (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ) (g : G)
        (B : Matrix (Fin d) (Fin d) ℂ),
        frobInner (F.rep.ρ g⁻¹ * M₁ * F.rep.ρ g) B - frobInner (F.rep.ρ g⁻¹ * M₂ * F.rep.ρ g) B =
          frobInner (F.rep.ρ g⁻¹ * (M₁ - M₂) * F.rep.ρ g) B := fun _ M₁ M₂ g B ↦ by
      rw [← frobInner_sub_left, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, μ))⁻¹ *
            ((F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)) - 1) -
              F.rep.ρ (U (Function.update y ν (y ν - 1), ν))⁻¹ *
                (F.rep.ρ
                  (plaquetteHolonomy4D U (Function.update y ν (y ν - 1), ⟨(μ, ν), hlt⟩)) - 1) *
                F.rep.ρ (U (Function.update y ν (y ν - 1), ν))) *
            F.rep.ρ (U (y, μ))) (A (y, μ))) =
        (∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, μ))⁻¹ *
            (F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (y, μ)))
            (A (y, μ))) -
        (∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, μ))⁻¹ *
            (F.rep.ρ (U (Function.update y ν (y ν - 1), ν))⁻¹ *
              (F.rep.ρ (plaquetteHolonomy4D U (Function.update y ν (y ν - 1), ⟨(μ, ν), hlt⟩)) - 1) *
              F.rep.ρ (U (Function.update y ν (y ν - 1), ν))) *
            F.rep.ρ (U (y, μ))) (A (y, μ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ (hm_combine y _ _ _ _).symm
    have h2 : (∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, ν))⁻¹ *
            (-(F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)) - 1) -
              F.rep.ρ (U (Function.update y μ (y μ - 1), μ))⁻¹ *
                (-(F.rep.ρ
                  (plaquetteHolonomy4D U (Function.update y μ (y μ - 1), ⟨(μ, ν), hlt⟩)) - 1)) *
                F.rep.ρ (U (Function.update y μ (y μ - 1), μ))) *
            F.rep.ρ (U (y, ν))) (A (y, ν))) =
        (∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, ν))⁻¹ *
            (F.rep.ρ (U (Function.update y μ (y μ - 1), μ))⁻¹ *
              (F.rep.ρ (plaquetteHolonomy4D U (Function.update y μ (y μ - 1), ⟨(μ, ν), hlt⟩)) - 1) *
              F.rep.ρ (U (Function.update y μ (y μ - 1), μ))) *
            F.rep.ρ (U (y, ν))) (A (y, ν))) -
        (∑ y : Site4D N,
          frobInner (F.rep.ρ (U (y, ν))⁻¹ *
            (F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)) - 1) * F.rep.ρ (U (y, ν)))
            (A (y, ν))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hm_combine y]
      congr 3
      rw [Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [h1, h2]; ring
  -- Define the `(α, β)` directed link-EOM contribution so LHS and RHS match by pair reindexing.
  let T : Fin 4 → Fin 4 → ℝ := fun α β ↦
    ∑ y : Site4D N,
      let y_b := Function.update y β (y β - 1)
      let D_plus :=
        if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(α, β), hlt⟩)) - 1
        else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(β, α), hgt⟩)) - 1)
        else 0
      let D_minus :=
        if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U (y_b, ⟨(α, β), hlt⟩)) - 1
        else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U (y_b, ⟨(β, α), hgt⟩)) - 1)
        else 0
      frobInner (F.rep.ρ (U (y, α))⁻¹ *
        (D_plus - F.rep.ρ (U (y_b, β))⁻¹ * D_minus * F.rep.ρ (U (y_b, β))) *
        F.rep.ρ (U (y, α))) (A (y, α))
  have hlhs_T : wilsonCovTadpole F U X =
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (T pq.1.1 pq.1.2 + T pq.1.2 pq.1.1) := by
    unfold wilsonCovTadpole Plaquette4D
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    rcases pq with ⟨⟨μ, ν⟩, hlt⟩
    rw [hlhs_pair μ ν hlt]
    have hnot : ¬ ν < μ := not_lt.mpr hlt.le
    dsimp only [T]
    simp only [hlt, hnot, ↓reduceDIte]
  have hrhs_T :
      (∑ e : Link4D N, frobInner (covWilsonEom F U e) (A e)) =
      ∑ α : Fin 4, ∑ β ∈ Finset.univ.erase α, T α β := by
    unfold Link4D
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hinner : ∀ y : Site4D N,
        frobInner (covWilsonEom F U (y, α)) (A (y, α)) =
        ∑ β ∈ Finset.univ.erase α,
          let y_b := Function.update y β (y β - 1)
          let D_plus :=
            if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(α, β), hlt⟩)) - 1
            else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U (y, ⟨(β, α), hgt⟩)) - 1)
            else 0
          let D_minus :=
            if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U (y_b, ⟨(α, β), hlt⟩)) - 1
            else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U (y_b, ⟨(β, α), hgt⟩)) - 1)
            else 0
          frobInner (F.rep.ρ (U (y, α))⁻¹ *
            (D_plus - F.rep.ρ (U (y_b, β))⁻¹ * D_minus * F.rep.ρ (U (y_b, β))) *
            F.rep.ρ (U (y, α))) (A (y, α)) := fun y ↦ by
      unfold covWilsonEom
      dsimp only
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hlin : ∀ (s : Finset (Fin 4)) (M : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
          frobInner (∑ β ∈ s, M β) (A (y, α)) = ∑ β ∈ s, frobInner (M β) (A (y, α)) := by
        intro s M
        refine Finset.induction_on s (by simp [frobInner]) fun a s' ha ih ↦ ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]
      exact hlin _ _
    simp_rw [hinner]
    rw [Finset.sum_comm]
  rw [hlhs_T, hrhs_T]
  have hT_diag : ∀ α : Fin 4, T α α = 0 := fun α ↦ by
    dsimp only [T]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [frobInner]
  have h1 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (T pq.1.1 pq.1.2 + T pq.1.2 pq.1.1)) =
      ∑ α : Fin 4, ∑ β : Fin 4, (if α < β then T α β + T β α else 0) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) (fun p ↦ by simp)
      (fun p ↦ T p.1 p.2 + T p.2 p.1)).symm
  have h2 : (∑ α : Fin 4, ∑ β ∈ Finset.univ.erase α, T α β) = ∑ α : Fin 4, ∑ β : Fin 4, T α β := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α), hT_diag α, zero_add]
  rw [h1, h2]
  simp only [Fin.sum_univ_four, hT_diag]
  norm_num
  ring

private lemma prevSite4D_blockSite4D_true_cqsf {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) {β : Fin 4} (hη : η β = true) :
    Function.update (blockSite4D (Nf := Nf) x η) β ((blockSite4D (Nf := Nf) x η) β - 1) =
      blockSite4D (Nf := Nf) x (Function.update η β false) := by
  funext ρ
  by_cases h : ρ = β
  · subst h
    simp only [Function.update_self, blockSite4D, Pi.add_apply, fineOffset, boolStep, hη,
      Bool.cond_true, Bool.cond_false]
    push_cast
    ring
  · simp [Function.update_of_ne h, blockSite4D, dblSite4D, fineOffset]

private lemma prevSite4D_blockSite4D_false_cqsf {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) {β : Fin 4} (hη : η β = false) :
    Function.update (blockSite4D (Nf := Nf) x η) β ((blockSite4D (Nf := Nf) x η) β - 1) =
      blockSite4D (Nf := Nf) (Function.update x β (x β - 1)) (Function.update η β true) := by
  have hsh : shiftSite4D (blockSite4D (Nf := Nf) (Function.update x β (x β - 1))
      (Function.update η β true)) β = blockSite4D (Nf := Nf) x η := by
    have hstep : ((2 * ((x β - 1 : ZMod (Nc β)).val) + 1 : ℕ) : ZMod (Nf β)) + 1 =
        ((2 * (x β).val : ℕ) : ZMod (Nf β)) := by
      have hnc_pos : 0 < Nc β := Nat.pos_of_ne_zero (NeZero.ne (Nc β))
      have hval : (x β).val < Nc β := ZMod.val_lt (x β)
      by_cases hx0 : (x β).val = 0
      · have hx_eq0 : x β = 0 := by
          have := ZMod.natCast_zmod_val (x β); rw [hx0, Nat.cast_zero] at this; exact this.symm
        have hsub : (x β - 1 : ZMod (Nc β)).val = Nc β - 1 := by
          have heq : (x β - 1 : ZMod (Nc β)) = ((Nc β - 1 : ℕ) : ZMod (Nc β)) := by
            rw [hx_eq0, zero_sub, Nat.cast_sub (by omega : 1 ≤ Nc β), ZMod.natCast_self,
              Nat.cast_one, zero_sub]
          rw [heq, ZMod.val_natCast_of_lt (by omega : Nc β - 1 < Nc β)]
        rw [hx0, hsub, mul_zero, Nat.cast_zero]
        have h2 : 2 * (Nc β - 1) + 1 + 1 = Nf β := by rw [hNf β]; omega
        have hcast : ((2 * (Nc β - 1) + 1 : ℕ) : ZMod (Nf β)) + 1 = (Nf β : ZMod (Nf β)) := by
          rw [← h2]; push_cast; ring
        rw [hcast, ZMod.natCast_self]
      · have hsub : (x β - 1 : ZMod (Nc β)).val = (x β).val - 1 := by
          have heq : (x β - 1 : ZMod (Nc β)) = (((x β).val - 1 : ℕ) : ZMod (Nc β)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ (x β).val), ZMod.natCast_zmod_val, Nat.cast_one]
          rw [heq, ZMod.val_natCast_of_lt (by omega : (x β).val - 1 < Nc β)]
        rw [hsub]
        have h2 : 2 * ((x β).val - 1) + 1 + 1 = 2 * (x β).val := by omega
        have hcast : ((2 * ((x β).val - 1) + 1 : ℕ) : ZMod (Nf β)) + 1 =
            ((2 * (x β).val : ℕ) : ZMod (Nf β)) := by
          rw [← h2]; push_cast; ring
        exact hcast
    funext ρ
    by_cases h : ρ = β
    · subst h
      simp only [shiftSite4D, Function.update_self, blockSite4D, dblSite4D, fineOffset, boolStep,
        hη, Pi.add_apply]
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hstep
    · simp [shiftSite4D, Function.update_of_ne h, blockSite4D, dblSite4D, fineOffset]
  funext ρ
  by_cases h : ρ = β
  · subst h
    have hρ := congrFun hsh ρ
    simp only [shiftSite4D, Function.update_self] at hρ
    rw [Function.update_self, ← hρ]; ring
  · have hρ := congrFun hsh ρ
    simp only [shiftSite4D, Function.update_of_ne h] at hρ
    rw [Function.update_of_ne h, ← hρ]

private lemma extendTreeOne_coarseBlockBg_apply_cqsf {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) =
      if η μ then V (x, μ) else 1 := by
  have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
    (blockSiteEquiv hNf).left_inv (x, η)
  cases hη : η μ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold extendTreeOne
    by_cases he : (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      unfold coarseBlockBg
      simp [hinv, hη]
    · simp only [he, ↓reduceDIte]
  · simp only [↓reduceIte]
    have hnot : (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      unfold intraBlockTreeLink at ht
      have hsite : blockSite4D (Nf := Nf) t.coarse (treeParentParity t.parity.1) =
          blockSite4D (Nf := Nf) x η := congrArg Prod.fst ht
      have hax : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
      have hsite' : blockSiteEquiv hNf (t.coarse, treeParentParity t.parity.1) =
          blockSiteEquiv hNf (x, η) := hsite
      have hpair := (blockSiteEquiv hNf).injective hsite'
      have hpar : treeParentParity t.parity.1 = η := congrArg Prod.snd hpair
      have hfalse : η μ = false := by rw [← hpar, ← hax]; simp [treeParentParity]
      rw [hη] at hfalse
      exact Bool.false_ne_true hfalse.symm
    unfold extendTreeOne
    simp only [hnot]
    unfold coarseBlockBg
    simp [hinv, hη]

private lemma mem_expBall_of_frobNorm_lt_half_cqsf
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
  have hnn := frobNorm_nonneg (F.rep.ρ g - 1)
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 < ((1 / 2 : ℝ) * r_w) ^ 2 := by nlinarith
  linarith

private lemma logVec_spec_of_frobNorm_lt_half_cqsf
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
  have hmem := mem_expBall_of_frobNorm_lt_half_cqsf F hspec.1 le_rfl hfn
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

private lemma ad_conj_chartToLie_exists_cqsf
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (h : G)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    ∃ w : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
      (chartToLie H hCl w).1 = F.rep.ρ h * (chartToLie H hCl v).1 * F.rep.ρ h⁻¹ ∧
      ‖w‖ = ‖v‖ := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  set X_lie := chartToLie H hCl v
  have hY_skew : (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹)ᴴ = -(F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rep_conjTranspose_eq_inv_cqsf F h⁻¹,
      inv_inv, rep_conjTranspose_eq_inv_cqsf F h, X_lie.2.1]
    simp [Matrix.mul_assoc]
  have hY_mem : ∀ t : ℝ,
      expUnitary (t • (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹)) (skew_real_smul t hY_skew) ∈ H :=
      fun t ↦ by
    have hsmul : t • (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹) =
        F.rep.ρ h * (t • X_lie.1) * F.rep.ρ h⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    let c : H := faithfulOnto F h *
      ⟨expUnitary (t • X_lie.1) (skew_real_smul t X_lie.2.1), X_lie.2.2 t⟩ * (faithfulOnto F h)⁻¹
    have hmat : ((expUnitary (t • (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹))
          (skew_real_smul t hY_skew) : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) =
        ((c : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
      change NormedSpace.exp (t • (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹)) =
        F.rep.ρ h * NormedSpace.exp (t • X_lie.1) * (F.rep.ρ h)ᴴ
      rw [hsmul, exp_conj_rep_cqsf F h (t • X_lie.1), rep_conjTranspose_eq_inv_cqsf F h]
    have hval_eq : expUnitary (t • (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹))
        (skew_real_smul t hY_skew) = (c : Matrix.unitaryGroup (Fin d) ℂ) := Subtype.ext hmat
    rw [hval_eq]
    exact c.2
  let Y_lie : lieTangent H hCl := ⟨F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹, hY_skew, hY_mem⟩
  let w := (chartToLie H hCl).symm Y_lie
  refine ⟨w, ?_, ?_⟩
  · rw [(chartToLie H hCl).apply_symm_apply]
  · have hw1 := frobNorm_chartToLie H hCl w
    rw [(chartToLie H hCl).apply_symm_apply] at hw1
    have hv1 := frobNorm_chartToLie H hCl v
    have hfn : frobNorm Y_lie.1 = frobNorm X_lie.1 := frobNorm_rep_conj_cqsf F h X_lie.1
    linarith

/-- **`CQSF2b` (`covSmoothQuarter_wilsonCovTadpole_cancel_le`):**
    Exact cancellation of the `O(√δ_V)` Wilson linear tadpole on BOTH `covSmoothQuarterConfig`
    and tree-fixed `covSmoothQuarterNonTree` (zero global gauge fixing!): for every small-field
    `V` (`∀ p_c, D(V_{p_c}) ≤ δ_V`, `∀ x α μ ν, frobNorm (covCurvGrad F V x α μ ν) ≤ η_g`):
    1. `|wilsonCovTadpole F (covSmoothQuarterConfig F hNf V) X| ≤
        (15 * η_g + 2450 * δ_V) * ∑ e, ‖X e‖`;
    2. `|wilsonCovTadpole F (extendTreeOne (covSmoothQuarterNonTree F hNf V)) X| ≤
        (15 * η_g + 2450 * δ_V) * ∑ e, ‖X e‖` (pure `O(δ_V)` when `η_g = 0`!). -/
theorem covSmoothQuarter_wilsonCovTadpole_cancel_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V : Link4D Nc → G} {δ_V η_g : ℝ} (hδ_nn : 0 ≤ δ_V) (hη_nn : 0 ≤ η_g)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hgrad : ∀ (x : Site4D Nc) (α μ ν : Fin 4), frobNorm (covCurvGrad F V x α μ ν) ≤ η_g)
    (X : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    |wilsonCovTadpole F (covSmoothQuarterConfig F hNf V) X| ≤
      (15 * η_g + 2450 * δ_V) * ∑ e : Link4D Nf, ‖X e‖ ∧
    |wilsonCovTadpole F (extendTreeOne (covSmoothQuarterNonTree F hNf V)) X| ≤
      (15 * η_g + 2450 * δ_V) * ∑ e : Link4D Nf, ‖X e‖ := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  let U_cov := covSmoothQuarterConfig F hNf V
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
  have hcurv_M : ∀ (z : Site4D Nc) (μ ν : Fin 4), frobNorm (coarseCurvMat F V z μ ν) ≤ M := by
    intro z μ ν
    unfold coarseCurvMat
    rw [frobNorm_chartToLie]
    have hfn_M : ∀ (a b : Fin 4) (h : a < b),
        ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)))‖ ≤ M :=
      fun a b h ↦ by
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩))
        rw [hs1] at hid
        have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ≤
            Real.sqrt (2 * δ_V) := by
          have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ^ 2 ≤
              2 * δ_V := by linarith [hV (z, ⟨(a, b), h⟩)]
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
        exact (logVec_spec_of_frobNorm_lt_half_cqsf F (by linarith)).1.trans
          (by dsimp only [M]; linarith)
    unfold coarseCurvVec
    by_cases h1 : μ < ν
    · simp only [h1, ↓reduceDIte]; exact hfn_M μ ν h1
    · by_cases h2 : ν < μ
      · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact hfn_M ν μ h2
      · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
  have hshift_bd : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ α‖ ≤ (3 / 4 : ℝ) * M := fun z ζ α ↦ by
    have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
      cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
    unfold smoothQuarterLinShift
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    have hdiag0 : coarseCurvVec F V z α α = 0 := by unfold coarseCurvVec; simp
    rw [hdiag0, smul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ β ∈ Finset.univ.erase α, ‖quarterCoeff (ζ α) (ζ β) • coarseCurvVec F V z α β‖)
        ≤ ∑ _β ∈ Finset.univ.erase α, ((1 / 4 : ℝ) * M) := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hcm : ‖coarseCurvVec F V z α β‖ ≤ M := by
            rw [← frobNorm_chartToLie H hCl]; exact hcurv_M z α β
          exact mul_le_mul (hqc_le _ _) hcm (norm_nonneg _) (by norm_num)
      _ = (3 / 4 : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ α),
            Finset.card_univ, Fintype.card_fin]; norm_num; ring
  have hE_fn : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      frobNorm (F.rep.ρ ((faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))) - 1) ≤
        (3 / 2 : ℝ) * M := fun z ζ α ↦ by
    set v := smoothQuarterLinShift (coarseCurvVec F V) z ζ α
    have hv_10 : ‖v‖ ≤ 1 / 10 := (hshift_bd z ζ α).trans (by dsimp only [M]; linarith)
    have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
      rw [norm_zero]; norm_num
    have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
    rw [sub_zero, expEucl_zero_mat H hCl] at hlip
    have hrep : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
        ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [hrep]
    exact hlip.trans (by linarith [hshift_bd z ζ α])
  have hplaq_err : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) {a b : Fin 4} (hlt : a < b),
      frobNorm (F.rep.ρ (plaquetteHolonomy4D U_cov (blockSite4D z ζ, ⟨(a, b), hlt⟩)) - 1 -
        ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V z a b) ≤ 2 * η_g + 400 * δ_V := fun z ζ a b hlt ↦ by
    have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10 hV z ζ hlt
    have hs1' : (∑ ρ : Fin 4, frobNorm (covCurvGrad F V z a b ρ)) ≤ 4 * η_g := by
      calc (∑ ρ : Fin 4, frobNorm (covCurvGrad F V z a b ρ))
          ≤ ∑ _ρ : Fin 4, η_g := Finset.sum_le_sum fun ρ _ ↦ hgrad z a b ρ
        _ = 4 * η_g := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    have hs2' : (∑ ρ : Fin 4, frobNorm (covCurvGrad F V z b a ρ)) ≤ 4 * η_g := by
      calc (∑ ρ : Fin 4, frobNorm (covCurvGrad F V z b a ρ))
          ≤ ∑ _ρ : Fin 4, η_g := Finset.sum_le_sum fun ρ _ ↦ hgrad z b a ρ
        _ = 4 * η_g := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
    linarith
  have hconj_E_diff : ∀ (E : G) (B : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (F.rep.ρ E - 1) ≤ (3 / 2 : ℝ) * M →
      frobNorm (B - F.rep.ρ E⁻¹ * B * F.rep.ρ E) ≤ 3 * M * frobNorm B := fun E B hE ↦ by
    have hinv_E : frobNorm (F.rep.ρ E⁻¹ - 1) = frobNorm (F.rep.ρ E - 1) := by
      have heq : F.rep.ρ E * (F.rep.ρ E⁻¹ - 1) = 1 - F.rep.ρ E := by
        rw [mul_sub, mul_one, (rep_inv_eq_cqsf F E).1]
      rw [← frobNorm_rep_mul_left_cqsf F E (F.rep.ρ E⁻¹ - 1), heq, frobNorm_sub_rev]
    have htri : B - F.rep.ρ E⁻¹ * B * F.rep.ρ E =
        -(F.rep.ρ E⁻¹ - 1) * (B * F.rep.ρ E) - B * (F.rep.ρ E - 1) := by
      rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      abel
    rw [htri]
    have h1 := frobNorm_sub_le (-(F.rep.ρ E⁻¹ - 1) * (B * F.rep.ρ E)) (B * (F.rep.ρ E - 1))
    have h2 : frobNorm (-(F.rep.ρ E⁻¹ - 1) * (B * F.rep.ρ E)) ≤
        frobNorm (F.rep.ρ E⁻¹ - 1) * frobNorm B := by
      rw [Matrix.neg_mul, frobNorm_neg]
      exact (frobNorm_mul_le _ _).trans_eq (by rw [frobNorm_rep_mul_right_cqsf F B E])
    have h3 := frobNorm_mul_le B (F.rep.ρ E - 1)
    rw [hinv_E] at h2
    have hB0 := frobNorm_nonneg B
    nlinarith [hE]
  -- Bound `frobNorm (covWilsonEom F U_cov e) ≤ 15 * η_g + 2450 * δ_V` for every fine link `e`.
  have heom_bd : ∀ e : Link4D Nf, frobNorm (covWilsonEom F U_cov e) ≤ 15 * η_g + 2450 * δ_V := by
    intro e
    rcases e with ⟨y, α⟩
    set p := (blockSiteEquiv hNf).symm y
    have hy : y = blockSite4D (Nf := Nf) p.1 p.2 := ((blockSiteEquiv hNf).right_inv y).symm
    unfold covWilsonEom
    dsimp only
    rw [frobNorm_rep_mul_right_cqsf F _ (U_cov (y, α)),
      frobNorm_rep_mul_left_cqsf F (U_cov (y, α))⁻¹]
    have hterm_bd : ∀ β ∈ Finset.univ.erase α,
        let y_b := Function.update y β (y β - 1)
        let D_plus :=
          if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(α, β), hlt⟩)) - 1
          else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(β, α), hgt⟩)) - 1)
          else 0
        let D_minus :=
          if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U_cov (y_b, ⟨(α, β), hlt⟩)) - 1
          else if hgt : β < α then -(F.rep.ρ (plaquetteHolonomy4D U_cov (y_b, ⟨(β, α), hgt⟩)) - 1)
          else 0
        frobNorm (D_plus - F.rep.ρ (U_cov (y_b, β))⁻¹ * D_minus * F.rep.ρ (U_cov (y_b, β))) ≤
          5 * η_g + 810 * δ_V := by
      intro β hβ
      dsimp only
      have hpair_bd : ∀ {a b : Fin 4} (hlt : a < b),
          frobNorm ((F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(a, b), hlt⟩)) - 1) -
            F.rep.ρ (U_cov (Function.update y β (y β - 1), β))⁻¹ *
              (F.rep.ρ
                (plaquetteHolonomy4D U_cov (Function.update y β (y β - 1), ⟨(a, b), hlt⟩)) - 1) *
              F.rep.ρ (U_cov (Function.update y β (y β - 1), β))) ≤
            5 * η_g + 810 * δ_V := fun {a b} hlt ↦ by
        set P_p := F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(a, b), hlt⟩)) - 1
        set y_b := Function.update y β (y β - 1)
        set P_m := F.rep.ρ (plaquetteHolonomy4D U_cov (y_b, ⟨(a, b), hlt⟩)) - 1
        have hRp : frobNorm (P_p - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 a b) ≤
            2 * η_g + 400 * δ_V := by
          dsimp only [P_p]; rw [hy]; exact hplaq_err p.1 p.2 hlt
        cases hηβ : p.2 β
        · -- `p.2 β = false`: `y_b` lies in previous coarse cell `x_b = prev p.1 β`.
          set x_b := Function.update p.1 β (p.1 β - 1)
          have hy_b : y_b = blockSite4D (Nf := Nf) x_b (Function.update p.2 β true) := by
            dsimp only [y_b, x_b]; rw [hy]; exact prevSite4D_blockSite4D_false_cqsf hNf p.1 p.2 hηβ
          have hsh_xb : shiftSite4D x_b β = p.1 := by
            funext ρ; by_cases h : ρ = β
            · subst h; simp [x_b, shiftSite4D]
            · simp [x_b, shiftSite4D, h]
          have hRm : frobNorm (P_m - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x_b a b) ≤
              2 * η_g + 400 * δ_V := by
            dsimp only [P_m]; rw [hy_b]; exact hplaq_err x_b _ hlt
          set E_b := (faithfulHomeomorph F).symm
            (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x_b
              (Function.update p.2 β true) β))
          have hU_b : U_cov (y_b, β) = E_b * V (x_b, β) := by
            dsimp only [U_cov, covSmoothQuarterConfig, E_b]
            have hinv_b : (blockSiteEquiv hNf).symm
                (blockSite4D (Nf := Nf) x_b (Function.update p.2 β true)) =
                (x_b, Function.update p.2 β true) :=
              (blockSiteEquiv hNf).symm_apply_apply (x_b, Function.update p.2 β true)
            rw [hy_b, hinv_b, extendTreeOne_coarseBlockBg_apply_cqsf]
            simp
            rfl
          set F_p := ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 a b
          set F_m := ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x_b a b
          have hsplit : P_p - F.rep.ρ (U_cov (y_b, β))⁻¹ * P_m * F.rep.ρ (U_cov (y_b, β)) =
              (P_p - F_p) -
                F.rep.ρ (U_cov (y_b, β))⁻¹ * (P_m - F_m) * F.rep.ρ (U_cov (y_b, β)) +
              (F_p - F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β))) +
              F.rep.ρ (V (x_b, β))⁻¹ * (F_m - F.rep.ρ E_b⁻¹ * F_m * F.rep.ρ E_b) *
                F.rep.ρ (V (x_b, β)) := by
            rw [hU_b, _root_.mul_inv_rev, F.rep.ρ_mul, F.rep.ρ_mul]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            abel
          rw [hsplit]
          have h1 := frobNorm_add_le
            ((P_p - F_p) -
                F.rep.ρ (U_cov (y_b, β))⁻¹ * (P_m - F_m) * F.rep.ρ (U_cov (y_b, β)) +
              (F_p - F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β))))
            (F.rep.ρ (V (x_b, β))⁻¹ * (F_m - F.rep.ρ E_b⁻¹ * F_m * F.rep.ρ E_b) *
              F.rep.ρ (V (x_b, β)))
          have h2 := frobNorm_add_le
            ((P_p - F_p) -
              F.rep.ρ (U_cov (y_b, β))⁻¹ * (P_m - F_m) * F.rep.ρ (U_cov (y_b, β)))
            (F_p - F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β)))
          have h3 := frobNorm_sub_le (P_p - F_p)
            (F.rep.ρ (U_cov (y_b, β))⁻¹ * (P_m - F_m) * F.rep.ρ (U_cov (y_b, β)))
          have h4 : frobNorm (F.rep.ρ (U_cov (y_b, β))⁻¹ * (P_m - F_m) * F.rep.ρ (U_cov (y_b, β))) =
              frobNorm (P_m - F_m) := by
            have h := frobNorm_rep_conj_cqsf F (U_cov (y_b, β))⁻¹ (P_m - F_m)
            simpa using h
          have h5 : frobNorm (F_p - F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β))) ≤
              (1 / 4 : ℝ) * η_g := by
            have hconj : frobNorm (F_p - F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β))) =
                frobNorm (F.rep.ρ (V (x_b, β)) * F_p * F.rep.ρ (V (x_b, β))⁻¹ - F_m) := by
              rw [← frobNorm_rep_conj_cqsf F (V (x_b, β))]
              congr 1
              rw [Matrix.mul_sub, Matrix.sub_mul]
              have hcan : F.rep.ρ (V (x_b, β)) *
                  (F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β))) *
                  F.rep.ρ (V (x_b, β))⁻¹ = F_m := by
                calc F.rep.ρ (V (x_b, β)) *
                      (F.rep.ρ (V (x_b, β))⁻¹ * F_m * F.rep.ρ (V (x_b, β))) *
                      F.rep.ρ (V (x_b, β))⁻¹
                    = (F.rep.ρ (V (x_b, β)) * F.rep.ρ (V (x_b, β))⁻¹) * F_m *
                        (F.rep.ρ (V (x_b, β)) * F.rep.ρ (V (x_b, β))⁻¹) := by
                        simp [Matrix.mul_assoc]
                  _ = 1 * F_m * 1 := by rw [(rep_inv_eq_cqsf F _).1]
                  _ = F_m := by simp
              rw [hcan]
            rw [hconj]
            have hsm : F.rep.ρ (V (x_b, β)) * F_p * F.rep.ρ (V (x_b, β))⁻¹ - F_m =
                ((1 / 4 : ℝ) : ℂ) • covCurvGrad F V x_b β a b := by
              dsimp only [F_p, F_m, covCurvGrad]
              rw [hsh_xb, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
            rw [hsm]
            have hfn_sm : frobNorm (((1 / 4 : ℝ) : ℂ) • covCurvGrad F V x_b β a b) =
                (1 / 4 : ℝ) * frobNorm (covCurvGrad F V x_b β a b) := by
              change frobNorm ((1 / 4 : ℝ) • _) = _; rw [frobNorm_smul]; norm_num
            rw [hfn_sm]
            have hgb := hgrad x_b β a b
            linarith
          have h6 : frobNorm (F.rep.ρ (V (x_b, β))⁻¹ * (F_m - F.rep.ρ E_b⁻¹ * F_m * F.rep.ρ E_b) *
              F.rep.ρ (V (x_b, β))) ≤ 6 * δ_V := by
            have hc := frobNorm_rep_conj_cqsf F (V (x_b, β))⁻¹
              (F_m - F.rep.ρ E_b⁻¹ * F_m * F.rep.ρ E_b)
            rw [inv_inv] at hc
            rw [hc]
            have hce := hconj_E_diff E_b F_m (hE_fn x_b _ β)
            have hFm_le : frobNorm F_m ≤ (1 / 4 : ℝ) * M := by
              dsimp only [F_m]
              have h : frobNorm (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x_b a b) =
                  (1 / 4 : ℝ) * frobNorm (coarseCurvMat F V x_b a b) := by
                change frobNorm ((1 / 4 : ℝ) • _) = _; rw [frobNorm_smul]; norm_num
              rw [h]; linarith [hcurv_M x_b a b]
            nlinarith [hM_sq]
          linarith
        · -- `p.2 β = true`: `y_b` lies in the SAME coarse cell `p.1`.
          have hy_b : y_b = blockSite4D (Nf := Nf) p.1 (Function.update p.2 β false) := by
            dsimp only [y_b]; rw [hy]; exact prevSite4D_blockSite4D_true_cqsf p.1 p.2 hηβ
          have hRm : frobNorm (P_m - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 a b) ≤
              2 * η_g + 400 * δ_V := by
            dsimp only [P_m]; rw [hy_b]; exact hplaq_err p.1 _ hlt
          set E_b := (faithfulHomeomorph F).symm
            (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) p.1
              (Function.update p.2 β false) β))
          have hU_b : U_cov (y_b, β) = E_b := by
            dsimp only [U_cov, covSmoothQuarterConfig, E_b]
            have hinv_b : (blockSiteEquiv hNf).symm
                (blockSite4D (Nf := Nf) p.1 (Function.update p.2 β false)) =
                (p.1, Function.update p.2 β false) :=
              (blockSiteEquiv hNf).symm_apply_apply (p.1, Function.update p.2 β false)
            rw [hy_b, hinv_b, extendTreeOne_coarseBlockBg_apply_cqsf]
            simp
            rfl
          set F_p := ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 a b
          have hsplit : P_p - F.rep.ρ (U_cov (y_b, β))⁻¹ * P_m * F.rep.ρ (U_cov (y_b, β)) =
              (P_p - F_p) - F.rep.ρ E_b⁻¹ * (P_m - F_p) * F.rep.ρ E_b +
              (F_p - F.rep.ρ E_b⁻¹ * F_p * F.rep.ρ E_b) := by
            have hd : F.rep.ρ E_b⁻¹ * (P_m - F_p) * F.rep.ρ E_b =
                F.rep.ρ E_b⁻¹ * P_m * F.rep.ρ E_b - F.rep.ρ E_b⁻¹ * F_p * F.rep.ρ E_b := by
              rw [Matrix.mul_sub (F.rep.ρ E_b⁻¹) P_m F_p, Matrix.sub_mul]
            rw [hU_b, hd]; abel
          rw [hsplit]
          have h1 := frobNorm_add_le
            ((P_p - F_p) - F.rep.ρ E_b⁻¹ * (P_m - F_p) * F.rep.ρ E_b)
            (F_p - F.rep.ρ E_b⁻¹ * F_p * F.rep.ρ E_b)
          have h2 := frobNorm_sub_le (P_p - F_p) (F.rep.ρ E_b⁻¹ * (P_m - F_p) * F.rep.ρ E_b)
          have h3 : frobNorm (F.rep.ρ E_b⁻¹ * (P_m - F_p) * F.rep.ρ E_b) =
              frobNorm (P_m - F_p) := by
            have h := frobNorm_rep_conj_cqsf F E_b⁻¹ (P_m - F_p)
            simpa using h
          have h4 := hconj_E_diff E_b F_p (hE_fn p.1 _ β)
          have hFp_le : frobNorm F_p ≤ (1 / 4 : ℝ) * M := by
            dsimp only [F_p]
            have h : frobNorm (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 a b) =
                (1 / 4 : ℝ) * frobNorm (coarseCurvMat F V p.1 a b) := by
              change frobNorm ((1 / 4 : ℝ) • _) = _; rw [frobNorm_smul]; norm_num
            rw [h]; linarith [hcurv_M p.1 a b]
          nlinarith [hM_sq]
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · simp only [hlt, ↓reduceDIte]; exact hpair_bd hlt
      · have hnot : ¬ α < β := not_lt.mpr hgt.le
        simp only [hnot, hgt, ↓reduceDIte]
        have hneg_eq : -(F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(β, α), hgt⟩)) - 1) -
            F.rep.ρ (U_cov (Function.update y β (y β - 1), β))⁻¹ *
              (-(F.rep.ρ
                (plaquetteHolonomy4D U_cov (Function.update y β (y β - 1), ⟨(β, α), hgt⟩)) - 1)) *
              F.rep.ρ (U_cov (Function.update y β (y β - 1), β)) =
            -((F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(β, α), hgt⟩)) - 1) -
              F.rep.ρ (U_cov (Function.update y β (y β - 1), β))⁻¹ *
                (F.rep.ρ
                  (plaquetteHolonomy4D U_cov (Function.update y β (y β - 1), ⟨(β, α), hgt⟩)) - 1) *
                F.rep.ρ (U_cov (Function.update y β (y β - 1), β))) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul]; abel
        rw [hneg_eq, frobNorm_neg]
        exact hpair_bd hgt
    rw [frobNorm_eq_frob]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ β ∈ Finset.univ.erase α,
            ‖(let y_b := Function.update y β (y β - 1)
              let D_plus :=
                if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(α, β), hlt⟩)) - 1
                else if hgt : β < α then
                  -(F.rep.ρ (plaquetteHolonomy4D U_cov (y, ⟨(β, α), hgt⟩)) - 1)
                else 0
              let D_minus :=
                if hlt : α < β then F.rep.ρ (plaquetteHolonomy4D U_cov (y_b, ⟨(α, β), hlt⟩)) - 1
                else if hgt : β < α then
                  -(F.rep.ρ (plaquetteHolonomy4D U_cov (y_b, ⟨(β, α), hgt⟩)) - 1)
                else 0
              D_plus - F.rep.ρ (U_cov (y_b, β))⁻¹ * D_minus * F.rep.ρ (U_cov (y_b, β)))‖)
        ≤ ∑ _β ∈ Finset.univ.erase α, (5 * η_g + 810 * δ_V) := by
          refine Finset.sum_le_sum fun β hβ ↦ ?_
          rw [← frobNorm_eq_frob]
          exact hterm_bd β hβ
      _ = 3 * (5 * η_g + 810 * δ_V) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ α),
            Finset.card_univ, Fintype.card_fin]; norm_num
      _ ≤ 15 * η_g + 2450 * δ_V := by linarith
  -- Part 1: bound on `U_cov` for arbitrary `Y`.
  have hcov_any : ∀ (Y : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))),
      |wilsonCovTadpole F U_cov Y| ≤ (15 * η_g + 2450 * δ_V) * ∑ e : Link4D Nf, ‖Y e‖ := by
    intro Y
    rw [wilsonCovTadpole_eq_sum_link_eom F U_cov Y]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    refine (abs_frobInner_le_mul_cqsf _ _).trans ?_
    rw [frobNorm_chartToLie]
    exact mul_le_mul_of_nonneg_right (heom_bd e) (norm_nonneg _)
  refine ⟨hcov_any X, ?_⟩
  -- Part 2: transfer to `U_nt = gaugeTransform4D g_tr U_cov` via `CQSF1c`.
  let g_tr := intraBlockTreeGauge hNf U_cov
  have hnt_eq : extendTreeOne (covSmoothQuarterNonTree F hNf V) = gaugeTransform4D g_tr U_cov := by
    funext e
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; rfl
    · simp only [he, ↓reduceDIte]
      have hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := not_not.mp he
      rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
      exact (intraBlockTreeGauge_fixes_tree hNf U_cov t).symm
  have hX_cov_ex : ∀ e : Link4D Nf,
      ∃ w : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
        (chartToLie H hCl w).1 =
          F.rep.ρ (g_tr (shiftSite4D e.1 e.2))⁻¹ * (chartToLie H hCl (X e)).1 *
            F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) ∧
        ‖w‖ = ‖X e‖ := fun e ↦ by
    obtain ⟨w, hw1, hw2⟩ := ad_conj_chartToLie_exists_cqsf F (g_tr (shiftSite4D e.1 e.2))⁻¹ (X e)
    rw [inv_inv] at hw1
    exact ⟨w, hw1, hw2⟩
  choose X_cov hX_cov_mat hX_cov_norm using hX_cov_ex
  have hX_back : ∀ e : Link4D Nf,
      (chartToLie H hCl (X e)).1 =
        F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) * (chartToLie H hCl (X_cov e)).1 *
          F.rep.ρ (g_tr (shiftSite4D e.1 e.2))⁻¹ := fun e ↦ by
    rw [hX_cov_mat e]
    calc (chartToLie H hCl (X e)).1
        = 1 * (chartToLie H hCl (X e)).1 * 1 := by simp
      _ = (F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) * F.rep.ρ (g_tr (shiftSite4D e.1 e.2))⁻¹) *
            (chartToLie H hCl (X e)).1 *
            (F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) * F.rep.ρ (g_tr (shiftSite4D e.1 e.2))⁻¹) := by
            rw [(rep_inv_eq_cqsf F _).1]
      _ = F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) *
            (F.rep.ρ (g_tr (shiftSite4D e.1 e.2))⁻¹ * (chartToLie H hCl (X e)).1 *
              F.rep.ρ (g_tr (shiftSite4D e.1 e.2))) *
            F.rep.ρ (g_tr (shiftSite4D e.1 e.2))⁻¹ := by simp [Matrix.mul_assoc]
  have htad_eq : wilsonCovTadpole F (extendTreeOne (covSmoothQuarterNonTree F hNf V)) X =
      wilsonCovTadpole F U_cov X_cov := by
    rw [hnt_eq]
    unfold wilsonCovTadpole
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (covPlaqCurl_and_tadpole_gauge_inv F g_tr U_cov X_cov X hX_back p).2.2
  rw [htad_eq]
  have hsum_norm : (∑ e : Link4D Nf, ‖X_cov e‖) = ∑ e : Link4D Nf, ‖X e‖ :=
    Finset.sum_congr rfl fun e _ ↦ hX_cov_norm e
  rw [← hsum_norm]
  exact hcov_any X_cov

end CQSF2

/-! ## Section 3 (`CQSF3`): Exact `fwdTransPath` Cancellation & `(1 / 8) S_W(V)` Wire Variance -/

section CQSF3

private lemma wilsonPlaq_conj_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

private lemma wilsonPlaq_inv_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (u : G) :
    F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [← rep_conjTranspose_eq_inv_cqsf F, Matrix.trace_conjTranspose, Complex.star_def,
    Complex.conj_re]

private lemma shiftSite4D_blockSite4D_false_cqsf {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) x (Function.update η μ true) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, hη, boolStep]
  · simp [shiftSite4D, h, blockSite4D, fineOffset]

private lemma condStepSite_blockSite4D_cqsf {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool) (hζ : ζ α = false) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) α b =
      blockSite4D (Nf := Nf) x (Function.update ζ α b) := by
  cases b
  · have h1 : condStepSite (blockSite4D (Nf := Nf) x ζ) α false =
        blockSite4D (Nf := Nf) x ζ := rfl
    rw [h1, ← hζ, Function.update_eq_self]
  · exact shiftSite4D_blockSite4D_false_cqsf x ζ hζ

private lemma fwdTransPath_gaugeTransform_cqsf {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (gaugeTransform4D g U) z η σ =
      g z * fwdTransPath U z η σ * (g (z + fineOffset (Nf := Nf) η))⁻¹ := by
  have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepHol (gaugeTransform4D g U) y ν b =
        g y * condStepHol U y ν b * (g (condStepSite y ν b))⁻¹ := fun y ν b ↦ by
    cases b
    · simp [condStepHol, condStepSite]
    · simp [condStepHol, condStepSite, gaugeTransform4D]
  have hend : condStepSite
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) = z + fineOffset (Nf := Nf) η := by
    have hstep : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
      cases b
      · simp [condStepSite, boolStep]
      · funext ρ; by_cases h : ρ = ν
        · subst h; simp [condStepSite, boolStep, shiftSite4D]
        · simp [condStepSite, boolStep, shiftSite4D, h]
    rw [hstep, hstep, hstep, hstep]
    have hsum : (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
        fineOffset (Nf := Nf) η := by
      rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
      funext ρ
      simp only [Finset.sum_apply, fineOffset]
      rw [Finset.sum_eq_single ρ]
      · simp
      · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
      · intro h; exact absurd (Finset.mem_univ ρ) h
    rw [← hsum, Fin.sum_univ_four]
    abel
  unfold fwdTransPath
  dsimp only
  rw [hcond, hcond, hcond, hcond, hend]
  group

private lemma stapledPathHolonomy_gaugeTransform_cqsf {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nf → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (gaugeTransform4D g U) ℓ η σ =
      g (dblSite4D ℓ.1) * stapledPathHolonomy U ℓ η σ *
        (g (dblSite4D (shiftSite4D ℓ.1 ℓ.2)))⁻¹ := by
  have hsh2 : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) ℓ.2 =
      blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η := by
    funext ρ
    by_cases hρ : ρ = ℓ.2
    · rw [← hρ]
      cases hη : η ρ
      · rw [shiftSite4D_blockSite4D_false_cqsf ℓ.1 η hη]
        have hstep : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 (Function.update η ρ true)) ρ =
            blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ρ)
              (Function.update (Function.update η ρ true) ρ false) := by
          funext α; by_cases ha : α = ρ
          · subst ha
            have hnc_pos : 0 < Nc α := Nat.pos_of_ne_zero (NeZero.ne (Nc α))
            have hval : (ℓ.1 α).val < Nc α := ZMod.val_lt (ℓ.1 α)
            have hst : ((2 * (ℓ.1 α).val + 1 : ℕ) : ZMod (Nf α)) + 1 =
                ((2 * ((ℓ.1 α + 1 : ZMod (Nc α)).val) : ℕ) : ZMod (Nf α)) := by
              by_cases hwrap : (ℓ.1 α).val + 1 = Nc α
              · have hx1 : ℓ.1 α + 1 = 0 := by
                  have hcast : ((ℓ.1 α).val + 1 : ZMod (Nc α)) = (Nc α : ZMod (Nc α)) := by
                    have hc := congrArg (Nat.cast : ℕ → ZMod (Nc α)) hwrap
                    push_cast at hc
                    exact hc
                  rw [ZMod.natCast_zmod_val] at hcast; simpa using hcast
                rw [hx1, ZMod.val_zero, mul_zero, Nat.cast_zero]
                have h2 : 2 * (ℓ.1 α).val + 1 + 1 = Nf α := by rw [hNf α]; omega
                have hcast : ((2 * (ℓ.1 α).val + 1 : ℕ) : ZMod (Nf α)) + 1 =
                    (Nf α : ZMod (Nf α)) := by
                  rw [← h2]; push_cast; ring
                rw [hcast, ZMod.natCast_self]
              · have hlt : (ℓ.1 α).val + 1 < Nc α := by omega
                have hx1 : (ℓ.1 α + 1 : ZMod (Nc α)).val = (ℓ.1 α).val + 1 := by
                  have heq : (ℓ.1 α + 1 : ZMod (Nc α)) = (((ℓ.1 α).val + 1 : ℕ) : ZMod (Nc α)) := by
                    push_cast; rw [ZMod.natCast_zmod_val]
                  rw [heq, ZMod.val_natCast_of_lt hlt]
                rw [hx1]; push_cast; ring
            simpa [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep] using hst
          · simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, ha]
        rw [hstep]
        have hupd : Function.update (Function.update η ρ true) ρ false = η := by
          funext α; by_cases ha : α = ρ
          · subst ha; simp [hη]
          · simp [ha]
        rw [hupd]
      · have hstep : shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ρ =
            blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ρ) (Function.update η ρ false) := by
          funext α; by_cases ha : α = ρ
          · subst ha
            have hnc_pos : 0 < Nc α := Nat.pos_of_ne_zero (NeZero.ne (Nc α))
            have hval : (ℓ.1 α).val < Nc α := ZMod.val_lt (ℓ.1 α)
            have hst : ((2 * (ℓ.1 α).val + 1 : ℕ) : ZMod (Nf α)) + 1 =
                ((2 * ((ℓ.1 α + 1 : ZMod (Nc α)).val) : ℕ) : ZMod (Nf α)) := by
              by_cases hwrap : (ℓ.1 α).val + 1 = Nc α
              · have hx1 : ℓ.1 α + 1 = 0 := by
                  have hcast : ((ℓ.1 α).val + 1 : ZMod (Nc α)) = (Nc α : ZMod (Nc α)) := by
                    have hc := congrArg (Nat.cast : ℕ → ZMod (Nc α)) hwrap
                    push_cast at hc
                    exact hc
                  rw [ZMod.natCast_zmod_val] at hcast; simpa using hcast
                rw [hx1, ZMod.val_zero, mul_zero, Nat.cast_zero]
                have h2 : 2 * (ℓ.1 α).val + 1 + 1 = Nf α := by rw [hNf α]; omega
                have hcast : ((2 * (ℓ.1 α).val + 1 : ℕ) : ZMod (Nf α)) + 1 =
                    (Nf α : ZMod (Nf α)) := by
                  rw [← h2]; push_cast; ring
                rw [hcast, ZMod.natCast_self]
              · have hlt : (ℓ.1 α).val + 1 < Nc α := by omega
                have hx1 : (ℓ.1 α + 1 : ZMod (Nc α)).val = (ℓ.1 α).val + 1 := by
                  have heq : (ℓ.1 α + 1 : ZMod (Nc α)) = (((ℓ.1 α).val + 1 : ℕ) : ZMod (Nc α)) := by
                    push_cast; rw [ZMod.natCast_zmod_val]
                  rw [heq, ZMod.val_natCast_of_lt hlt]
                rw [hx1]; push_cast; ring
            simpa [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hη] using hst
          · simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, ha]
        rw [hstep, shiftSite4D_blockSite4D_false_cqsf _ _ (by simp)]
        have hupd : Function.update (Function.update η ρ false) ρ true = η := by
          funext α; by_cases ha : α = ρ
          · subst ha; simp [hη]
          · simp [ha]
        rw [hupd]
    · simp [shiftSite4D, blockSite4D, dblSite4D, fineOffset, hρ]
  unfold stapledPathHolonomy
  rw [fwdTransPath_gaugeTransform_cqsf, fwdTransPath_gaugeTransform_cqsf]
  have hlong : longTwoStep (gaugeTransform4D g U) (blockSite4D ℓ.1 η) ℓ.2 =
      g (blockSite4D ℓ.1 η) * longTwoStep U (blockSite4D ℓ.1 η) ℓ.2 *
        (g (blockSite4D (shiftSite4D ℓ.1 ℓ.2) η))⁻¹ := by
    unfold longTwoStep gaugeTransform4D; dsimp only; rw [hsh2]; group
  have hb1 : dblSite4D (Nf := Nf) ℓ.1 + fineOffset (Nf := Nf) η = blockSite4D ℓ.1 η := rfl
  have hb2 : dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) + fineOffset (Nf := Nf) η =
      blockSite4D (shiftSite4D ℓ.1 ℓ.2) η := rfl
  rw [hlong, hb1, hb2]
  group

private lemma extendTreeOne_covSmoothQuarterNonTree_eq_gauge_cqsf
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    extendTreeOne (covSmoothQuarterNonTree F hNf V) =
      gaugeTransform4D (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V))
        (covSmoothQuarterConfig F hNf V) := by
  funext e
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]; rfl
  · simp only [he, ↓reduceDIte]
    have hmem : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := not_not.mp he
    rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
    exact (intraBlockTreeGauge_fixes_tree hNf (covSmoothQuarterConfig F hNf V) t).symm

/-- **`CQSF3a` (`covSmoothQuarter_stapledPath_exact_reduction`):**
    Exact non-Abelian `fwdTransPath` and `V(x, μ)` cancellation for `covSmoothQuarterConfig` and
    `covSmoothQuarterNonTree` on every covariantly constant coarse background `V` (zero global
    gauge fixing, arbitrarily large `V(x, μ) ∈ G`!):
    1. `V(x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V(x, μ))⁻¹ =
        fwdTransPath U_cov (dblSite4D x) η σ` identically in `G`;
    2. For every `η ∈ faceOffsets4D μ` and every `σ : Equiv.Perm (Fin 4)`:
       `F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V(x, μ)) =
        F.wilsonPlaq (E(x, η, μ) * E(x, Function.update η μ true, μ))` identically! -/
theorem covSmoothQuarter_stapledPath_exact_reduction
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G)
    (hcov_const : ∀ (z : Site4D Nc) (α a b : Fin 4), covCurvGrad F V z α a b = 0)
    (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (hη : η ∈ faceOffsets4D μ)
    (σ : Equiv.Perm (Fin 4)) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
      (faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
    let U_cov := covSmoothQuarterConfig F hNf V
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹ =
      fwdTransPath U_cov (dblSite4D x) η σ ∧
    F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)) =
      F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ) := by
  intro H hCl E U_cov U_nt
  have hE_conj : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
      V (x, μ) * E (shiftSite4D x μ) ζ α * (V (x, μ))⁻¹ = E x ζ α := fun ζ α ↦ by
    apply F.faithful
    have hrep : ∀ (z : Site4D Nc) (ζ' : Fin 4 → Bool) (α' : Fin 4),
        F.rep.ρ (E z ζ' α') =
          NormedSpace.exp
            (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ' α')).1 :=
      fun z ζ' α' ↦ by
        have happ := (faithfulHomeomorph F).apply_symm_apply
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ' α'))
        exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [F.rep.ρ_mul, F.rep.ρ_mul, hrep, hrep, ← exp_conj_rep_cqsf F (V (x, μ))]
    congr 1
    have hA_eq : ∀ (z : Site4D Nc),
        (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α)).1 =
          ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V z α ρ := fun z ↦ by
      unfold smoothQuarterLinShift coarseCurvMat
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]; rfl
    rw [hA_eq, hA_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have h0 := hcov_const x μ α ρ
    unfold covCurvGrad at h0
    exact sub_eq_zero.mp h0
  have hcond_eq : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
      ζ α = false →
      condStepHol U_cov (blockSite4D (Nf := Nf) z ζ) α b = if b then E z ζ α else 1 := by
    intro z ζ α b hζ
    cases b
    · simp [condStepHol]
    · simp only [condStepHol, Bool.cond_true, ↓reduceIte]
      dsimp only [U_cov, covSmoothQuarterConfig, E]
      have hbs1 : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) z ζ) = (z, ζ) :=
        (blockSiteEquiv hNf).symm_apply_apply (z, ζ)
      rw [hbs1, extendTreeOne_coarseBlockBg_apply_cqsf, hζ]
      simp
      rfl
  have hfwd_conj :
      V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹ =
        fwdTransPath U_cov (dblSite4D x) η σ := by
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2))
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
    have hfwd_eval : ∀ z : Site4D Nc,
        fwdTransPath U_cov (dblSite4D z) η σ =
          (if η (σ 0) then E z ζ0 (σ 0) else 1) *
          (if η (σ 1) then E z ζ1 (σ 1) else 1) *
          (if η (σ 2) then E z ζ2 (σ 2) else 1) *
          (if η (σ 3) then E z ζ3 (σ 3) else 1) := fun z ↦ by
      unfold fwdTransPath
      dsimp only
      have hw0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z ζ0 :=
        (blockSite4D_zeroParity z).symm
      rw [hw0, condStepSite_blockSite4D_cqsf z ζ0 (σ 0) (η (σ 0)) hz0,
        condStepSite_blockSite4D_cqsf z ζ1 (σ 1) (η (σ 1)) hz1,
        condStepSite_blockSite4D_cqsf z ζ2 (σ 2) (η (σ 2)) hz2,
        hcond_eq z ζ0 (σ 0) _ hz0, hcond_eq z ζ1 (σ 1) _ hz1,
        hcond_eq z ζ2 (σ 2) _ hz2, hcond_eq z ζ3 (σ 3) _ hz3]
    rw [hfwd_eval (shiftSite4D x μ), hfwd_eval x]
    have hconj_ite : ∀ (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
        V (x, μ) * (if b then E (shiftSite4D x μ) ζ α else 1) * (V (x, μ))⁻¹ =
          if b then E x ζ α else 1 := fun ζ α b ↦ by
      cases b
      · simp
      · simp only [↓reduceIte]; exact hE_conj ζ α
    have hmul4 : ∀ a b c e v : G,
        v * (a * b * c * e) * v⁻¹ =
          (v * a * v⁻¹) * (v * b * v⁻¹) * (v * c * v⁻¹) * (v * e * v⁻¹) := fun a b c e v ↦ by
      group
    rw [hmul4, hconj_ite, hconj_ite, hconj_ite, hconj_ite]
  refine ⟨hfwd_conj, ?_⟩
  -- Transfer `U_nt` to `U_cov` via `stapledPathHolonomy_gaugeTransform_cqsf` + `g_tr = 1`.
  have hst_nt : stapledPathHolonomy U_nt (x, μ) η σ = stapledPathHolonomy U_cov (x, μ) η σ := by
    dsimp only [U_nt]
    rw [extendTreeOne_covSmoothQuarterNonTree_eq_gauge_cqsf F hNf V,
      stapledPathHolonomy_gaugeTransform_cqsf hNf]
    have hg1 : ∀ z : Site4D Nc, intraBlockTreeGauge hNf U_cov (dblSite4D z) = 1 := fun z ↦ by
      unfold intraBlockTreeGauge
      have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
        (blockSite4D_zeroParity z).symm
      have hbs0 : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) z (fun _ ↦ false)) = (z, fun _ ↦ false) :=
        (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
      rw [h0, hbs0]
      simp [fwdTransPath, condStepHol]
    rw [hg1 x, hg1 (shiftSite4D x μ), inv_one, one_mul, mul_one]
  rw [hst_nt]
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  have hlong_eq : longTwoStep U_cov (blockSite4D x η) μ =
      E x η μ * E x (Function.update η μ true) μ * V (x, μ) := by
    unfold longTwoStep
    rw [shiftSite4D_blockSite4D_false_cqsf x η hημ]
    dsimp only [U_cov, covSmoothQuarterConfig, E]
    have hbs2 : (blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) x η) = (x, η) :=
      (blockSiteEquiv hNf).symm_apply_apply (x, η)
    have hbs3 : (blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) x (Function.update η μ true)) = (x, Function.update η μ true) :=
      (blockSiteEquiv hNf).symm_apply_apply (x, Function.update η μ true)
    rw [hbs2,
      hbs3,
      extendTreeOne_coarseBlockBg_apply_cqsf, extendTreeOne_coarseBlockBg_apply_cqsf,
      hημ, Function.update_self]
    simp [mul_assoc]
    rfl
  have hprod_eq : stapledPathHolonomy U_cov (x, μ) η σ * (V (x, μ))⁻¹ =
      fwdTransPath U_cov (dblSite4D x) η σ *
        (E x η μ * E x (Function.update η μ true) μ) *
        (fwdTransPath U_cov (dblSite4D x) η σ)⁻¹ := by
    unfold stapledPathHolonomy
    dsimp only
    rw [hlong_eq]
    have hinv_conj : V (x, μ) * (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ *
        (V (x, μ))⁻¹ = (fwdTransPath U_cov (dblSite4D x) η σ)⁻¹ := by
      rw [← hfwd_conj]; group
    calc fwdTransPath U_cov (dblSite4D x) η σ *
            (E x η μ * E x (Function.update η μ true) μ * V (x, μ)) *
            (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ * (V (x, μ))⁻¹
        = fwdTransPath U_cov (dblSite4D x) η σ *
            (E x η μ * E x (Function.update η μ true) μ) *
            (V (x, μ) * (fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ)⁻¹ *
              (V (x, μ))⁻¹) := by group
      _ = fwdTransPath U_cov (dblSite4D x) η σ *
            (E x η μ * E x (Function.update η μ true) μ) *
            (fwdTransPath U_cov (dblSite4D x) η σ)⁻¹ := by rw [hinv_conj]
  have hinv_tr : F.wilsonPlaq ((stapledPathHolonomy U_cov (x, μ) η σ)⁻¹ * V (x, μ)) =
      F.wilsonPlaq (stapledPathHolonomy U_cov (x, μ) η σ * (V (x, μ))⁻¹) := by
    rw [← wilsonPlaq_inv_cqsf F ((stapledPathHolonomy U_cov (x, μ) η σ)⁻¹ * V (x, μ))]
    have h1 : ((stapledPathHolonomy U_cov (x, μ) η σ)⁻¹ * V (x, μ))⁻¹ =
        (V (x, μ))⁻¹ * (stapledPathHolonomy U_cov (x, μ) η σ * (V (x, μ))⁻¹) *
          ((V (x, μ))⁻¹)⁻¹ := by group
    rw [h1, wilsonPlaq_conj_cqsf F]
  rw [hinv_tr, hprod_eq, wilsonPlaq_conj_cqsf F]

/-- The Wilson character at a product `n * Δ` against the one at `n`: the difference is bounded
    by the product of the distances of `n` and `Δ` from one plus half the squared distance of
    `Δ` from one. -/
private lemma wilsonPlaq_mul_sub_le_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (n Δ : G) :
    |F.wilsonPlaq (n * Δ) - F.wilsonPlaq n| ≤
      frobNorm (F.rep.ρ n - 1) * frobNorm (F.rep.ρ Δ - 1) +
        (1 / 2 : ℝ) * frobNorm (F.rep.ρ Δ - 1) ^ 2 := by
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F Δ
  have hsplit : F.rep.ρ (n * Δ) - F.rep.ρ n =
      ((F.rep.ρ n)ᴴ - 1)ᴴ * (F.rep.ρ Δ - 1) + (F.rep.ρ Δ - 1) := by
    rw [F.rep.ρ_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have e1 : (Matrix.trace (F.rep.ρ (n * Δ) - F.rep.ρ n)).re =
      F.wilsonPlaq (n * Δ) - F.wilsonPlaq n := by
    rw [Matrix.trace_sub, Complex.sub_re]
    rfl
  have e2 : (Matrix.trace (((F.rep.ρ n)ᴴ - 1)ᴴ * (F.rep.ρ Δ - 1))).re =
      frobInner ((F.rep.ρ n)ᴴ - 1) (F.rep.ρ Δ - 1) := rfl
  have e3 : (Matrix.trace (F.rep.ρ Δ - 1)).re = F.wilsonPlaq Δ - F.wilsonPlaq 1 := by
    have h1 : F.wilsonPlaq 1 = (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re := by
      change (Matrix.trace (F.rep.ρ 1)).re = _
      rw [F.rep.ρ_one]
    rw [Matrix.trace_sub, Complex.sub_re, h1]
    rfl
  have e4 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (Matrix.trace M).re) hsplit
  simp only [Matrix.trace_add, Complex.add_re] at e4
  rw [e1, e2, e3] at e4
  have hab := abs_frobInner_le_mul_cqsf ((F.rep.ρ n)ᴴ - 1) (F.rep.ρ Δ - 1)
  have hn : frobNorm ((F.rep.ρ n)ᴴ - 1) = frobNorm (F.rep.ρ n - 1) := by
    have h : (F.rep.ρ n)ᴴ - 1 = (F.rep.ρ n - 1)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [h, frobNorm_conjTranspose]
  rw [hn] at hab
  have hsq := sq_nonneg (frobNorm (F.rep.ρ Δ - 1))
  have hlo := (abs_le.mp hab).1
  have hhi := (abs_le.mp hab).2
  rw [abs_le]
  constructor <;> linarith

/-- The distance between two products of two group elements in the carrier is at most the sum
    of the distances of the factors. -/
private lemma frobNorm_rep_mul_sub_le_cqsf {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g₁ g₂ h₁ h₂ : G) :
    frobNorm (F.rep.ρ (g₁ * g₂) - F.rep.ρ (h₁ * h₂)) ≤
      frobNorm (F.rep.ρ g₁ - F.rep.ρ h₁) + frobNorm (F.rep.ρ g₂ - F.rep.ρ h₂) := by
  have hsplit : F.rep.ρ (g₁ * g₂) - F.rep.ρ (h₁ * h₂) =
      (F.rep.ρ g₁ - F.rep.ρ h₁) * F.rep.ρ g₂ + F.rep.ρ h₁ * (F.rep.ρ g₂ - F.rep.ρ h₂) := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_rep_mul_right_cqsf, frobNorm_rep_mul_left_cqsf]

/-- The distance from one of a conjugate is the distance from one of the conjugated element. -/
private lemma frobNorm_rep_conj_sub_one_cqsf {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (h u : G) :
    frobNorm (F.rep.ρ (h * u * h⁻¹) - 1) = frobNorm (F.rep.ρ u - 1) := by
  have hc : F.rep.ρ h * F.rep.ρ h⁻¹ = 1 := (rep_inv_eq_cqsf F h).1
  have e : F.rep.ρ (h * u * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ u - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hc]
  rw [e, frobNorm_rep_conj_cqsf]

/-- The distance from one of `p * q⁻¹` is the distance between `q` and `p`. -/
private lemma frobNorm_rep_mul_inv_sub_one_cqsf {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (p q : G) :
    frobNorm (F.rep.ρ (p * q⁻¹) - 1) = frobNorm (F.rep.ρ q - F.rep.ρ p) := by
  have hc : F.rep.ρ q * F.rep.ρ q⁻¹ = 1 := (rep_inv_eq_cqsf F q).1
  have e : F.rep.ρ (p * q⁻¹) - 1 = (F.rep.ρ p - F.rep.ρ q) * F.rep.ρ q⁻¹ := by
    rw [F.rep.ρ_mul, Matrix.sub_mul, hc]
  rw [e, frobNorm_rep_mul_right_cqsf, frobNorm_sub_rev]

/-- The forward transverse transport of the smooth quarter-angle field from the corner of a
    block is the product of the exponentials of the shifts along its steps. -/
private lemma covSmoothQuarter_fwdTransPath_eval_cqsf
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (z : Site4D Nc) :
    let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
      (faithfulHomeomorph F).symm
        (expEucl (faithfulRange F) (isClosed_faithfulRange F)
          (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2))
    fwdTransPath (covSmoothQuarterConfig F hNf V) (dblSite4D z) η σ =
      (if η (σ 0) then E z ζ0 (σ 0) else 1) *
      (if η (σ 1) then E z ζ1 (σ 1) else 1) *
      (if η (σ 2) then E z ζ2 (σ 2) else 1) *
      (if η (σ 3) then E z ζ3 (σ 3) else 1) := by
  intro E ζ0 ζ1 ζ2 ζ3
  let U_cov := covSmoothQuarterConfig F hNf V
  have hcond_eq : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
      ζ α = false →
      condStepHol U_cov (blockSite4D (Nf := Nf) z ζ) α b = if b then E z ζ α else 1 := by
    intro z ζ α b hζ
    cases b
    · simp [condStepHol]
    · simp only [condStepHol, Bool.cond_true, ↓reduceIte]
      dsimp only [U_cov, covSmoothQuarterConfig, E]
      have hbs1 : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) z ζ) = (z, ζ) :=
        (blockSiteEquiv hNf).symm_apply_apply (z, ζ)
      rw [hbs1, extendTreeOne_coarseBlockBg_apply_cqsf, hζ]
      simp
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
  change fwdTransPath U_cov (dblSite4D z) η σ = _
  unfold fwdTransPath
  dsimp only
  have hw0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z ζ0 :=
    (blockSite4D_zeroParity z).symm
  rw [hw0, condStepSite_blockSite4D_cqsf z ζ0 (σ 0) (η (σ 0)) hz0,
    condStepSite_blockSite4D_cqsf z ζ1 (σ 1) (η (σ 1)) hz1,
    condStepSite_blockSite4D_cqsf z ζ2 (σ 2) (η (σ 2)) hz2,
    hcond_eq z ζ0 (σ 0) _ hz0, hcond_eq z ζ1 (σ 1) _ hz1,
    hcond_eq z ζ2 (σ 2) _ hz2, hcond_eq z ζ3 (σ 3) _ hz3]

/-- **`CQSF3a′` (`covSmoothQuarter_stapledPath_reduction_of_gradBound`):** the stapled-path
    reduction of `CQSF3a` with a bound in the place of the constancy of the coarse curvature.
    FROM `frobNorm (covCurvGrad F V z α a b) ≤ η_g` at every site and a bound `s ≤ 1 / 4` of the
    quarter-angle shifts, for every coarse link `(x, μ)`, every face offset `η` and every order
    `σ` of the transverse steps:
    1. `frobNorm (ρ (V (x, μ) * fwdTransPath U_cov (dbl (x + μ)) η σ * (V (x, μ))⁻¹) -
        ρ (fwdTransPath U_cov (dbl x) η σ)) ≤ 8 * η_g`;
    2. `|wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)) -
        wilsonPlaq (E x η μ * E x (update η μ true) μ)| ≤
        8 * η_g * frobNorm (ρ (E x η μ * E x (update η μ true) μ) - 1) + (8 * η_g) ^ 2 / 2`.
    At `η_g = 0` both are the identities of `CQSF3a`. -/
theorem covSmoothQuarter_stapledPath_reduction_of_gradBound
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) {η_g s : ℝ} (hη_nn : 0 ≤ η_g) (hs4 : 4 * s ≤ 1)
    (hsh : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ α‖ ≤ s)
    (hgrad : ∀ (z : Site4D Nc) (α a b : Fin 4), frobNorm (covCurvGrad F V z α a b) ≤ η_g)
    (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (hη : η ∈ faceOffsets4D μ)
    (σ : Equiv.Perm (Fin 4)) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
      (faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
    let U_cov := covSmoothQuarterConfig F hNf V
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    frobNorm (F.rep.ρ (V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ *
        (V (x, μ))⁻¹) - F.rep.ρ (fwdTransPath U_cov (dblSite4D x) η σ)) ≤ 8 * η_g ∧
    |F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)) -
        F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)| ≤
      8 * η_g * frobNorm (F.rep.ρ (E x η μ * E x (Function.update η μ true) μ) - 1) +
        (8 * η_g) ^ 2 / 2 := by
  intro H hCl E U_cov U_nt
  -- one exponential of a shift, carried back by the coarse link
  have hE_near : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
      frobNorm (F.rep.ρ (V (x, μ) * E (shiftSite4D x μ) ζ α * (V (x, μ))⁻¹) -
        F.rep.ρ (E x ζ α)) ≤ 2 * η_g := fun ζ α ↦ by
    have hrep : ∀ (z : Site4D Nc) (ζ' : Fin 4 → Bool) (α' : Fin 4),
        F.rep.ρ (E z ζ' α') =
          NormedSpace.exp
            (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ' α')).1 :=
      fun z ζ' α' ↦ by
        have happ := (faithfulHomeomorph F).apply_symm_apply
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ' α'))
        exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [F.rep.ρ_mul, F.rep.ρ_mul, hrep, hrep, ← exp_conj_rep_cqsf F (V (x, μ))]
    have hA_eq : ∀ (z : Site4D Nc),
        (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α)).1 =
          ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V z α ρ := fun z ↦ by
      unfold smoothQuarterLinShift coarseCurvMat
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]; rfl
    have hdiff : F.rep.ρ (V (x, μ)) *
        (chartToLie H hCl
          (smoothQuarterLinShift (coarseCurvVec F V) (shiftSite4D x μ) ζ α)).1 *
        F.rep.ρ (V (x, μ))⁻¹ -
        (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1 =
        ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • covCurvGrad F V x μ α ρ := by
      rw [hA_eq, hA_eq, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      rfl
    have hqc_le : ∀ p q : Bool, |quarterCoeff p q| ≤ 1 / 4 := fun p q ↦ by
      cases p <;> cases q <;> simp only [quarterCoeff] <;> norm_num
    have hnorm : frobNorm (F.rep.ρ (V (x, μ)) *
        (chartToLie H hCl
          (smoothQuarterLinShift (coarseCurvVec F V) (shiftSite4D x μ) ζ α)).1 *
        F.rep.ρ (V (x, μ))⁻¹ -
        (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1) ≤ η_g := by
      rw [hdiff]
      refine (frobNorm_sum_le _ _).trans ?_
      calc (∑ ρ : Fin 4,
              frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℂ) • covCurvGrad F V x μ α ρ))
          ≤ ∑ _ρ : Fin 4, ((1 / 4 : ℝ) * η_g) := Finset.sum_le_sum fun ρ _ ↦ by
            have hfn : frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℂ) • covCurvGrad F V x μ α ρ) =
                |quarterCoeff (ζ α) (ζ ρ)| * frobNorm (covCurvGrad F V x μ α ρ) := by
              change frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℝ) • _) = _
              rw [frobNorm_smul]
            rw [hfn]
            exact mul_le_mul (hqc_le _ _) (hgrad x μ α ρ) (frobNorm_nonneg _) (by norm_num)
        _ = η_g := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hsumAB : frobNorm (F.rep.ρ (V (x, μ)) *
        (chartToLie H hCl
          (smoothQuarterLinShift (coarseCurvVec F V) (shiftSite4D x μ) ζ α)).1 *
        F.rep.ρ (V (x, μ))⁻¹) +
        frobNorm (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1 ≤
        1 / 2 := by
      rw [frobNorm_rep_conj_cqsf, frobNorm_chartToLie, frobNorm_chartToLie]
      have h1 := hsh (shiftSite4D x μ) ζ α
      have h2 := hsh x ζ α
      linarith
    exact (frobNorm_exp_sub_exp_le hsumAB).trans (by linarith)
  have hconj_ite : ∀ (ζ : Fin 4 → Bool) (α : Fin 4) (b : Bool),
      frobNorm (F.rep.ρ (V (x, μ) * (if b then E (shiftSite4D x μ) ζ α else 1) *
        (V (x, μ))⁻¹) - F.rep.ρ (if b then E x ζ α else 1)) ≤ 2 * η_g := fun ζ α b ↦ by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_inv_cancel, sub_self,
        frobNorm_zero]
      linarith
    · simp only [↓reduceIte]
      exact hE_near ζ α
  -- part 1: the forward transport of the next block, carried back by the coarse link
  have hfwd_near : frobNorm (F.rep.ρ (V (x, μ) *
      fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹) -
      F.rep.ρ (fwdTransPath U_cov (dblSite4D x) η σ)) ≤ 8 * η_g := by
    have hev : ∀ z : Site4D Nc, fwdTransPath U_cov (dblSite4D z) η σ =
        (if η (σ 0) then E z (fun _ ↦ false) (σ 0) else 1) *
        (if η (σ 1) then E z (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1) *
        (if η (σ 2) then E z
          (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
          (σ 2) else 1) *
        (if η (σ 3) then E z
          (Function.update (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0)))
            (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) else 1) := fun z ↦
      covSmoothQuarter_fwdTransPath_eval_cqsf F hNf V η σ z
    rw [hev (shiftSite4D x μ), hev x]
    have hmul4 : ∀ p q r t v : G,
        v * (p * q * r * t) * v⁻¹ =
          (v * p * v⁻¹) * (v * q * v⁻¹) * (v * r * v⁻¹) * (v * t * v⁻¹) := fun p q r t v ↦ by
      group
    rw [hmul4]
    have m1 := frobNorm_rep_mul_sub_le_cqsf F
      (V (x, μ) * (if η (σ 0) then E (shiftSite4D x μ) (fun _ ↦ false) (σ 0) else 1) *
          (V (x, μ))⁻¹ *
        (V (x, μ) * (if η (σ 1) then E (shiftSite4D x μ)
          (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1) * (V (x, μ))⁻¹) *
        (V (x, μ) * (if η (σ 2) then E (shiftSite4D x μ)
          (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
          (σ 2) else 1) * (V (x, μ))⁻¹))
      (V (x, μ) * (if η (σ 3) then E (shiftSite4D x μ)
        (Function.update (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) else 1) * (V (x, μ))⁻¹)
      ((if η (σ 0) then E x (fun _ ↦ false) (σ 0) else 1) *
        (if η (σ 1) then E x (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1) *
        (if η (σ 2) then E x
          (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
          (σ 2) else 1))
      (if η (σ 3) then E x
        (Function.update (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) else 1)
    have m2 := frobNorm_rep_mul_sub_le_cqsf F
      (V (x, μ) * (if η (σ 0) then E (shiftSite4D x μ) (fun _ ↦ false) (σ 0) else 1) *
          (V (x, μ))⁻¹ *
        (V (x, μ) * (if η (σ 1) then E (shiftSite4D x μ)
          (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1) * (V (x, μ))⁻¹))
      (V (x, μ) * (if η (σ 2) then E (shiftSite4D x μ)
        (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) else 1) * (V (x, μ))⁻¹)
      ((if η (σ 0) then E x (fun _ ↦ false) (σ 0) else 1) *
        (if η (σ 1) then E x (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1))
      (if η (σ 2) then E x
        (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) else 1)
    have m3 := frobNorm_rep_mul_sub_le_cqsf F
      (V (x, μ) * (if η (σ 0) then E (shiftSite4D x μ) (fun _ ↦ false) (σ 0) else 1) *
        (V (x, μ))⁻¹)
      (V (x, μ) * (if η (σ 1) then E (shiftSite4D x μ)
        (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1) * (V (x, μ))⁻¹)
      (if η (σ 0) then E x (fun _ ↦ false) (σ 0) else 1)
      (if η (σ 1) then E x (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) else 1)
    have c0 := hconj_ite (fun _ ↦ false) (σ 0) (η (σ 0))
    have c1 := hconj_ite (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
    have c2 := hconj_ite
      (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2))
    have c3 := hconj_ite
      (Function.update (Function.update (Function.update (fun _ ↦ false) (σ 0) (η (σ 0)))
        (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3))
    linarith
  refine ⟨hfwd_near, ?_⟩
  -- part 2: the stapled path against the two exponentials along the coarse link
  have hst_nt : stapledPathHolonomy U_nt (x, μ) η σ = stapledPathHolonomy U_cov (x, μ) η σ := by
    dsimp only [U_nt]
    rw [extendTreeOne_covSmoothQuarterNonTree_eq_gauge_cqsf F hNf V,
      stapledPathHolonomy_gaugeTransform_cqsf hNf]
    have hg1 : ∀ z : Site4D Nc, intraBlockTreeGauge hNf U_cov (dblSite4D z) = 1 := fun z ↦ by
      unfold intraBlockTreeGauge
      have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
        (blockSite4D_zeroParity z).symm
      have hbs0 : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) z (fun _ ↦ false)) = (z, fun _ ↦ false) :=
        (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
      rw [h0, hbs0]
      simp [fwdTransPath, condStepHol]
    rw [hg1 x, hg1 (shiftSite4D x μ), inv_one, one_mul, mul_one]
  have hημ : η μ = false := (Finset.mem_filter.mp hη).2
  have hlong_eq : longTwoStep U_cov (blockSite4D x η) μ =
      E x η μ * E x (Function.update η μ true) μ * V (x, μ) := by
    unfold longTwoStep
    rw [shiftSite4D_blockSite4D_false_cqsf x η hημ]
    dsimp only [U_cov, covSmoothQuarterConfig, E]
    have hbs2 : (blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) x η) = (x, η) :=
      (blockSiteEquiv hNf).symm_apply_apply (x, η)
    have hbs3 : (blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) x (Function.update η μ true)) = (x, Function.update η μ true) :=
      (blockSiteEquiv hNf).symm_apply_apply (x, Function.update η μ true)
    rw [hbs2,
      hbs3,
      extendTreeOne_coarseBlockBg_apply_cqsf, extendTreeOne_coarseBlockBg_apply_cqsf,
      hημ, Function.update_self]
    simp [mul_assoc]
    rfl
  -- the path, times the inverse of the coarse link, is the conjugate of the two exponentials
  -- times the defect of the two forward transports
  have hprod_eq : stapledPathHolonomy U_cov (x, μ) η σ * (V (x, μ))⁻¹ =
      (fwdTransPath U_cov (dblSite4D x) η σ *
        (E x η μ * E x (Function.update η μ true) μ) *
        (fwdTransPath U_cov (dblSite4D x) η σ)⁻¹) *
      (fwdTransPath U_cov (dblSite4D x) η σ *
        (V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ *
          (V (x, μ))⁻¹)⁻¹) := by
    unfold stapledPathHolonomy
    dsimp only
    rw [hlong_eq]
    group
  have hinv_tr : F.wilsonPlaq ((stapledPathHolonomy U_cov (x, μ) η σ)⁻¹ * V (x, μ)) =
      F.wilsonPlaq (stapledPathHolonomy U_cov (x, μ) η σ * (V (x, μ))⁻¹) := by
    rw [← wilsonPlaq_inv_cqsf F ((stapledPathHolonomy U_cov (x, μ) η σ)⁻¹ * V (x, μ))]
    have h1 : ((stapledPathHolonomy U_cov (x, μ) η σ)⁻¹ * V (x, μ))⁻¹ =
        (V (x, μ))⁻¹ * (stapledPathHolonomy U_cov (x, μ) η σ * (V (x, μ))⁻¹) *
          ((V (x, μ))⁻¹)⁻¹ := by group
    rw [h1, wilsonPlaq_conj_cqsf F]
  rw [hst_nt, hinv_tr, hprod_eq]
  have hW := wilsonPlaq_mul_sub_le_cqsf F
    (fwdTransPath U_cov (dblSite4D x) η σ *
      (E x η μ * E x (Function.update η μ true) μ) *
      (fwdTransPath U_cov (dblSite4D x) η σ)⁻¹)
    (fwdTransPath U_cov (dblSite4D x) η σ *
      (V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹)⁻¹)
  rw [wilsonPlaq_conj_cqsf F] at hW
  have hn_eq := frobNorm_rep_conj_sub_one_cqsf F (fwdTransPath U_cov (dblSite4D x) η σ)
    (E x η μ * E x (Function.update η μ true) μ)
  have hΔ_eq := frobNorm_rep_mul_inv_sub_one_cqsf F (fwdTransPath U_cov (dblSite4D x) η σ)
    (V (x, μ) * fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹)
  rw [hn_eq, hΔ_eq] at hW
  have hn_nn := frobNorm_nonneg (F.rep.ρ (E x η μ * E x (Function.update η μ true) μ) - 1)
  have hΔ_nn := frobNorm_nonneg (F.rep.ρ (V (x, μ) *
    fwdTransPath U_cov (dblSite4D (shiftSite4D x μ)) η σ * (V (x, μ))⁻¹) -
    F.rep.ρ (fwdTransPath U_cov (dblSite4D x) η σ))
  have hprod := mul_le_mul_of_nonneg_left hfwd_near hn_nn
  have hsq := pow_le_pow_left₀ hΔ_nn hfwd_near 2
  linarith

private lemma rademacher_faceOffsets_ortho_cqsf (μ : Fin 4) {ν₁ ν₂ : Fin 4}
    (hν₁ : ν₁ ∈ Finset.univ.erase μ) (hν₂ : ν₂ ∈ Finset.univ.erase μ) :
    (∑ η ∈ faceOffsets4D μ,
      (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
        (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) =
    if ν₁ = ν₂ then (1 / 2 : ℝ) else 0 := by
  by_cases heq : ν₁ = ν₂
  · subst heq
    simp only [↓reduceIte]
    have hconst : ∀ η ∈ faceOffsets4D μ,
        (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
          (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) = (1 / 16 : ℝ) := fun η _ ↦ by
      cases η ν₁ <;> norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_faceOffsets4D μ, nsmul_eq_mul]
    norm_num
  · simp only [heq, ↓reduceIte]
    have hneμ : ν₁ ≠ μ := (Finset.mem_erase.mp hν₁).1
    let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun η ↦ Function.update η ν₁ (!η ν₁)
        invFun := fun η ↦ Function.update η ν₁ (!η ν₁)
        left_inv := fun η ↦ by
          funext α; by_cases h : α = ν₁
          · subst h; simp
          · simp [h]
        right_inv := fun η ↦ by
          funext α; by_cases h : α = ν₁
          · subst h; simp
          · simp [h] }
    have hmem : ∀ η, η ∈ faceOffsets4D μ ↔ flip η ∈ faceOffsets4D μ := fun η ↦ by
      simp [faceOffsets4D, flip, Function.update_of_ne hneμ.symm]
    have hreidx :
        (∑ η ∈ faceOffsets4D μ,
          (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
            (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) =
        ∑ η ∈ faceOffsets4D μ,
          (if flip η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
            (if flip η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) :=
      (Finset.sum_equiv flip (fun η ↦ hmem η) (fun η _ ↦ rfl)).symm
    have hflip :
        (∑ η ∈ faceOffsets4D μ,
          (if flip η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
            (if flip η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) =
        -(∑ η ∈ faceOffsets4D μ,
          (if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
            (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      have h1 : flip η ν₁ = !η ν₁ := by simp [flip]
      have h2 : flip η ν₂ = η ν₂ := by simp [flip, Function.update_of_ne (Ne.symm heq)]
      rw [h1, h2]
      cases η ν₁ <;> cases η ν₂ <;> norm_num
    have hsum_neg := hreidx.trans hflip
    linarith

private lemma frobInner_skew_cube_zero_cqsf {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hskew : Xᴴ = -X) : frobInner X (X * X) = 0 := by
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
          = -(-Matrix.trace (Xᴴ * (X * X))) := by abel
        _ = -(star (Matrix.trace (Xᴴ * (X * X)))) := by rw [h1]
    have hre1 := congrArg Complex.re htr
    simpa [Complex.neg_re, Complex.star_def, Complex.conj_re] using hre1
  linarith

private lemma skew_exp_frobNorm_sq_taylor_cqsf {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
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
      frobInner_skew_cube_zero_cqsf hskew, mul_zero, zero_add]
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

private lemma frobNorm_sq_diff_le_cqsf {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobNorm A ^ 2 - frobNorm B ^ 2| ≤
      frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) := by
  have hA0 := frobNorm_nonneg A
  have hB0 := frobNorm_nonneg B
  have hD0 := frobNorm_nonneg (A - B)
  have hle1 : frobNorm A ≤ frobNorm B + frobNorm (A - B) := by
    have h : A = B + (A - B) := by abel
    conv_lhs => rw [h]
    exact frobNorm_add_le B (A - B)
  have hle2 : frobNorm B ≤ frobNorm A + frobNorm (A - B) := by
    have h : B = A + (-(A - B)) := by abel
    conv_lhs => rw [h]
    exact (frobNorm_add_le A (-(A - B))).trans_eq (by rw [frobNorm_neg])
  have habs_sub : |frobNorm A - frobNorm B| ≤ frobNorm (A - B) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hfac : |frobNorm A ^ 2 - frobNorm B ^ 2| =
      |frobNorm A - frobNorm B| * (frobNorm A + frobNorm B) := by
    have h : frobNorm A ^ 2 - frobNorm B ^ 2 =
        (frobNorm A - frobNorm B) * (frobNorm A + frobNorm B) := by ring
    rw [h, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ frobNorm A + frobNorm B)]
  rw [hfac]
  exact mul_le_mul habs_sub (by linarith) (by linarith) hD0

set_option maxHeartbeats 1600000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CQSF3b` (`covSmoothQuarter_stapledWireDeficit_eighth_le`):**
    Exact non-Abelian stapled-wire variance `(1 / 8) * S_W(V) + O(|P_c| * δ_V^{3/2})` at
    `U_nt = extendTreeOne (covSmoothQuarterNonTree F hNf V)` for every compact Lie group `G`,
    every faithful carrier `F`, and every covariantly constant small-field `V` (zero global gauge
    fixing, arbitrarily large `V(x, μ) ∈ G`!):
    `|(∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
      (a / 8) * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      400 * a * |Plaquette4D Nc| * δ_V ^ (3 / 2 : ℝ)`. -/
theorem covSmoothQuarter_stapledWireDeficit_eighth_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a : ℝ} (ha : 0 ≤ a)
    {V : Link4D Nc → G} {δ_V : ℝ} (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α a b : Fin 4), covCurvGrad F V z α a b = 0) :
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    |(∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
      (a / 8 : ℝ) * ∑ p_c : Plaquette4D Nc,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      400 * a * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
  let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
    (faithfulHomeomorph F).symm
      (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
  have hM_10 : M ≤ 1 / 10 := by dsimp only [M]; linarith
  have hpow32 : δ_V ^ (3 / 2 : ℝ) = δ_V * Real.sqrt δ_V := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hδ_nn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hrt2 : Real.sqrt (2 * δ_V) ≤ 2 * Real.sqrt δ_V := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    nlinarith [Real.sqrt_nonneg δ_V]
  have hδ_le_rt : δ_V ≤ (1 / 120 : ℝ) * Real.sqrt δ_V := by
    have h1 : Real.sqrt δ_V ≤ 1 / 120 :=
      (Real.sqrt_le_sqrt (by linarith : δ_V ≤ 2 * δ_V)).trans (by linarith)
    have hsq : Real.sqrt δ_V * Real.sqrt δ_V = δ_V := Real.mul_self_sqrt hδ_nn
    nlinarith [Real.sqrt_nonneg δ_V]
  have hcurv_spec : ∀ (z : Site4D Nc) (α β : Fin 4),
      frobNorm (coarseCurvMat F V z α β) ≤ M ∧
      (∀ (hlt : α < β),
        F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩)) =
          NormedSpace.exp (coarseCurvMat F V z α β)) := fun z α β ↦ by
    have hfn_sp : ∀ (a b : Fin 4) (h : a < b),
        ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)))‖ ≤ M ∧
        expEucl H hCl (logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)))) =
          faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) := fun a b h ↦ by
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩))
      rw [hs1] at hid
      have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (z, ⟨(a, b), h⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      have hM_def : M = 2 * Real.sqrt (2 * δ_V) := rfl
      have hsp := logVec_spec_of_frobNorm_lt_half_cqsf F
        (g := plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) (by linarith)
      exact ⟨hsp.1.trans (by linarith), hsp.2.2⟩
    refine ⟨?_, fun hlt ↦ ?_⟩
    · unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      by_cases h1 : α < β
      · simp only [h1, ↓reduceDIte]; exact (hfn_sp α β h1).1
      · by_cases h2 : β < α
        · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact (hfn_sp β α h2).1
        · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
    · unfold coarseCurvMat coarseCurvVec; simp only [hlt, ↓reduceDIte]
      exact (congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) (hfn_sp α β hlt).2).symm
  -- Per-coarse-link bound: `|(a*d - stapledLinkAct) - (a/16) ∑_{ν≠μ} D(V)| ≤ 500 a δ^{3/2}`.
  have hlink_bd : ∀ (x : Site4D Nc) (μ : Fin 4),
      |(a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt (x, μ) (V (x, μ))) -
        (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)| ≤
      500 * a * (δ_V * Real.sqrt δ_V) := by
    intro x μ
    -- Step 1: exact reduction of `a * d - stapledLinkAct` to the 8-element `faceOffsets4D μ` sum.
    have hact_red : a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt (x, μ) (V (x, μ)) =
        (a / 8 : ℝ) * ∑ η ∈ faceOffsets4D μ,
          ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) := by
      rw [stapledLinkAct_def]
      have hconst_d : a * (d : ℝ) =
          (a / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (d : ℝ) := by
        rw [Finset.sum_const, card_faceOffsets4D μ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        norm_num [Nat.factorial]; ring
      rw [hconst_d, ← mul_sub, ← Finset.sum_sub_distrib]
      have hinner : ∀ η ∈ faceOffsets4D μ,
          (∑ _σ : Equiv.Perm (Fin 4), (d : ℝ)) -
            (∑ σ : Equiv.Perm (Fin 4),
              F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ))) =
          24 * ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) :=
        fun η hη ↦ by
          rw [← Finset.sum_sub_distrib]
          have hσ : ∀ σ : Equiv.Perm (Fin 4),
              (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)) =
              (d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ) := fun σ ↦ by
            rw [(covSmoothQuarter_stapledPath_exact_reduction F hNf V hcov_const x μ η hη σ).2]
          simp_rw [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
            Fintype.card_fin]
          norm_num [Nat.factorial]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      ring
    -- Step 2: per-`η` quadratic deficit approximation for `E x η μ * E x (upd η μ true) μ`.
    let S_mat : (Fin 4 → Bool) → Matrix (Fin d) (Fin d) ℂ := fun η ↦
      ∑ ν ∈ Finset.univ.erase μ,
        (((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) • coarseCurvMat F V x μ ν
    have hη_approx : ∀ η ∈ faceOffsets4D μ,
        |((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
          (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2| ≤ 400 * (δ_V * Real.sqrt δ_V) := fun η hη ↦ by
      have hημ : η μ = false := (Finset.mem_filter.mp hη).2
      let A₀ := (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x η μ)).1
      let A₁ := (chartToLie H hCl
        (smoothQuarterLinShift (coarseCurvVec F V) x (Function.update η μ true) μ)).1
      have hA_le : ∀ ζ : Fin 4 → Bool,
          frobNorm (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ)).1 ≤
            (3 / 4 : ℝ) * M := fun ζ ↦ by
        rw [frobNorm_chartToLie]
        have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
          cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
        unfold smoothQuarterLinShift
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
        have hdiag0 : coarseCurvVec F V x μ μ = 0 := by unfold coarseCurvVec; simp
        rw [hdiag0, smul_zero, zero_add]
        refine (norm_sum_le _ _).trans ?_
        calc (∑ ν ∈ Finset.univ.erase μ, ‖quarterCoeff (ζ μ) (ζ ν) • coarseCurvVec F V x μ ν‖)
            ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * M) := by
              refine Finset.sum_le_sum fun ν _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, ← frobNorm_chartToLie H hCl]
              exact mul_le_mul (hqc_le _ _) (hcurv_spec x μ ν).1 (frobNorm_nonneg _) (by norm_num)
          _ = (3 / 4 : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ μ),
                Finset.card_univ, Fintype.card_fin]; norm_num; ring
      have hA₀_le : frobNorm A₀ ≤ M := (hA_le η).trans (by linarith)
      have hA₁_le : frobNorm A₁ ≤ M := (hA_le _).trans (by linarith)
      have hsum_eq : A₀ + A₁ = S_mat η := by
        have hA_sum : ∀ ζ : Fin 4 → Bool,
            (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ)).1 =
              ∑ ν ∈ Finset.univ.erase μ,
                ((quarterCoeff (ζ μ) (ζ ν) : ℝ) : ℂ) • coarseCurvMat F V x μ ν := fun ζ ↦ by
          unfold smoothQuarterLinShift coarseCurvMat
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          have hdiag0 : coarseCurvVec F V x μ μ = 0 := by unfold coarseCurvVec; simp
          rw [hdiag0, smul_zero, zero_add, map_sum, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul]; rfl
        dsimp only [A₀, A₁, S_mat]
        rw [hA_sum η, hA_sum (Function.update η μ true), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
        rw [hημ, Function.update_self, Function.update_of_ne hne, ← add_smul]
        congr 1
        cases η ν <;> simp only [quarterCoeff] <;> norm_num
      have hrep_E : ∀ ζ : Fin 4 → Bool,
          F.rep.ρ (E x ζ μ) =
            NormedSpace.exp
              (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ)).1 :=
        fun ζ ↦ by
          have happ := (faithfulHomeomorph F).apply_symm_apply
            (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ))
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      obtain ⟨hprod_eq, hq_le⟩ := two_exp_mul_quad_cqsf (by linarith : M ≤ 1 / 8) hA₀_le hA₁_le
      have hdiff_le : frobNorm (F.rep.ρ (E x η μ * E x (Function.update η μ true) μ) - 1 -
          S_mat η) ≤ 80 * δ_V := by
        rw [F.rep.ρ_mul, hrep_E η, hrep_E _, hprod_eq, hsum_eq]
        have hsub : 1 + S_mat η +
            ((NormedSpace.exp A₀ - 1 - A₀) + (NormedSpace.exp A₁ - 1 - A₁) +
              (A₀ + (NormedSpace.exp A₀ - 1 - A₀)) * (NormedSpace.exp A₁ - 1)) - 1 - S_mat η =
            (NormedSpace.exp A₀ - 1 - A₀) + (NormedSpace.exp A₁ - 1 - A₁) +
              (A₀ + (NormedSpace.exp A₀ - 1 - A₀)) * (NormedSpace.exp A₁ - 1) := by abel
        rw [hsub]
        have ha02 : frobNorm A₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hA₀_le 2
        have ha12 : frobNorm A₁ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hA₁_le 2
        nlinarith [hq_le, hM_sq]
      have hS_norm : frobNorm (S_mat η) ≤ (3 / 2 : ℝ) * M := by
        rw [← hsum_eq]
        exact (frobNorm_add_le A₀ A₁).trans
          (by linarith [hA_le η, hA_le (Function.update η μ true)])
      set A_u := F.rep.ρ (E x η μ * E x (Function.update η μ true) μ) - 1
      have hsq_d := frobNorm_sq_diff_le_cqsf A_u (S_mat η)
      have hid_u := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (E x η μ * E x (Function.update η μ true) μ)
      rw [hs1] at hid_u
      rw [hid_u]
      have h1 : frobNorm (A_u - S_mat η) * (2 * frobNorm (S_mat η) + frobNorm (A_u - S_mat η)) ≤
          80 * δ_V * (3 * M + 80 * δ_V) :=
        mul_le_mul hdiff_le (by linarith)
          (by linarith [frobNorm_nonneg (S_mat η), frobNorm_nonneg (A_u - S_mat η)])
          (by positivity)
      have hsq_bd : |frobNorm A_u ^ 2 - frobNorm (S_mat η) ^ 2| ≤ 80 * δ_V * (3 * M + 80 * δ_V) :=
        hsq_d.trans h1
      have hcoef : (1 / 2 : ℝ) * (80 * δ_V * (3 * M + 80 * δ_V)) ≤ 400 * (δ_V * Real.sqrt δ_V) := by
        have hrt2' : Real.sqrt (2 * δ_V) ≤ (3 / 2 : ℝ) * Real.sqrt δ_V := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
            have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)
            rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
          exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg δ_V)
        have h3M : 3 * M + 80 * δ_V ≤ 10 * Real.sqrt δ_V := by
          dsimp only [M]; linarith [Real.sqrt_nonneg δ_V]
        have h80 : (0 : ℝ) ≤ 80 * δ_V := mul_nonneg (by norm_num) hδ_nn
        have hmul := mul_le_mul_of_nonneg_left h3M h80
        calc (1 / 2 : ℝ) * (80 * δ_V * (3 * M + 80 * δ_V))
            ≤ (1 / 2 : ℝ) * (80 * δ_V * (10 * Real.sqrt δ_V)) := by linarith
          _ = 400 * (δ_V * Real.sqrt δ_V) := by ring
      have hlr := abs_le.mp hsq_bd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Step 3: exact Rademacher orthogonality over `faceOffsets4D μ`.
    have hrad_sum :
        (∑ η ∈ faceOffsets4D μ, (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2) =
        (1 / 4 : ℝ) * ∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2 := by
      have hexp_sq : ∀ η : Fin 4 → Bool,
          frobNorm (S_mat η) ^ 2 =
          ∑ ν₁ ∈ Finset.univ.erase μ, ∑ ν₂ ∈ Finset.univ.erase μ,
            ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
              (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
              frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂) := fun η ↦ by
        rw [← frobInner_self_eq_frobNorm_sq]
        dsimp only [S_mat]
        have hlin_l : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
            (B : Matrix (Fin d) (Fin d) ℂ),
            frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := fun s f B ↦ by
          refine Finset.induction_on s (by simp [frobInner]) fun a s' ha ih ↦ ?_
          rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]
        have hlin_r : ∀ (s : Finset (Fin 4)) (A : Matrix (Fin d) (Fin d) ℂ)
            (f : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
            frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := fun s A f ↦ by
          refine Finset.induction_on s (by simp [frobInner]) fun a s' ha ih ↦ ?_
          rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right, ih]
        rw [hlin_l]
        refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
        rw [hlin_r]
        refine Finset.sum_congr rfl fun ν₂ _ ↦ ?_
        have hsm1 : ∀ (c : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ),
            frobInner ((c : ℂ) • P) Q = c * frobInner P Q := fun c P Q ↦ by
          change frobInner (c • P) Q = c * frobInner P Q; exact frobInner_smul_left c P Q
        have hsm2 : ∀ (c : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ),
            frobInner P ((c : ℂ) • Q) = c * frobInner P Q := fun c P Q ↦ by
          change frobInner P (c • Q) = c * frobInner P Q; exact frobInner_smul_right P Q c
        cases η ν₁ <;> cases η ν₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [hsm1, hsm2] <;> ring
      rw [← Finset.mul_sum]
      simp_rw [hexp_sq]
      rw [Finset.sum_comm]
      have hswap :
          (∑ ν₁ ∈ Finset.univ.erase μ,
            ∑ η ∈ faceOffsets4D μ, ∑ ν₂ ∈ Finset.univ.erase μ,
              ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
                frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂)) =
          ∑ ν₁ ∈ Finset.univ.erase μ,
            (1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν₁) ^ 2 := by
        refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_
        rw [Finset.sum_comm]
        have hdiag : ∀ ν₂ ∈ Finset.univ.erase μ,
            (∑ η ∈ faceOffsets4D μ,
              ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
                frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂)) =
            (if ν₁ = ν₂ then (1 / 2 : ℝ) else 0) *
              frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂) := fun ν₂ hν₂ ↦ by
          rw [← Finset.sum_mul, rademacher_faceOffsets_ortho_cqsf μ hν₁ hν₂]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_eq_single ν₁]
        · simp [frobInner_self_eq_frobNorm_sq]
        · intro ν₂ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hν₁ hnot
      rw [hswap, ← Finset.mul_sum]; ring
    -- Step 4: compare `(1 / 2) frobNorm (coarseCurvMat F V x μ ν)^2` with `D(V_{x, {μ, ν}})`.
    have hcurv_to_D : ∀ ν ∈ Finset.univ.erase μ,
        |(1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 -
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)| ≤ 16 * δ_V ^ 2 := fun ν hν ↦ by
      have hpair_tay : ∀ {a b : Fin 4} (hlt : a < b),
          |(1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x a b) ^ 2 -
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(a, b), hlt⟩)))| ≤ 16 * δ_V ^ 2 :=
        fun {a b} hlt ↦ by
          set X_p := coarseCurvMat F V x a b
          have hXp_skew : X_pᴴ = -X_p := (chartToLie H hCl (coarseCurvVec F V x a b)).2.1
          have htay := skew_exp_frobNorm_sq_taylor_cqsf hXp_skew
          rw [← (hcurv_spec x a b).2 hlt] at htay
          have hid_V := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
            (plaquetteHolonomy4D V (x, ⟨(a, b), hlt⟩))
          rw [hs1] at hid_V
          rw [hid_V]
          have hXp_M : frobNorm X_p ≤ M := (hcurv_spec x a b).1
          have hlr := abs_le.mp htay
          have hXp_10 : frobNorm X_p ≤ 1 / 10 := hXp_M.trans hM_10
          have hXp2_100 : frobNorm X_p ^ 2 ≤ 1 / 100 := by
            have h := pow_le_pow_left₀ (frobNorm_nonneg _) hXp_10 2
            norm_num at h; exact h
          have hXp4_le : frobNorm X_p ^ 4 ≤ (1 / 100 : ℝ) * frobNorm X_p ^ 2 := by
            have h := mul_le_mul_of_nonneg_right hXp2_100 (sq_nonneg (frobNorm X_p))
            nlinarith
          have hD := hV (x, ⟨(a, b), hlt⟩)
          have hXp2_bd : (2 / 5 : ℝ) * frobNorm X_p ^ 2 ≤ δ_V := by linarith [hlr.1, hlr.2]
          have hX4 : frobNorm X_p ^ 4 ≤ (25 / 4 : ℝ) * δ_V ^ 2 := by
            have h0 : (0 : ℝ) ≤ (2 / 5) * frobNorm X_p ^ 2 := by positivity
            have h := pow_le_pow_left₀ h0 hXp2_bd 2
            nlinarith
          exact abs_le.mpr ⟨by linarith [hlr.1, hlr.2, sq_nonneg δ_V],
            by linarith [hlr.1, hlr.2, sq_nonneg δ_V]⟩
      have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · simp only [hlt, ↓reduceDIte]; exact hpair_tay hlt
      · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
        simp only [hnot, hgt, ↓reduceDIte]
        have hanti : frobNorm (coarseCurvMat F V x μ ν) = frobNorm (coarseCurvMat F V x ν μ) := by
          unfold coarseCurvMat coarseCurvVec
          simp only [hnot, hgt, ↓reduceDIte, map_neg]
          change frobNorm (-(chartToLie H hCl _).1) = frobNorm (chartToLie H hCl _).1
          exact frobNorm_neg _
        rw [hanti]; exact hpair_tay hgt
    -- Combine Steps 1–4.
    rw [hact_red]
    let D_pair : Fin 4 → ℝ := fun ν ↦
      if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
      else if hgt : ν < μ then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
      else 0
    have hsplit_all :
        (a / 8 : ℝ) * (∑ η ∈ faceOffsets4D μ,
            ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))) -
          (a / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ, D_pair ν) =
        (a / 8 : ℝ) * (∑ η ∈ faceOffsets4D μ,
            (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
              (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2)) +
        (a / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ,
            ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν)) := by
      have h1 : (∑ η ∈ faceOffsets4D μ,
            (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
              (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2)) =
          (∑ η ∈ faceOffsets4D μ,
            ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))) -
          (1 / 4 : ℝ) * ∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2 := by
        rw [Finset.sum_sub_distrib, hrad_sum]
      have h2 : (∑ ν ∈ Finset.univ.erase μ,
            ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν)) =
          (1 / 2 : ℝ) * (∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2) -
          ∑ ν ∈ Finset.univ.erase μ, D_pair ν := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h1, h2]; ring
    rw [hsplit_all]
    have hpart1 : |(a / 8 : ℝ) * (∑ η ∈ faceOffsets4D μ,
        (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
          (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2))| ≤ a * (400 * (δ_V * Real.sqrt δ_V)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / 8)]
      have h1 : |∑ η ∈ faceOffsets4D μ,
          (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
            (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2)| ≤ 8 * (400 * (δ_V * Real.sqrt δ_V)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ η ∈ faceOffsets4D μ,
                |((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
                  (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2|)
            ≤ ∑ _η ∈ faceOffsets4D μ, (400 * (δ_V * Real.sqrt δ_V)) :=
              Finset.sum_le_sum fun η hη ↦ hη_approx η hη
          _ = 8 * (400 * (δ_V * Real.sqrt δ_V)) := by
              rw [Finset.sum_const, card_faceOffsets4D μ, nsmul_eq_mul]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ a / 8)
      linarith
    have hpart2 : |(a / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ,
        ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν))| ≤
        a * (3 * δ_V ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / 16)]
      have h1 : |∑ ν ∈ Finset.univ.erase μ,
          ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν)| ≤
          3 * (16 * δ_V ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ ν ∈ Finset.univ.erase μ,
                |(1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν|)
            ≤ ∑ _ν ∈ Finset.univ.erase μ, (16 * δ_V ^ 2) :=
              Finset.sum_le_sum fun ν hν ↦ hcurv_to_D ν hν
          _ = 3 * (16 * δ_V ^ 2) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
                Fintype.card_fin]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ a / 16)
      linarith
    have hδ2_le : 3 * δ_V ^ 2 ≤ 100 * (δ_V * Real.sqrt δ_V) := by
      nlinarith [mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
    have haδ2 : a * (3 * δ_V ^ 2) ≤ a * (100 * (δ_V * Real.sqrt δ_V)) :=
      mul_le_mul_of_nonneg_left hδ2_le ha
    exact (abs_add_le _ _).trans (by linarith)
  -- Sum over all `ℓ : Link4D Nc` and match `(a / 16) ∑_x ∑_μ ∑_{ν ≠ μ} D = (a / 8) ∑_{p_c} D`.
  have hsum_id :
      (a / 8 : ℝ) * ∑ p_c : Plaquette4D Nc,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) =
      ∑ ℓ : Link4D Nc, (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase ℓ.2,
        (if hlt : ℓ.2 < ν then
            (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ℓ.2, ν), hlt⟩))
         else if hgt : ν < ℓ.2 then
            (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ν, ℓ.2), hgt⟩))
         else 0) := by
    unfold Plaquette4D Link4D
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
    have hpair : ∀ g : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then g ⟨(μ, ν), hlt⟩
           else if hgt : ν < μ then g ⟨(ν, μ), hgt⟩ else 0)) =
        2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq := fun g ↦ by
      let G : Fin 4 → Fin 4 → ℝ := fun p q ↦ if h : p < q then g ⟨(p, q), h⟩ else 0
      have hsub : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
        rw [← Fintype.sum_prod_type']
        calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq)
            = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, G pq.1.1 pq.1.2 :=
              Finset.sum_congr rfl fun pq _ ↦ by
                dsimp only [G]; rw [dite_eq_left pq.2]
          _ = ∑ x ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2), G x.1 x.2 :=
              (Finset.sum_subtype (p := fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
                (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) (fun p ↦ by simp)
                (fun p ↦ G p.1 p.2)).symm
          _ = ∑ x : Fin 4 × Fin 4, G x.1 x.2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases h : p.1 < p.2
              · rw [ite_eq_left h]
              · rw [ite_eq_right h]; dsimp only [G]; rw [dite_eq_right h]
      have hlt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G μ ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]; simp [G]
      have hgt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
        have h1 : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, G ν μ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]; simp [G]
        rw [h1, Finset.sum_comm]
      have hsplit : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then g ⟨(μ, ν), hlt⟩
           else if hgt : ν < μ then g ⟨(ν, μ), hgt⟩ else 0)) =
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G μ ν) +
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        dsimp only [G]
        by_cases h1 : μ < ν
        · have h2 : ¬ ν < μ := not_lt.mpr h1.le; simp [h1, h2]
        · by_cases h2 : ν < μ
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsplit, hlt_eq, hgt_eq, hsub]; ring
    rw [hpair (fun pq ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)))]; ring
  rw [hsum_id, ← Finset.sum_sub_distrib, hpow32]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ ℓ : Link4D Nc,
          |(a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ)) -
            (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase ℓ.2,
              (if hlt : ℓ.2 < ν then
                  (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ℓ.2, ν), hlt⟩))
               else if hgt : ν < ℓ.2 then
                  (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ν, ℓ.2), hgt⟩))
               else 0)|)
      ≤ ∑ _ℓ : Link4D Nc, (500 * a * (δ_V * Real.sqrt δ_V)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hlink_bd ℓ.1 ℓ.2
    _ = (Fintype.card (Link4D Nc) : ℝ) * (500 * a * (δ_V * Real.sqrt δ_V)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 400 * a * (Fintype.card (Plaquette4D Nc) : ℝ) * (δ_V * Real.sqrt δ_V) := by
        have hcard_l : (Fintype.card (Link4D Nc) : ℝ) = 4 * (Fintype.card (Site4D Nc) : ℝ) := by
          unfold Link4D; rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
        have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) =
            6 * (Fintype.card (Site4D Nc) : ℝ) := by
          have h1 : Fintype.card (Plaquette4D Nc) =
              Fintype.card (Site4D Nc) * Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
            Fintype.card_prod _ _
          have h6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
          rw [h1, h6]; push_cast; ring
        rw [hcard_l, hcard_p]
        have hnn : 0 ≤ (Fintype.card (Site4D Nc) : ℝ) * (a * (δ_V * Real.sqrt δ_V)) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha (mul_nonneg hδ_nn (Real.sqrt_nonneg _)))
        nlinarith

set_option maxHeartbeats 1600000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CQSF3b′` (`covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound`):**
    the stapled-wire deficit of `CQSF3b` with a bound in the place of the constancy of the
    coarse curvature. FROM the hypotheses of `CQSF3b` other than the constancy, and
    `frobNorm (covCurvGrad F V z α a b) ≤ η_g` at every site:
    `|(∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
      (a / 8) * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      400 * a * |Plaquette4D Nc| * δ_V ^ (3 / 2 : ℝ) +
        a * |Link4D Nc| * (64 * η_g * sqrt (2 * δ_V) + 32 * η_g ^ 2)`.
    At `η_g = 0` it is `CQSF3b`. -/
theorem covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a : ℝ} (ha : 0 ≤ a)
    {V : Link4D Nc → G} {δ_V : ℝ} (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    {η_g : ℝ} (hη_nn : 0 ≤ η_g)
    (hgrad : ∀ (z : Site4D Nc) (α a b : Fin 4), frobNorm (covCurvGrad F V z α a b) ≤ η_g) :
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    |(∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
      (a / 8 : ℝ) * ∑ p_c : Plaquette4D Nc,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      400 * a * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
        a * (Fintype.card (Link4D Nc) : ℝ) * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2) := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
  let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
    (faithfulHomeomorph F).symm
      (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
  have hM_10 : M ≤ 1 / 10 := by dsimp only [M]; linarith
  have hpow32 : δ_V ^ (3 / 2 : ℝ) = δ_V * Real.sqrt δ_V := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hδ_nn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hrt2 : Real.sqrt (2 * δ_V) ≤ 2 * Real.sqrt δ_V := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    nlinarith [Real.sqrt_nonneg δ_V]
  have hδ_le_rt : δ_V ≤ (1 / 120 : ℝ) * Real.sqrt δ_V := by
    have h1 : Real.sqrt δ_V ≤ 1 / 120 :=
      (Real.sqrt_le_sqrt (by linarith : δ_V ≤ 2 * δ_V)).trans (by linarith)
    have hsq : Real.sqrt δ_V * Real.sqrt δ_V = δ_V := Real.mul_self_sqrt hδ_nn
    nlinarith [Real.sqrt_nonneg δ_V]
  have hcurv_spec : ∀ (z : Site4D Nc) (α β : Fin 4),
      frobNorm (coarseCurvMat F V z α β) ≤ M ∧
      (∀ (hlt : α < β),
        F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(α, β), hlt⟩)) =
          NormedSpace.exp (coarseCurvMat F V z α β)) := fun z α β ↦ by
    have hfn_sp : ∀ (a b : Fin 4) (h : a < b),
        ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)))‖ ≤ M ∧
        expEucl H hCl (logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)))) =
          faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) := fun a b h ↦ by
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩))
      rw [hs1] at hid
      have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (z, ⟨(a, b), h⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      have hM_def : M = 2 * Real.sqrt (2 * δ_V) := rfl
      have hsp := logVec_spec_of_frobNorm_lt_half_cqsf F
        (g := plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) (by linarith)
      exact ⟨hsp.1.trans (by linarith), hsp.2.2⟩
    refine ⟨?_, fun hlt ↦ ?_⟩
    · unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      by_cases h1 : α < β
      · simp only [h1, ↓reduceDIte]; exact (hfn_sp α β h1).1
      · by_cases h2 : β < α
        · simp only [h1, h2, ↓reduceDIte, norm_neg]; exact (hfn_sp β α h2).1
        · simp only [h1, h2, ↓reduceDIte, norm_zero]; exact hM_nn
    · unfold coarseCurvMat coarseCurvVec; simp only [hlt, ↓reduceDIte]
      exact (congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) (hfn_sp α β hlt).2).symm
  have hqc_le' : ∀ p q : Bool, |quarterCoeff p q| ≤ 1 / 4 := fun p q ↦ by
    cases p <;> cases q <;> simp only [quarterCoeff] <;> norm_num
  have hsh_all : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ α‖ ≤ M := fun z ζ α ↦ by
    rw [← frobNorm_chartToLie H hCl]
    have hA_eq' : (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α)).1 =
        ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V z α ρ := by
      unfold smoothQuarterLinShift coarseCurvMat
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]; rfl
    rw [hA_eq']
    refine (frobNorm_sum_le _ _).trans ?_
    calc (∑ ρ : Fin 4, frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V z α ρ))
        ≤ ∑ _ρ : Fin 4, ((1 / 4 : ℝ) * M) := Finset.sum_le_sum fun ρ _ ↦ by
          have hfn : frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V z α ρ) =
              |quarterCoeff (ζ α) (ζ ρ)| * frobNorm (coarseCurvMat F V z α ρ) := by
            change frobNorm ((quarterCoeff (ζ α) (ζ ρ) : ℝ) • _) = _
            rw [frobNorm_smul]
          rw [hfn]
          exact mul_le_mul (hqc_le' _ _) (hcurv_spec z α ρ).1 (frobNorm_nonneg _) (by norm_num)
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hM_eq : M = 2 * Real.sqrt (2 * δ_V) := rfl
  -- Per-coarse-link bound, with the term of the gradient bound.
  have hlink_bd : ∀ (x : Site4D Nc) (μ : Fin 4),
      |(a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt (x, μ) (V (x, μ))) -
        (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)| ≤
      500 * a * (δ_V * Real.sqrt δ_V) + a * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2) := by
    intro x μ
    have hE_one : ∀ (ζ : Fin 4 → Bool) (α : Fin 4),
        frobNorm (F.rep.ρ (E x ζ α) - 1) ≤ 2 * M := fun ζ α ↦ by
      have hrepE : F.rep.ρ (E x ζ α) = NormedSpace.exp
          (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1 := by
        have happ := (faithfulHomeomorph F).apply_symm_apply
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α))
        exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      rw [hrepE]
      have hA : frobNorm
          (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ α)).1 ≤ M := by
        rw [frobNorm_chartToLie]
        exact hsh_all x ζ α
      exact (frobNorm_exp_sub_one_le (hA.trans (by linarith))).trans (by linarith)
    have hEE_le : ∀ η' : Fin 4 → Bool,
        frobNorm (F.rep.ρ (E x η' μ * E x (Function.update η' μ true) μ) - 1) ≤ 4 * M :=
      fun η' ↦ by
        have h := frobNorm_rep_mul_sub_le_cqsf F (E x η' μ) (E x (Function.update η' μ true) μ)
          1 1
        rw [_root_.mul_one, F.rep.ρ_one] at h
        have h1 := hE_one η' μ
        have h2 := hE_one (Function.update η' μ true) μ
        linarith
    -- Step 1: reduction of `a * d - stapledLinkAct` to the sum over `faceOffsets4D μ`, up to
    -- the term of the gradient bound.
    have hact_approx :
        |(a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt (x, μ) (V (x, μ))) -
          (a / 8 : ℝ) * ∑ η ∈ faceOffsets4D μ,
            ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))| ≤
        a * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2) := by
      rw [stapledLinkAct_def]
      have hconst_d : a * (d : ℝ) =
          (a / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (d : ℝ) := by
        rw [Finset.sum_const, card_faceOffsets4D μ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        norm_num [Nat.factorial]; ring
      rw [hconst_d, ← mul_sub, ← Finset.sum_sub_distrib]
      have hrew : ∀ (S : Finset (Fin 4 → Bool)) (f g : (Fin 4 → Bool) → ℝ),
          (a / 192 : ℝ) * (∑ η ∈ S, f η) - (a / 8 : ℝ) * ∑ η ∈ S, g η =
            (a / 192 : ℝ) * ∑ η ∈ S, (f η - 24 * g η) := fun S f g ↦ by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / 192)]
      have hinner : ∀ η ∈ faceOffsets4D μ,
          |((∑ _σ : Equiv.Perm (Fin 4), (d : ℝ)) -
            (∑ σ : Equiv.Perm (Fin 4),
              F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)))) -
            24 * ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))| ≤
          24 * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2) := fun η hη ↦ by
        have h24 : (∑ _σ : Equiv.Perm (Fin 4),
            ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))) =
            24 * ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num [Nat.factorial]
        rw [← h24, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum
          (g := fun _ ↦ (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2))
          fun σ _ ↦ ?_).trans (le_of_eq ?_)
        · have hred := (covSmoothQuarter_stapledPath_reduction_of_gradBound F hNf V hη_nn
            (by linarith : 4 * M ≤ 1) hsh_all hgrad x μ η hη σ).2
          have hEE := hEE_le η
          have he : ((d : ℝ) -
              F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ))) -
              ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) =
              -(F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)) -
                F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) := by ring
          rw [he, abs_neg]
          refine hred.trans ?_
          have hmul := mul_le_mul_of_nonneg_left hEE (by linarith : (0 : ℝ) ≤ 8 * η_g)
          nlinarith [hM_eq]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num [Nat.factorial]
      have hsum_le : |∑ η ∈ faceOffsets4D μ,
          (((∑ _σ : Equiv.Perm (Fin 4), (d : ℝ)) -
            (∑ σ : Equiv.Perm (Fin 4),
              F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)))) -
            24 * ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)))| ≤
          8 * (24 * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ η ∈ faceOffsets4D μ,
              |((∑ _σ : Equiv.Perm (Fin 4), (d : ℝ)) -
                (∑ σ : Equiv.Perm (Fin 4),
                  F.wilsonPlaq ((stapledPathHolonomy U_nt (x, μ) η σ)⁻¹ * V (x, μ)))) -
                24 * ((d : ℝ) -
                  F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))|)
            ≤ ∑ _η ∈ faceOffsets4D μ, (24 * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2)) :=
              Finset.sum_le_sum fun η hη ↦ hinner η hη
          _ = 8 * (24 * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2)) := by
              rw [Finset.sum_const, card_faceOffsets4D μ, nsmul_eq_mul]; norm_num
      refine (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ a / 192)).trans
        (le_of_eq ?_)
      ring
    -- Step 2: per-`η` quadratic deficit approximation for `E x η μ * E x (upd η μ true) μ`.
    let S_mat : (Fin 4 → Bool) → Matrix (Fin d) (Fin d) ℂ := fun η ↦
      ∑ ν ∈ Finset.univ.erase μ,
        (((if η ν then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) : ℂ)) • coarseCurvMat F V x μ ν
    have hη_approx : ∀ η ∈ faceOffsets4D μ,
        |((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
          (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2| ≤ 400 * (δ_V * Real.sqrt δ_V) := fun η hη ↦ by
      have hημ : η μ = false := (Finset.mem_filter.mp hη).2
      let A₀ := (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x η μ)).1
      let A₁ := (chartToLie H hCl
        (smoothQuarterLinShift (coarseCurvVec F V) x (Function.update η μ true) μ)).1
      have hA_le : ∀ ζ : Fin 4 → Bool,
          frobNorm (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ)).1 ≤
            (3 / 4 : ℝ) * M := fun ζ ↦ by
        rw [frobNorm_chartToLie]
        have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
          cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
        unfold smoothQuarterLinShift
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
        have hdiag0 : coarseCurvVec F V x μ μ = 0 := by unfold coarseCurvVec; simp
        rw [hdiag0, smul_zero, zero_add]
        refine (norm_sum_le _ _).trans ?_
        calc (∑ ν ∈ Finset.univ.erase μ, ‖quarterCoeff (ζ μ) (ζ ν) • coarseCurvVec F V x μ ν‖)
            ≤ ∑ _ν ∈ Finset.univ.erase μ, ((1 / 4 : ℝ) * M) := by
              refine Finset.sum_le_sum fun ν _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, ← frobNorm_chartToLie H hCl]
              exact mul_le_mul (hqc_le _ _) (hcurv_spec x μ ν).1 (frobNorm_nonneg _) (by norm_num)
          _ = (3 / 4 : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ μ),
                Finset.card_univ, Fintype.card_fin]; norm_num; ring
      have hA₀_le : frobNorm A₀ ≤ M := (hA_le η).trans (by linarith)
      have hA₁_le : frobNorm A₁ ≤ M := (hA_le _).trans (by linarith)
      have hsum_eq : A₀ + A₁ = S_mat η := by
        have hA_sum : ∀ ζ : Fin 4 → Bool,
            (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ)).1 =
              ∑ ν ∈ Finset.univ.erase μ,
                ((quarterCoeff (ζ μ) (ζ ν) : ℝ) : ℂ) • coarseCurvMat F V x μ ν := fun ζ ↦ by
          unfold smoothQuarterLinShift coarseCurvMat
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          have hdiag0 : coarseCurvVec F V x μ μ = 0 := by unfold coarseCurvVec; simp
          rw [hdiag0, smul_zero, zero_add, map_sum, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul]; rfl
        dsimp only [A₀, A₁, S_mat]
        rw [hA_sum η, hA_sum (Function.update η μ true), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
        rw [hημ, Function.update_self, Function.update_of_ne hne, ← add_smul]
        congr 1
        cases η ν <;> simp only [quarterCoeff] <;> norm_num
      have hrep_E : ∀ ζ : Fin 4 → Bool,
          F.rep.ρ (E x ζ μ) =
            NormedSpace.exp
              (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ)).1 :=
        fun ζ ↦ by
          have happ := (faithfulHomeomorph F).apply_symm_apply
            (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) x ζ μ))
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
      obtain ⟨hprod_eq, hq_le⟩ := two_exp_mul_quad_cqsf (by linarith : M ≤ 1 / 8) hA₀_le hA₁_le
      have hdiff_le : frobNorm (F.rep.ρ (E x η μ * E x (Function.update η μ true) μ) - 1 -
          S_mat η) ≤ 80 * δ_V := by
        rw [F.rep.ρ_mul, hrep_E η, hrep_E _, hprod_eq, hsum_eq]
        have hsub : 1 + S_mat η +
            ((NormedSpace.exp A₀ - 1 - A₀) + (NormedSpace.exp A₁ - 1 - A₁) +
              (A₀ + (NormedSpace.exp A₀ - 1 - A₀)) * (NormedSpace.exp A₁ - 1)) - 1 - S_mat η =
            (NormedSpace.exp A₀ - 1 - A₀) + (NormedSpace.exp A₁ - 1 - A₁) +
              (A₀ + (NormedSpace.exp A₀ - 1 - A₀)) * (NormedSpace.exp A₁ - 1) := by abel
        rw [hsub]
        have ha02 : frobNorm A₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hA₀_le 2
        have ha12 : frobNorm A₁ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hA₁_le 2
        nlinarith [hq_le, hM_sq]
      have hS_norm : frobNorm (S_mat η) ≤ (3 / 2 : ℝ) * M := by
        rw [← hsum_eq]
        exact (frobNorm_add_le A₀ A₁).trans
          (by linarith [hA_le η, hA_le (Function.update η μ true)])
      set A_u := F.rep.ρ (E x η μ * E x (Function.update η μ true) μ) - 1
      have hsq_d := frobNorm_sq_diff_le_cqsf A_u (S_mat η)
      have hid_u := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (E x η μ * E x (Function.update η μ true) μ)
      rw [hs1] at hid_u
      rw [hid_u]
      have h1 : frobNorm (A_u - S_mat η) * (2 * frobNorm (S_mat η) + frobNorm (A_u - S_mat η)) ≤
          80 * δ_V * (3 * M + 80 * δ_V) :=
        mul_le_mul hdiff_le (by linarith)
          (by linarith [frobNorm_nonneg (S_mat η), frobNorm_nonneg (A_u - S_mat η)])
          (by positivity)
      have hsq_bd : |frobNorm A_u ^ 2 - frobNorm (S_mat η) ^ 2| ≤ 80 * δ_V * (3 * M + 80 * δ_V) :=
        hsq_d.trans h1
      have hcoef : (1 / 2 : ℝ) * (80 * δ_V * (3 * M + 80 * δ_V)) ≤ 400 * (δ_V * Real.sqrt δ_V) := by
        have hrt2' : Real.sqrt (2 * δ_V) ≤ (3 / 2 : ℝ) * Real.sqrt δ_V := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
            have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)
            rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
          exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg δ_V)
        have h3M : 3 * M + 80 * δ_V ≤ 10 * Real.sqrt δ_V := by
          dsimp only [M]; linarith [Real.sqrt_nonneg δ_V]
        have h80 : (0 : ℝ) ≤ 80 * δ_V := mul_nonneg (by norm_num) hδ_nn
        have hmul := mul_le_mul_of_nonneg_left h3M h80
        calc (1 / 2 : ℝ) * (80 * δ_V * (3 * M + 80 * δ_V))
            ≤ (1 / 2 : ℝ) * (80 * δ_V * (10 * Real.sqrt δ_V)) := by linarith
          _ = 400 * (δ_V * Real.sqrt δ_V) := by ring
      have hlr := abs_le.mp hsq_bd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Step 3: exact Rademacher orthogonality over `faceOffsets4D μ`.
    have hrad_sum :
        (∑ η ∈ faceOffsets4D μ, (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2) =
        (1 / 4 : ℝ) * ∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2 := by
      have hexp_sq : ∀ η : Fin 4 → Bool,
          frobNorm (S_mat η) ^ 2 =
          ∑ ν₁ ∈ Finset.univ.erase μ, ∑ ν₂ ∈ Finset.univ.erase μ,
            ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
              (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
              frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂) := fun η ↦ by
        rw [← frobInner_self_eq_frobNorm_sq]
        dsimp only [S_mat]
        have hlin_l : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
            (B : Matrix (Fin d) (Fin d) ℂ),
            frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := fun s f B ↦ by
          refine Finset.induction_on s (by simp [frobInner]) fun a s' ha ih ↦ ?_
          rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]
        have hlin_r : ∀ (s : Finset (Fin 4)) (A : Matrix (Fin d) (Fin d) ℂ)
            (f : Fin 4 → Matrix (Fin d) (Fin d) ℂ),
            frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := fun s A f ↦ by
          refine Finset.induction_on s (by simp [frobInner]) fun a s' ha ih ↦ ?_
          rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right, ih]
        rw [hlin_l]
        refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
        rw [hlin_r]
        refine Finset.sum_congr rfl fun ν₂ _ ↦ ?_
        have hsm1 : ∀ (c : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ),
            frobInner ((c : ℂ) • P) Q = c * frobInner P Q := fun c P Q ↦ by
          change frobInner (c • P) Q = c * frobInner P Q; exact frobInner_smul_left c P Q
        have hsm2 : ∀ (c : ℝ) (P Q : Matrix (Fin d) (Fin d) ℂ),
            frobInner P ((c : ℂ) • Q) = c * frobInner P Q := fun c P Q ↦ by
          change frobInner P (c • Q) = c * frobInner P Q; exact frobInner_smul_right P Q c
        cases η ν₁ <;> cases η ν₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [hsm1, hsm2] <;> ring
      rw [← Finset.mul_sum]
      simp_rw [hexp_sq]
      rw [Finset.sum_comm]
      have hswap :
          (∑ ν₁ ∈ Finset.univ.erase μ,
            ∑ η ∈ faceOffsets4D μ, ∑ ν₂ ∈ Finset.univ.erase μ,
              ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
                frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂)) =
          ∑ ν₁ ∈ Finset.univ.erase μ,
            (1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν₁) ^ 2 := by
        refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_
        rw [Finset.sum_comm]
        have hdiag : ∀ ν₂ ∈ Finset.univ.erase μ,
            (∑ η ∈ faceOffsets4D μ,
              ((if η ν₁ then (-1 / 4 : ℝ) else (1 / 4 : ℝ)) *
                (if η ν₂ then (-1 / 4 : ℝ) else (1 / 4 : ℝ))) *
                frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂)) =
            (if ν₁ = ν₂ then (1 / 2 : ℝ) else 0) *
              frobInner (coarseCurvMat F V x μ ν₁) (coarseCurvMat F V x μ ν₂) := fun ν₂ hν₂ ↦ by
          rw [← Finset.sum_mul, rademacher_faceOffsets_ortho_cqsf μ hν₁ hν₂]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_eq_single ν₁]
        · simp [frobInner_self_eq_frobNorm_sq]
        · intro ν₂ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hν₁ hnot
      rw [hswap, ← Finset.mul_sum]; ring
    -- Step 4: compare `(1 / 2) frobNorm (coarseCurvMat F V x μ ν)^2` with `D(V_{x, {μ, ν}})`.
    have hcurv_to_D : ∀ ν ∈ Finset.univ.erase μ,
        |(1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 -
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)| ≤ 16 * δ_V ^ 2 := fun ν hν ↦ by
      have hpair_tay : ∀ {a b : Fin 4} (hlt : a < b),
          |(1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x a b) ^ 2 -
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(a, b), hlt⟩)))| ≤ 16 * δ_V ^ 2 :=
        fun {a b} hlt ↦ by
          set X_p := coarseCurvMat F V x a b
          have hXp_skew : X_pᴴ = -X_p := (chartToLie H hCl (coarseCurvVec F V x a b)).2.1
          have htay := skew_exp_frobNorm_sq_taylor_cqsf hXp_skew
          rw [← (hcurv_spec x a b).2 hlt] at htay
          have hid_V := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
            (plaquetteHolonomy4D V (x, ⟨(a, b), hlt⟩))
          rw [hs1] at hid_V
          rw [hid_V]
          have hXp_M : frobNorm X_p ≤ M := (hcurv_spec x a b).1
          have hlr := abs_le.mp htay
          have hXp_10 : frobNorm X_p ≤ 1 / 10 := hXp_M.trans hM_10
          have hXp2_100 : frobNorm X_p ^ 2 ≤ 1 / 100 := by
            have h := pow_le_pow_left₀ (frobNorm_nonneg _) hXp_10 2
            norm_num at h; exact h
          have hXp4_le : frobNorm X_p ^ 4 ≤ (1 / 100 : ℝ) * frobNorm X_p ^ 2 := by
            have h := mul_le_mul_of_nonneg_right hXp2_100 (sq_nonneg (frobNorm X_p))
            nlinarith
          have hD := hV (x, ⟨(a, b), hlt⟩)
          have hXp2_bd : (2 / 5 : ℝ) * frobNorm X_p ^ 2 ≤ δ_V := by linarith [hlr.1, hlr.2]
          have hX4 : frobNorm X_p ^ 4 ≤ (25 / 4 : ℝ) * δ_V ^ 2 := by
            have h0 : (0 : ℝ) ≤ (2 / 5) * frobNorm X_p ^ 2 := by positivity
            have h := pow_le_pow_left₀ h0 hXp2_bd 2
            nlinarith
          exact abs_le.mpr ⟨by linarith [hlr.1, hlr.2, sq_nonneg δ_V],
            by linarith [hlr.1, hlr.2, sq_nonneg δ_V]⟩
      have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · simp only [hlt, ↓reduceDIte]; exact hpair_tay hlt
      · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
        simp only [hnot, hgt, ↓reduceDIte]
        have hanti : frobNorm (coarseCurvMat F V x μ ν) = frobNorm (coarseCurvMat F V x ν μ) := by
          unfold coarseCurvMat coarseCurvVec
          simp only [hnot, hgt, ↓reduceDIte, map_neg]
          change frobNorm (-(chartToLie H hCl _).1) = frobNorm (chartToLie H hCl _).1
          exact frobNorm_neg _
        rw [hanti]; exact hpair_tay hgt
    -- Combine Steps 1–4.
    suffices hideal : |(a / 8 : ℝ) * ∑ η ∈ faceOffsets4D μ,
          ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
        (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0)| ≤ 500 * a * (δ_V * Real.sqrt δ_V) by
      have hT := abs_sub_le
        (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt (x, μ) (V (x, μ)))
        ((a / 8 : ℝ) * ∑ η ∈ faceOffsets4D μ,
          ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)))
        ((a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
           else if hgt : ν < μ then
             (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
           else 0))
      linarith
    let D_pair : Fin 4 → ℝ := fun ν ↦
      if hlt : μ < ν then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
      else if hgt : ν < μ then (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
      else 0
    have hsplit_all :
        (a / 8 : ℝ) * (∑ η ∈ faceOffsets4D μ,
            ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))) -
          (a / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ, D_pair ν) =
        (a / 8 : ℝ) * (∑ η ∈ faceOffsets4D μ,
            (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
              (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2)) +
        (a / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ,
            ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν)) := by
      have h1 : (∑ η ∈ faceOffsets4D μ,
            (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
              (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2)) =
          (∑ η ∈ faceOffsets4D μ,
            ((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ))) -
          (1 / 4 : ℝ) * ∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2 := by
        rw [Finset.sum_sub_distrib, hrad_sum]
      have h2 : (∑ ν ∈ Finset.univ.erase μ,
            ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν)) =
          (1 / 2 : ℝ) * (∑ ν ∈ Finset.univ.erase μ, frobNorm (coarseCurvMat F V x μ ν) ^ 2) -
          ∑ ν ∈ Finset.univ.erase μ, D_pair ν := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h1, h2]; ring
    rw [hsplit_all]
    have hpart1 : |(a / 8 : ℝ) * (∑ η ∈ faceOffsets4D μ,
        (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
          (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2))| ≤ a * (400 * (δ_V * Real.sqrt δ_V)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / 8)]
      have h1 : |∑ η ∈ faceOffsets4D μ,
          (((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
            (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2)| ≤ 8 * (400 * (δ_V * Real.sqrt δ_V)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ η ∈ faceOffsets4D μ,
                |((d : ℝ) - F.wilsonPlaq (E x η μ * E x (Function.update η μ true) μ)) -
                  (1 / 2 : ℝ) * frobNorm (S_mat η) ^ 2|)
            ≤ ∑ _η ∈ faceOffsets4D μ, (400 * (δ_V * Real.sqrt δ_V)) :=
              Finset.sum_le_sum fun η hη ↦ hη_approx η hη
          _ = 8 * (400 * (δ_V * Real.sqrt δ_V)) := by
              rw [Finset.sum_const, card_faceOffsets4D μ, nsmul_eq_mul]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ a / 8)
      linarith
    have hpart2 : |(a / 16 : ℝ) * (∑ ν ∈ Finset.univ.erase μ,
        ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν))| ≤
        a * (3 * δ_V ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a / 16)]
      have h1 : |∑ ν ∈ Finset.univ.erase μ,
          ((1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν)| ≤
          3 * (16 * δ_V ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ ν ∈ Finset.univ.erase μ,
                |(1 / 2 : ℝ) * frobNorm (coarseCurvMat F V x μ ν) ^ 2 - D_pair ν|)
            ≤ ∑ _ν ∈ Finset.univ.erase μ, (16 * δ_V ^ 2) :=
              Finset.sum_le_sum fun ν hν ↦ hcurv_to_D ν hν
          _ = 3 * (16 * δ_V ^ 2) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
                Fintype.card_fin]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ a / 16)
      linarith
    have hδ2_le : 3 * δ_V ^ 2 ≤ 100 * (δ_V * Real.sqrt δ_V) := by
      nlinarith [mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
    have haδ2 : a * (3 * δ_V ^ 2) ≤ a * (100 * (δ_V * Real.sqrt δ_V)) :=
      mul_le_mul_of_nonneg_left hδ2_le ha
    exact (abs_add_le _ _).trans (by linarith)
  -- Sum over all `ℓ : Link4D Nc` and match `(a / 16) ∑_x ∑_μ ∑_{ν ≠ μ} D = (a / 8) ∑_{p_c} D`.
  have hsum_id :
      (a / 8 : ℝ) * ∑ p_c : Plaquette4D Nc,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) =
      ∑ ℓ : Link4D Nc, (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase ℓ.2,
        (if hlt : ℓ.2 < ν then
            (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ℓ.2, ν), hlt⟩))
         else if hgt : ν < ℓ.2 then
            (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ν, ℓ.2), hgt⟩))
         else 0) := by
    unfold Plaquette4D Link4D
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
    have hpair : ∀ g : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then g ⟨(μ, ν), hlt⟩
           else if hgt : ν < μ then g ⟨(ν, μ), hgt⟩ else 0)) =
        2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq := fun g ↦ by
      let G : Fin 4 → Fin 4 → ℝ := fun p q ↦ if h : p < q then g ⟨(p, q), h⟩ else 0
      have hsub : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
        rw [← Fintype.sum_prod_type']
        calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq)
            = ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, G pq.1.1 pq.1.2 :=
              Finset.sum_congr rfl fun pq _ ↦ by
                dsimp only [G]; rw [dite_eq_left pq.2]
          _ = ∑ x ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2), G x.1 x.2 :=
              (Finset.sum_subtype (p := fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
                (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) (fun p ↦ by simp)
                (fun p ↦ G p.1 p.2)).symm
          _ = ∑ x : Fin 4 × Fin 4, G x.1 x.2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases h : p.1 < p.2
              · rw [ite_eq_left h]
              · rw [ite_eq_right h]; dsimp only [G]; rw [dite_eq_right h]
      have hlt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G μ ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]; simp [G]
      have hgt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
        have h1 : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, G ν μ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]; simp [G]
        rw [h1, Finset.sum_comm]
      have hsplit : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then g ⟨(μ, ν), hlt⟩
           else if hgt : ν < μ then g ⟨(ν, μ), hgt⟩ else 0)) =
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G μ ν) +
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        dsimp only [G]
        by_cases h1 : μ < ν
        · have h2 : ¬ ν < μ := not_lt.mpr h1.le; simp [h1, h2]
        · by_cases h2 : ν < μ
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsplit, hlt_eq, hgt_eq, hsub]; ring
    rw [hpair (fun pq ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)))]; ring
  rw [hsum_id, ← Finset.sum_sub_distrib, hpow32]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ ℓ : Link4D Nc,
          |(a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ)) -
            (a / 16 : ℝ) * ∑ ν ∈ Finset.univ.erase ℓ.2,
              (if hlt : ℓ.2 < ν then
                  (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ℓ.2, ν), hlt⟩))
               else if hgt : ν < ℓ.2 then
                  (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (ℓ.1, ⟨(ν, ℓ.2), hgt⟩))
               else 0)|)
      ≤ ∑ _ℓ : Link4D Nc, (500 * a * (δ_V * Real.sqrt δ_V) +
          a * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hlink_bd ℓ.1 ℓ.2
    _ = (Fintype.card (Link4D Nc) : ℝ) *
          (500 * a * (δ_V * Real.sqrt δ_V) +
            a * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 400 * a * (Fintype.card (Plaquette4D Nc) : ℝ) * (δ_V * Real.sqrt δ_V) +
          a * (Fintype.card (Link4D Nc) : ℝ) * (64 * η_g * Real.sqrt (2 * δ_V) + 32 * η_g ^ 2) := by
        suffices hold : (Fintype.card (Link4D Nc) : ℝ) * (500 * a * (δ_V * Real.sqrt δ_V)) ≤
            400 * a * (Fintype.card (Plaquette4D Nc) : ℝ) * (δ_V * Real.sqrt δ_V) by
          linarith
        have hcard_l : (Fintype.card (Link4D Nc) : ℝ) = 4 * (Fintype.card (Site4D Nc) : ℝ) := by
          unfold Link4D; rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
        have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) =
            6 * (Fintype.card (Site4D Nc) : ℝ) := by
          have h1 : Fintype.card (Plaquette4D Nc) =
              Fintype.card (Site4D Nc) * Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
            Fintype.card_prod _ _
          have h6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
          rw [h1, h6]; push_cast; ring
        rw [hcard_l, hcard_p]
        have hnn : 0 ≤ (Fintype.card (Site4D Nc) : ℝ) * (a * (δ_V * Real.sqrt δ_V)) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha (mul_nonneg hδ_nn (Real.sqrt_nonneg _)))
        nlinarith

end CQSF3

/-! ## Section 4 (`CQSF4`): Shifted-Ball Pullback & Zero-`A_bg` Curved Action Envelope -/

section CQSF4

/-- **`CQSF4` (`covSmoothQuarter_shiftedBall_pullback_and_action_envelope`):**
    Constructive zero-`A_bg` shifted-ball saddle pullback and two-sided curved action envelope
    around `W_cov = covSmoothQuarterNonTree F hNf V` (zero global gauge fixing, arbitrarily large
    `V(x, μ) ∈ G`!):
    1. Exact `nonTreeHaar4D G Nc Nf` pullback over the shifted saddle ball `S_cov(r_f)` for every
       continuous `Φ` via `faithfulNonTreeSaddlePullback`;
    2. `S_cov(r_f) ⊆ nonTreeChartRegion F hNf r_w V` AND `fineCellSmallCutoff = 1` at every cell
       `x` for every `W ∈ S_cov(r_f)`;
    3. For every `ζ` with `∀ i, ‖ζ i‖ < r_f`, letting `X_ζ` be the tree-zero extension of `ζ` and
       `W_ζ w = W_cov w * expEucl (ζ ((nonTreeCellEquiv hNf).symm w))`, `extendTreeOne W_ζ =
       rightExpPerturb F U_nt X_ζ` and the exact fine Wilson deficit `S_W(extendTreeOne W_ζ)` obeys
       the two-sided zero-`A_bg` envelope around `1 * S_W(V) + (1 / 2) ∑_p ‖covPlaqCurl‖²`;
    4. At `ζ = 0` (`U_nt`), the total bare Wilson + stapled-wire saddle action equals
       `(β + a / 8) * S_W(V)` up to `(192000 * β + 400 * a) * |Plaquette4D Nc| * δ_V ^ (3 / 2)`. -/
theorem covSmoothQuarter_shiftedBall_pullback_and_action_envelope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V δ_f r_w r_f : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hδ_nn : 0 ≤ δ_V) (hδf : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep_sm : 120 * Real.sqrt (2 * δ_V) ≤ r_w)
    (hsat : 2 * δ_V + 64 * r_w ^ 2 ≤ δ_f)
    (hrf_pos : 0 < r_f) (hrf_rw : r_f ≤ r_w / 8)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α a b : Fin 4), covCurvGrad F V z α a b = 0)
    {Φ : (NonTreeLink4D Nc Nf → G) → ℝ} (hΦ : Continuous Φ) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let W_cov := covSmoothQuarterNonTree F hNf V
    let U_nt := extendTreeOne W_cov
    let S_cov : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf, faithfulOnto F ((W_cov w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let F_cov : ℝ := (1 / 2 : ℝ) * Real.sqrt (2 * δ_V) + 400 * δ_V
    ((∫ W in S_cov, Φ W ∂(nonTreeHaar4D G Nc Nf)) =
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        ∫ ζ in { ζ : (Site4D Nc × CellNonTreeIdx) → E |
            ∀ i : Site4D Nc × CellNonTreeIdx, ‖ζ i‖ < r_f },
          Φ (fun w ↦ W_cov w *
            (faithfulHomeomorph F).symm (expEucl H hCl (ζ ((nonTreeCellEquiv hNf).symm w)))) *
            (∏ i : Site4D Nc × CellNonTreeIdx, jacEucl H hCl (ζ i)) ∂volume) ∧
    (S_cov ⊆ nonTreeChartRegion F hNf r_w V ∧
      ∀ W ∈ S_cov, ∀ x : Site4D Nc,
        fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W) x = 1) ∧
    (∀ ζ : (Site4D Nc × CellNonTreeIdx) → E,
      (∀ i : Site4D Nc × CellNonTreeIdx, ‖ζ i‖ < r_f) →
      let W_ζ : NonTreeLink4D Nc Nf → G := fun w ↦
        W_cov w * (faithfulHomeomorph F).symm (expEucl H hCl (ζ ((nonTreeCellEquiv hNf).symm w)))
      let X_ζ : Link4D Nf → E := fun e ↦
        if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
          ζ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)
        else 0
      extendTreeOne W_ζ = rightExpPerturb F U_nt X_ζ ∧
      |(∑ p_f : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W_ζ) p_f))) -
        ((∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))) +
          (1 / 2 : ℝ) * ∑ p_f : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_ζ p_f) ^ 2)| ≤
        192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
          2450 * δ_V * (∑ e : Link4D Nf, ‖X_ζ e‖) +
          240 * (F_cov + r_f) * (∑ e : Link4D Nf, ‖X_ζ e‖ ^ 2)) ∧
    |(β * (∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) +
        ∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
      (β + a / 8 : ℝ) *
        ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      (192000 * β + 400 * a) * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) := by
  intro H hCl E W_cov U_nt S_cov F_cov
  have hspec := faithfulChartExtRadius_spec F
  have hrw_chart : r_w ≤ haarChartRadius H hCl := hrw_le.trans hspec.2.1
  have hrw_10 : r_w ≤ 1 / 10 := hrw_chart.trans (haarChartRadius_le_tenth H hCl)
  have hrf_chart : r_f ≤ haarChartRadius H hCl := hrf_rw.trans (by linarith)
  have hrf_8 : r_f ≤ 1 / 8 := hrf_rw.trans (by linarith)
  have hrt_nn : 0 ≤ Real.sqrt (2 * δ_V) := Real.sqrt_nonneg _
  have hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F := by linarith
  have hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10 := by linarith
  -- Part 1: exact shifted-ball pullback via `FCSI2b` (`faithfulNonTreeSaddlePullback`).
  have hpart1 := faithfulNonTreeSaddlePullback F hNf W_cov hΦ hrf_pos hrf_chart
  -- Part 2: `S_cov ⊆ nonTreeChartRegion` and `fineCellSmallCutoff = 1` via `CQSR4`.
  have hpart2 : S_cov ⊆ nonTreeChartRegion F hNf r_w V ∧
      ∀ W ∈ S_cov, ∀ x : Site4D Nc,
        fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W) x = 1 := by
    have hrep_W : ∀ W ∈ S_cov,
        ∃ ζ : (Site4D Nc × CellNonTreeIdx) → E,
          (∀ i, ‖ζ i‖ < r_f) ∧
          W = fun w ↦ W_cov w *
            (faithfulHomeomorph F).symm (expEucl H hCl (ζ ((nonTreeCellEquiv hNf).symm w))) := by
      intro W hW
      have hex : ∀ i : Site4D Nc × CellNonTreeIdx,
          ∃ v : E, ‖v‖ < r_f ∧
            W (nonTreeCellEquiv hNf i) =
              W_cov (nonTreeCellEquiv hNf i) * (faithfulHomeomorph F).symm (expEucl H hCl v) := by
        intro i
        set w := nonTreeCellEquiv hNf i
        rcases hW w with ⟨X_lie, hX_lt, hX_eq⟩
        let v := (chartToLie H hCl).symm X_lie
        have hv_lt : ‖v‖ < r_f := by
          have h := frobNorm_chartToLie H hCl v
          rw [(chartToLie H hCl).apply_symm_apply] at h; rw [← h]; exact hX_lt
        have hexp : expEucl H hCl v = faithfulOnto F ((W_cov w)⁻¹ * W w) := by
          unfold expEucl; rw [(chartToLie H hCl).apply_symm_apply]; exact hX_eq
        refine ⟨v, hv_lt, ?_⟩
        have hsym : (faithfulHomeomorph F).symm (expEucl H hCl v) = (W_cov w)⁻¹ * W w := by
          rw [hexp]; exact (faithfulHomeomorph F).symm_apply_apply ((W_cov w)⁻¹ * W w)
        rw [hsym]; group
      choose ζ hζ_lt hζ_eq using hex
      refine ⟨ζ, hζ_lt, funext fun w ↦ ?_⟩
      have hw := hζ_eq ((nonTreeCellEquiv hNf).symm w)
      rwa [(nonTreeCellEquiv hNf).apply_symm_apply] at hw
    refine ⟨?_, ?_⟩
    · intro W hW w
      rcases hrep_W W hW with ⟨ζ, hζ_lt, rfl⟩
      set i := (nonTreeCellEquiv hNf).symm w
      have hcq := covSmoothQuarterNonTree_symanzikRect_relaxation_and_chart_nesting F hNf hδ_nn
        hδf hrw_pos hrw_le hsep_sm hsat hV hcov_const i.1 ζ
        (fun z _ j ↦ (hζ_lt (z, j)).trans_le hrf_rw)
      have hcell := hcq.2.1 i.2
      have hwi : nonTreeCellEquiv hNf (i.1, i.2) = w := (nonTreeCellEquiv hNf).apply_symm_apply w
      rwa [hwi] at hcell
    · intro W hW x
      rcases hrep_W W hW with ⟨ζ, hζ_lt, rfl⟩
      exact (covSmoothQuarterNonTree_symanzikRect_relaxation_and_chart_nesting F hNf hδ_nn hδf
        hrw_pos hrw_le hsep_sm hsat hV hcov_const x ζ
        (fun z _ j ↦ (hζ_lt (z, j)).trans_le hrf_rw)).2.2
  -- Part 3: zero-`A_bg` two-sided curved Wilson action envelope on `{ ζ | ∀ i, ‖ζ i‖ < r_f }`.
  have hFcov_nn : 0 ≤ F_cov := by dsimp only [F_cov]; positivity
  have hFcov_le1 : F_cov ≤ 1 := by
    dsimp only [F_cov]
    have hδ_le : δ_V ≤ 1 / 28800 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hrt_nn) hδ_10 2
      have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V)
      nlinarith
    linarith
  have hF_bdd_Unt : ∀ p_f : Plaquette4D Nf,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D U_nt p_f) - 1) ≤ F_cov := by
    intro p_f
    rcases p_f with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    set p := (blockSiteEquiv hNf).symm y
    have hy : y = blockSite4D (Nf := Nf) p.1 p.2 := ((blockSiteEquiv hNf).right_inv y).symm
    have hnt_g := extendTreeOne_covSmoothQuarterNonTree_eq_gauge_cqsf F hNf V
    have hfn_eq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_nt (y, ⟨(μ, ν), hlt⟩)) - 1) =
        frobNorm (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D p.1 p.2, ⟨(μ, ν), hlt⟩)) - 1) := by
      dsimp only [U_nt]; rw [hnt_g, hy, plaquetteHolonomy4D_gaugeTransform]
      have hsub : F.rep.ρ (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
            (blockSite4D p.1 p.2) *
          plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
            (blockSite4D p.1 p.2, ⟨(μ, ν), hlt⟩) *
          (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
            (blockSite4D p.1 p.2))⁻¹) - 1 =
          F.rep.ρ (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
            (blockSite4D p.1 p.2)) *
          (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
            (blockSite4D p.1 p.2, ⟨(μ, ν), hlt⟩)) - 1) *
          F.rep.ρ (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
            (blockSite4D p.1 p.2))⁻¹ := by
        rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          (rep_inv_eq_cqsf F _).1]
      rw [hsub, frobNorm_rep_conj_cqsf F]
    rw [hfn_eq]
    have happ := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10 hV p.1 p.2
      hlt
    simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
      zero_add] at happ
    have hcurv_le : frobNorm (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 μ ν) ≤
        (1 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
      have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 μ ν) =
          (1 / 4 : ℝ) * frobNorm (coarseCurvMat F V p.1 μ ν) := by
        change frobNorm ((1 / 4 : ℝ) • _) = _; rw [frobNorm_smul]; norm_num
      rw [hsm]
      unfold coarseCurvMat; rw [frobNorm_chartToLie]; unfold coarseCurvVec
      simp only [hlt, ↓reduceDIte]
      have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (plaquetteHolonomy4D V (p.1, ⟨(μ, ν), hlt⟩))
      rw [hs1] at hid
      have hfnV : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(μ, ν), hlt⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (p.1, ⟨(μ, ν), hlt⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      have hsp := (logVec_spec_of_frobNorm_lt_half_cqsf F
        (g := plaquetteHolonomy4D V (p.1, ⟨(μ, ν), hlt⟩)) (by linarith)).1
      linarith
    have htri : F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D p.1 p.2, ⟨(μ, ν), hlt⟩)) - 1 =
        (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D p.1 p.2, ⟨(μ, ν), hlt⟩)) - 1 -
          ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 μ ν) +
        ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V p.1 μ ν := by abel
    rw [htri]; dsimp only [F_cov]
    exact (frobNorm_add_le _ _).trans (by linarith)
  have hpart3 :
      ∀ ζ : (Site4D Nc × CellNonTreeIdx) → E,
        (∀ i : Site4D Nc × CellNonTreeIdx, ‖ζ i‖ < r_f) →
        let W_ζ : NonTreeLink4D Nc Nf → G := fun w ↦
          W_cov w * (faithfulHomeomorph F).symm (expEucl H hCl (ζ ((nonTreeCellEquiv hNf).symm w)))
        let X_ζ : Link4D Nf → E := fun e ↦
          if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then
            ζ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)
          else 0
        extendTreeOne W_ζ = rightExpPerturb F U_nt X_ζ ∧
        |(∑ p_f : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W_ζ) p_f))) -
          ((∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))) +
            (1 / 2 : ℝ) * ∑ p_f : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_ζ p_f) ^ 2)| ≤
          192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
            2450 * δ_V * (∑ e : Link4D Nf, ‖X_ζ e‖) +
            240 * (F_cov + r_f) * (∑ e : Link4D Nf, ‖X_ζ e‖ ^ 2) := by
    intro ζ hζ W_ζ X_ζ
    have hpert_eq : extendTreeOne W_ζ = rightExpPerturb F U_nt X_ζ := by
      funext e
      unfold extendTreeOne rightExpPerturb
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have hU : U_nt e = W_cov ⟨e, he⟩ := by
          dsimp only [U_nt]; unfold extendTreeOne; rw [dite_eq_left he]
        have hX : X_ζ e = ζ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩) := by
          dsimp only [X_ζ]; rw [dite_eq_left he]
        rw [dite_eq_left he, hU, hX]
      · simp only [he, ↓reduceDIte, U_nt, X_ζ, extendTreeOne]
        have hexp0 : (faithfulHomeomorph F).symm (expEucl H hCl (0 : E)) = 1 := by
          apply F.faithful
          have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl (0 : E))
          have hmat : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl (0 : E))) =
              ((expEucl H hCl (0 : E)).1 : Matrix (Fin d) (Fin d) ℂ) :=
            congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
          rw [hmat, expEucl_zero_mat H hCl, F.rep.ρ_one]
        rw [hexp0, mul_one]
    refine ⟨hpert_eq, ?_⟩
    rw [hpert_eq]
    have hX_bdd : ∀ e : Link4D Nf, ‖X_ζ e‖ ≤ r_f := fun e ↦ by
      dsimp only [X_ζ]
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he]; exact (hζ _).le
      · simp only [he, ↓reduceDIte, norm_zero]; exact hrf_pos.le
    have hexp := wilsonDeficit_fluctuation_twoSided_expansion_noAbg F U_nt X_ζ hFcov_nn hFcov_le1
      hrf_pos.le hrf_8 hF_bdd_Unt hX_bdd
    have htad := (covSmoothQuarter_wilsonCovTadpole_cancel_le F hNf hδ_nn le_rfl hrad hδ_10 hV
      (fun x α a b ↦ by rw [hcov_const x α a b, frobNorm_zero]) X_ζ).2
    simp only [mul_zero, zero_add] at htad
    have hrel := (covSmoothQuarterNonTree_wilsonDeficit_relaxation_le F hNf hδ_nn le_rfl hrad hδ_10
      hV (fun x α a b ↦ by rw [hcov_const x α a b, frobNorm_zero])).2 rfl
    have hsplit :
        (∑ p_f : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_ζ) p_f))) -
          ((∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))) +
            (1 / 2 : ℝ) * ∑ p_f : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_ζ p_f) ^ 2) =
        (((∑ p_f : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (rightExpPerturb F U_nt X_ζ) p_f))) -
          (∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f)))) -
          (wilsonCovTadpole F U_nt X_ζ +
            (1 / 2 : ℝ) * ∑ p_f : Plaquette4D Nf, frobNorm (covPlaqCurl F U_nt X_ζ p_f) ^ 2)) +
        wilsonCovTadpole F U_nt X_ζ +
        ((∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
          (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))) := by
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    linarith
  -- Part 4: total bare Wilson + stapled-wire saddle action at `ζ = 0` (`U_nt`).
  have hpart4 :
      |(β * (∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) +
          ∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
        (β + a / 8 : ℝ) *
          ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      (192000 * β + 400 * a) * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) := by
    have hrel := (covSmoothQuarterNonTree_wilsonDeficit_relaxation_le F hNf hδ_nn le_rfl hrad hδ_10
      hV (fun x α a b ↦ by rw [hcov_const x α a b, frobNorm_zero])).2 rfl
    have hwire := covSmoothQuarter_stapledWireDeficit_eighth_le F hNf ha hδ_nn hrad hδ_10 hV
      hcov_const
    have hsplit :
        (β * (∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) +
          ∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
        (β + a / 8 : ℝ) *
          ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) =
        β * ((∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
          (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))) +
        ((∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
          (a / 8 : ℝ) *
            ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))) := by
      ring
    rw [hsplit]
    have h1 := abs_add_le
      (β * ((∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
        (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))))
      ((∑ ℓ : Link4D Nc, (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U_nt ℓ (V ℓ))) -
        (a / 8 : ℝ) *
          ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))
    rw [abs_mul, abs_of_nonneg hβ] at h1
    have h2 := mul_le_mul_of_nonneg_left hrel hβ
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end CQSF4

end
end Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
