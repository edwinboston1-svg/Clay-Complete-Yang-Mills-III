import Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D

set_option linter.style.header false

/-!
# Coarse-Gauge-Covariant Quarter-Angle Background, Nonlinear Group `4 * S_W → 1 * S_W`
# & `16 * S_W → 8 * S_W` Relaxation, and Covariant Gradient Bounds (`CQSR1`–`CQSR4`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 65 (`3156030cb6`), strictly before creating any file in `LEAN/`.
`W = 0` on classical unitary conjugation covariance of the matrix logarithm, gauge-covariant
parallel transport of curvature, and elementary finite-product unitary perturbation bounds.

Completes the full nonlinear non-Abelian group lift of `SQBS` (`UNB §63`, addressing
`Reading Log §62.8`) with zero global gauge fixing.

## Contents

1. **`CQSR1`:** Left-multiplied smooth quarter-angle background `covSmoothQuarterConfig` and its
   tree-gauge-fixed non-tree image `covSmoothQuarterNonTree`, exact `Ad_{g x}` covariance of
   `coarseCurvVec` and exact coarse-gauge covariance
   `covSmoothQuarterConfig F hNf (gaugeTransform4D g V) = gaugeTransform4D (blockConstGauge g)
   (covSmoothQuarterConfig F hNf V)`, plus the exact 4-case non-Abelian plaquette
   parallel-transport identity in the local coarse site-`x` frame.
2. **`CQSR2`:** Gauge-covariant curvature matrix `coarseCurvMat`, discrete covariant derivative
   `covCurvGrad F V x α μ ν := ρ(V(x, α)) * F(x + α) * ρ(V(x, α))⁻¹ - F(x)`, and unconditional
   nonlinear unitary-product plaquette approximation
   `frobNorm (ρ(U_cov_{p_f}) - 1 - (1 / 4) • F(x)) ≤ (1 / 4) ∑ ‖D F‖ + 400 * δ_V`.
3. **`CQSR3`:** Full nonlinear non-Abelian group `4 * S_W → 1 * S_W + O(δ_V^{3/2})` Wilson
   deficit relaxation on the tree-fixed non-tree manifold `extendTreeOne (covSmoothQuarterNonTree)`
   for EVERY compact Lie group `G` and EVERY faithful carrier `F` (zero global gauge fixing!).
4. **`CQSR4`:** Full nonlinear non-Abelian group `16 * S_W → 8 * S_W + O(δ_V^{3/2})` Symanzik
   `1 × 2` rectangle relaxation via `SRDC1`'s `rect1x2Holonomy4D_eq_conj_plaq_mul_plaq` and
   covariant shifted-chart nesting + local `Λᶜ` `fineCellSmallCutoff = 1` saturation.

## From which hypotheses

Each statement takes the hypotheses it names.  `CQSR3` bounds the Wilson deficit of the
tree-fixed field against the coarse deficit under a bound `η_g` of the covariant differences
`covCurvGrad` of the coarse curvature, a hypothesis; its second part is the case `η_g = 0`.
`CQSR4` takes `covCurvGrad F V x α μ ν = 0` at every site as a hypothesis.  The relaxation of a
coarse curvature whose covariant differences are not zero, and the Gaussian integral around
`covSmoothQuarterNonTree`, are not among the statements of this file.

## Origin

A text of the working directory of 2026-11-26, the fourteenth of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`CovariantQuarterSaddleActionAndNonlinearRelaxation4D.lean`.  As found it did not compile (75
errors on the repaired texts below it).  The repairs of 2026-12-14 (the scripts
`chain_generic.cjs` to `chain_generic6.cjs`, `chain_frob.cjs`, `chain_warnfix.cjs`,
`chain14_fix1.cjs` to `chain14_fix4.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the Frobenius norm instances of
the library opened (`open scoped Matrix.Norms.Frobenius`); in proof bodies: the membership of
the conjugated one-parameter group through `skew_real_smul` of the library, the end of the
gauge covariance by stated equations of the two sides, the Taylor bound of the skew exponential
by the repaired proof of the thirteenth text, the group element named where a call left it
undetermined, the inverse of the block bijection as a stated equation, conditionals reduced
after a case split, the sum over the ordered pairs through the filter, the count of the
plaquettes by `Fintype.card_prod`, and the repairs that recur.  Statements: the private
`repUnitary_cqsr` and `repUnits_cqsr` are definitions (as found lemmas whose types are not
propositions); every other statement is as found.  `CQSR4` is compiled with a budget of
1600000 heartbeats.
-/

set_option autoImplicit false

namespace Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D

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

open scoped Matrix.Norms.Frobenius

noncomputable section

/-! ## Section 1 (`CQSR1`): Left-Multiplied Covariant Background & Plaquette Parallel Transport -/

section CQSR1

/-- Block-constant lift of a coarse gauge transformation `g : Site4D Nc → G` to `Site4D Nf → G`. -/
def blockConstGauge {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Site4D Nc → G) : Site4D Nf → G := fun y ↦
  g ((blockSiteEquiv hNf).symm y).1

/-- Left-multiplied coarse-gauge-covariant smooth quarter-angle fine configuration:
    `expEucl (smoothQuarterLinShift (coarseCurvVec F V) x η μ) *
     extendTreeOne (coarseBlockBg V) e`. -/
def covSmoothQuarterConfig
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) : Link4D Nf → G := fun e ↦
  let p := (blockSiteEquiv hNf).symm e.1
  (faithfulHomeomorph F).symm
    (expEucl (faithfulRange F) (isClosed_faithfulRange F)
      (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 e.2)) *
    extendTreeOne (coarseBlockBg hNf V) e

/-- Intra-block tree-gauge-fixed non-tree image `covSmoothQuarterNonTree F hNf V` of
    `covSmoothQuarterConfig F hNf V`. -/
def covSmoothQuarterNonTree
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) : NonTreeLink4D Nc Nf → G := fun w ↦
  let U := covSmoothQuarterConfig F hNf V
  gaugeTransform4D (intraBlockTreeGauge hNf U) U w.1

private def repUnitary_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private def repUnits_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
  ⟨F.rep.ρ g, F.rep.ρ g⁻¹,
    by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
    by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma rep_inv_eq_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma rep_conjTranspose_eq_inv_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    (F.rep.ρ g)ᴴ = F.rep.ρ g⁻¹ := by
  calc (F.rep.ρ g)ᴴ = (F.rep.ρ g)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (F.rep.ρ g)ᴴ * (F.rep.ρ g * F.rep.ρ g⁻¹) := by rw [(rep_inv_eq_cqsr F g).1]
    _ = ((F.rep.ρ g)ᴴ * F.rep.ρ g) * F.rep.ρ g⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * F.rep.ρ g⁻¹ := by rw [F.rep.ρ_conjTranspose_mul g]
    _ = F.rep.ρ g⁻¹ := Matrix.one_mul _

private lemma exp_conj_rep_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (F.rep.ρ h * M * F.rep.ρ h⁻¹) =
      F.rep.ρ h * NormedSpace.exp M * F.rep.ρ h⁻¹ := by
  exact Matrix.exp_units_conj (repUnits_cqsr F h) M

private lemma frobNorm_rep_mul_left_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_cqsr F g) A

private lemma frobNorm_rep_mul_right_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_cqsr F g)

private lemma frobNorm_rep_conj_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ h * A * F.rep.ρ h⁻¹) = frobNorm A := by
  rw [frobNorm_rep_mul_right_cqsr F _ h⁻¹, frobNorm_rep_mul_left_cqsr F h _]

private lemma frobNorm_rep_sub_one_inv_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_cqsr F g).1]
  rw [← frobNorm_rep_mul_left_cqsr F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_cqsr F h).1]
  rw [heq, frobNorm_rep_conj_cqsr F h]

private lemma frobNorm_rep_sub_one_mul_le_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (a b : G) :
    frobNorm (F.rep.ρ (a * b) - 1) ≤
      frobNorm (F.rep.ρ a - 1) + frobNorm (F.rep.ρ b - 1) := by
  have heq : F.rep.ρ (a * b) - 1 = (F.rep.ρ a - 1) * F.rep.ρ b + (F.rep.ρ b - 1) := by
    rw [F.rep.ρ_mul, sub_mul, one_mul]; abel
  rw [heq]
  have h1 := frobNorm_add_le ((F.rep.ρ a - 1) * F.rep.ρ b) (F.rep.ρ b - 1)
  rwa [frobNorm_rep_mul_right_cqsr F _ b] at h1

private lemma wilsonPlaq_conj_cqsr {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

private lemma mem_expBall_of_frobNorm_lt_half_cqsr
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

private lemma logVec_spec_of_frobNorm_lt_half_cqsr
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
  have hmem := mem_expBall_of_frobNorm_lt_half_cqsr F hspec.1 le_rfl hfn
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

private lemma logVec_conj_mat_eq_cqsr
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (h u : G)
    (hfn : frobNorm (F.rep.ρ u - 1) < (1 / 2 : ℝ) * faithfulChartExtRadius F) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    (chartToLie H hCl (logVec H hCl (faithfulOnto F (h * u * h⁻¹)))).1 =
      F.rep.ρ h * (chartToLie H hCl (logVec H hCl (faithfulOnto F u))).1 * F.rep.ρ h⁻¹ := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  obtain ⟨_, hx_10, hexp_x⟩ := logVec_spec_of_frobNorm_lt_half_cqsr F hfn
  set x := logVec H hCl (faithfulOnto F u)
  set X_lie := chartToLie H hCl x
  have hY_skew : (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹)ᴴ = -(F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rep_conjTranspose_eq_inv_cqsr F h⁻¹,
      inv_inv, rep_conjTranspose_eq_inv_cqsr F h, X_lie.2.1]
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
      rw [hsmul, exp_conj_rep_cqsr F h (t • X_lie.1), rep_conjTranspose_eq_inv_cqsr F h]
    have hval_eq : expUnitary (t • (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹))
        (skew_real_smul t hY_skew) = (c : Matrix.unitaryGroup (Fin d) ℂ) := Subtype.ext hmat
    rw [hval_eq]
    exact c.2
  let Y_lie : lieTangent H hCl := ⟨F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹, hY_skew, hY_mem⟩
  let y := (chartToLie H hCl).symm Y_lie
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hy1 := frobNorm_chartToLie H hCl y
    rw [(chartToLie H hCl).apply_symm_apply] at hy1
    have hx1 := frobNorm_chartToLie H hCl x
    have hfn_eq : frobNorm Y_lie.1 = frobNorm X_lie.1 := frobNorm_rep_conj_cqsr F h X_lie.1
    linarith
  have hy_10 : ‖y‖ ≤ 1 / 10 := by rw [hy_norm]; exact hx_10
  have hexp_y : expEucl H hCl y = faithfulOnto F (h * u * h⁻¹) := by
    apply Subtype.ext; apply Subtype.ext
    change NormedSpace.exp (chartToLie H hCl y).1 = F.rep.ρ (h * u * h⁻¹)
    rw [(chartToLie H hCl).apply_symm_apply]
    change NormedSpace.exp (F.rep.ρ h * X_lie.1 * F.rep.ρ h⁻¹) = F.rep.ρ (h * u * h⁻¹)
    rw [exp_conj_rep_cqsr F h X_lie.1, F.rep.ρ_mul, F.rep.ρ_mul]
    have hmat_u : NormedSpace.exp X_lie.1 = F.rep.ρ u :=
      congrArg (fun z : H ↦ (z.1 : Matrix (Fin d) (Fin d) ℂ)) hexp_x
    rw [hmat_u]
  have hlog_y : logVec H hCl (faithfulOnto F (h * u * h⁻¹)) = y := by
    rw [← hexp_y, logVec_expEucl H hCl hy_10]
  rw [hlog_y, (chartToLie H hCl).apply_symm_apply]

private lemma shiftSite4D_blockSite4D_false_cqsr {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) x (Function.update η μ true) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, hη, boolStep]
  · simp [shiftSite4D, h, blockSite4D, fineOffset]

private lemma shiftSite4D_blockSite4D_true_cqsr {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) (Function.update η μ false) := by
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

private lemma extendTreeOne_coarseBlockBg_apply_cqsr {G : Type*} [One G]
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

/-- **`CQSR1a` (`covSmoothQuarterConfig_coarse_gauge_covariant`):**
    Exact coarse-gauge covariance of `covSmoothQuarterConfig` (zero global gauge fixing!):
    for every coarse gauge transformation `g : Site4D Nc → G` and every small-field `V`
    (`∀ p_c, D(V_{p_c}) ≤ δ_V`, `0 ≤ δ_V`, `2 * √(2 * δ_V) < faithfulChartExtRadius F`):
    1. Exact `Ad_{g x}` covariance of `coarseCurvVec` at the Lie-algebra matrix level;
    2. `covSmoothQuarterConfig F hNf (gaugeTransform4D g V) =
       gaugeTransform4D (blockConstGauge hNf g) (covSmoothQuarterConfig F hNf V)` identically! -/
theorem covSmoothQuarterConfig_coarse_gauge_covariant
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nc → G) {V : Link4D Nc → G} {δ_V : ℝ}
    (_hδ_nn : 0 ≤ δ_V) (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) :
    (∀ (x : Site4D Nc) (μ ν : Fin 4),
      (chartToLie (faithfulRange F) (isClosed_faithfulRange F)
        (coarseCurvVec F (gaugeTransform4D g V) x μ ν)).1 =
      F.rep.ρ (g x) *
        (chartToLie (faithfulRange F) (isClosed_faithfulRange F)
          (coarseCurvVec F V x μ ν)).1 * F.rep.ρ (g x)⁻¹) ∧
    covSmoothQuarterConfig F hNf (gaugeTransform4D g V) =
      gaugeTransform4D (blockConstGauge hNf g) (covSmoothQuarterConfig F hNf V) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hplaq_fn : ∀ p_c : Plaquette4D Nc,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D V p_c) - 1) <
        (1 / 2 : ℝ) * faithfulChartExtRadius F := fun p_c ↦ by
    have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (plaquetteHolonomy4D V p_c)
    rw [hs1] at hid
    have hD := hV p_c
    have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V p_c) - 1) ^ 2 ≤ 2 * δ_V := by linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
    linarith
  have hcurv_cov : ∀ (x : Site4D Nc) (μ ν : Fin 4),
      (chartToLie H hCl (coarseCurvVec F (gaugeTransform4D g V) x μ ν)).1 =
        F.rep.ρ (g x) * (chartToLie H hCl (coarseCurvVec F V x μ ν)).1 * F.rep.ρ (g x)⁻¹ := by
    intro x μ ν
    unfold coarseCurvVec
    by_cases hlt : μ < ν
    · simp only [hlt, ↓reduceDIte]
      rw [plaquetteHolonomy4D_gaugeTransform]
      exact logVec_conj_mat_eq_cqsr F (g x) (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
        (hplaq_fn (x, ⟨(μ, ν), hlt⟩))
    · by_cases hgt : ν < μ
      · simp only [hlt, hgt, ↓reduceDIte, map_neg]
        change -(chartToLie H hCl (logVec H hCl (faithfulOnto F
          (plaquetteHolonomy4D (gaugeTransform4D g V) (x, ⟨(ν, μ), hgt⟩))))).1 =
          F.rep.ρ (g x) * (-(chartToLie H hCl (logVec H hCl (faithfulOnto F
            (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))))).1) * F.rep.ρ (g x)⁻¹
        rw [plaquetteHolonomy4D_gaugeTransform,
          logVec_conj_mat_eq_cqsr F (g x) (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))
            (hplaq_fn (x, ⟨(ν, μ), hgt⟩))]
        simp
        rfl
      · simp only [hlt, hgt, ↓reduceDIte, map_zero]
        change (0 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ (g x) * 0 * F.rep.ρ (g x)⁻¹
        simp
  refine ⟨hcurv_cov, ?_⟩
  funext e
  rcases e with ⟨y, μ⟩
  set p := (blockSiteEquiv hNf).symm y
  have hy : y = blockSite4D (Nf := Nf) p.1 p.2 := ((blockSiteEquiv hNf).right_inv y).symm
  have hshift_cov :
      (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F (gaugeTransform4D g V))
        p.1 p.2 μ)).1 =
      F.rep.ρ (g p.1) *
        (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 μ)).1 *
        F.rep.ρ (g p.1)⁻¹ := by
    unfold smoothQuarterLinShift
    rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, map_smul]
    change (quarterCoeff (p.2 μ) (p.2 ν) : ℂ) •
        (chartToLie H hCl (coarseCurvVec F (gaugeTransform4D g V) p.1 μ ν)).1 =
      F.rep.ρ (g p.1) * ((quarterCoeff (p.2 μ) (p.2 ν) : ℂ) •
        (chartToLie H hCl (coarseCurvVec F V p.1 μ ν)).1) * F.rep.ρ (g p.1)⁻¹
    rw [hcurv_cov p.1 μ ν, Matrix.mul_smul, Matrix.smul_mul]
  have hexp_cov :
      (faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F (gaugeTransform4D g V))
            p.1 p.2 μ)) =
        g p.1 *
          (faithfulHomeomorph F).symm
            (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 μ)) *
          (g p.1)⁻¹ := by
    apply F.faithful
    rw [F.rep.ρ_mul, F.rep.ρ_mul]
    have hrep : ∀ v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
        F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
          NormedSpace.exp (chartToLie H hCl v).1 := fun v ↦ by
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [hrep, hrep, hshift_cov, exp_conj_rep_cqsr F (g p.1)]
  have hgx : blockConstGauge hNf g y = g p.1 := rfl
  have hL : covSmoothQuarterConfig F hNf (gaugeTransform4D g V) (y, μ) =
      (faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F (gaugeTransform4D g V))
            p.1 p.2 μ)) *
        extendTreeOne (coarseBlockBg hNf (gaugeTransform4D g V)) (y, μ) := rfl
  have hR : gaugeTransform4D (blockConstGauge hNf g) (covSmoothQuarterConfig F hNf V) (y, μ) =
      blockConstGauge hNf g y *
        ((faithfulHomeomorph F).symm
            (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 μ)) *
          extendTreeOne (coarseBlockBg hNf V) (y, μ)) *
        (blockConstGauge hNf g (shiftSite4D y μ))⁻¹ := rfl
  have hbgL : extendTreeOne (coarseBlockBg hNf (gaugeTransform4D g V)) (y, μ) =
      if p.2 μ then gaugeTransform4D g V (p.1, μ) else 1 := by
    have h := extendTreeOne_coarseBlockBg_apply_cqsr hNf (gaugeTransform4D g V) p.1 p.2 μ
    rw [← hy] at h
    exact h
  have hbgR : extendTreeOne (coarseBlockBg hNf V) (y, μ) =
      if p.2 μ then V (p.1, μ) else 1 := by
    have h := extendTreeOne_coarseBlockBg_apply_cqsr hNf V p.1 p.2 μ
    rw [← hy] at h
    exact h
  rw [hL, hR, hexp_cov, hgx, hbgL, hbgR]
  cases hη : p.2 μ
  · have hsh : blockConstGauge hNf g (shiftSite4D y μ) = g p.1 := by
      rw [hy, shiftSite4D_blockSite4D_false_cqsr p.1 p.2 hη]
      have hinv : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) p.1 (Function.update p.2 μ true)) =
          (p.1, Function.update p.2 μ true) :=
        (blockSiteEquiv hNf).symm_apply_apply (p.1, Function.update p.2 μ true)
      unfold blockConstGauge
      rw [hinv]
    rw [hsh]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  · have hsh : blockConstGauge hNf g (shiftSite4D y μ) = g (shiftSite4D p.1 μ) := by
      rw [hy, shiftSite4D_blockSite4D_true_cqsr hNf p.1 p.2 hη]
      have hinv : (blockSiteEquiv hNf).symm
          (blockSite4D (Nf := Nf) (shiftSite4D p.1 μ) (Function.update p.2 μ false)) =
          (shiftSite4D p.1 μ, Function.update p.2 μ false) :=
        (blockSiteEquiv hNf).symm_apply_apply (shiftSite4D p.1 μ, Function.update p.2 μ false)
      unfold blockConstGauge
      rw [hinv]
    have hgt : gaugeTransform4D g V (p.1, μ) =
        g p.1 * V (p.1, μ) * (g (shiftSite4D p.1 μ))⁻¹ := rfl
    rw [hsh, hgt]
    simp only [↓reduceIte]
    group

/-- **`CQSR1b` (`covSmoothQuarterConfig_plaq_transport_exact`):**
    Exact 4-case non-Abelian plaquette parallel-transport identity for
    `covSmoothQuarterConfig F hNf V` at `(blockSite4D x η, ⟨(μ, ν), hlt⟩)`, expressing ALL four
    cases `(η μ, η ν)` purely in the local coarse site-`x` frame via covariant parallel transport
    `V(x, μ) * E₁ * V(x, μ)⁻¹` and `V(x, ν) * E₂⁻¹ * V(x, ν)⁻¹`. -/
theorem covSmoothQuarterConfig_plaq_transport_exact
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hlt : μ < ν) :
    let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
      (faithfulHomeomorph F).symm
        (expEucl (faithfulRange F) (isClosed_faithfulRange F)
          (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
    let E0 := E x η μ
    let E1 := if η μ then V (x, μ) * E (shiftSite4D x μ) (Function.update η μ false) ν *
        (V (x, μ))⁻¹
      else E x (Function.update η μ true) ν
    let E2i := if η ν then V (x, ν) * (E (shiftSite4D x ν) (Function.update η ν false) μ)⁻¹ *
        (V (x, ν))⁻¹
      else (E x (Function.update η ν true) μ)⁻¹
    let E3i := (E x η ν)⁻¹
    plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V) (blockSite4D x η, ⟨(μ, ν), hlt⟩) =
      if η μ && η ν then
        E0 * E1 * plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩) * E2i * E3i
      else E0 * E1 * E2i * E3i := by
  dsimp only
  have hne : μ ≠ ν := ne_of_lt hlt
  have heval : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) z ζ, α) =
        (faithfulHomeomorph F).symm
          (expEucl (faithfulRange F) (isClosed_faithfulRange F)
            (smoothQuarterLinShift (coarseCurvVec F V) z ζ α)) *
          (if ζ α then V (z, α) else 1) := fun z ζ α ↦ by
    unfold covSmoothQuarterConfig
    have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) :=
      (blockSiteEquiv hNf).left_inv (z, ζ)
    rw [hinv, extendTreeOne_coarseBlockBg_apply_cqsr hNf V z ζ α]
  unfold plaquetteHolonomy4D
  dsimp only
  cases hημ : η μ <;> cases hην : η ν
  · rw [shiftSite4D_blockSite4D_false_cqsr x η hημ, shiftSite4D_blockSite4D_false_cqsr x η hην,
      heval, heval, heval, heval, hημ, hην, Function.update_of_ne hne.symm,
      Function.update_of_ne hne, hημ, hην]
    simp
  · rw [shiftSite4D_blockSite4D_false_cqsr x η hημ, shiftSite4D_blockSite4D_true_cqsr hNf x η hην,
      heval, heval, heval, heval, hημ, hην, Function.update_of_ne hne.symm,
      Function.update_of_ne hne, hημ, hην]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, mul_one]
    group
  · rw [shiftSite4D_blockSite4D_true_cqsr hNf x η hημ, shiftSite4D_blockSite4D_false_cqsr x η hην,
      heval, heval, heval, heval, hημ, hην, Function.update_of_ne hne.symm,
      Function.update_of_ne hne, hημ, hην]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, mul_one]
    group
  · rw [shiftSite4D_blockSite4D_true_cqsr hNf x η hημ,
      shiftSite4D_blockSite4D_true_cqsr hNf x η hην,
      heval, heval, heval, heval, hημ, hην, Function.update_of_ne hne.symm,
      Function.update_of_ne hne, hημ, hην]
    simp only [↓reduceIte, Bool.true_and]
    group

end CQSR1

/-! ## Section 2 (`CQSR2`): Nonlinear Plaquette Approximation with Covariant Derivative `D_μ F` -/

section CQSR2

/-- Gauge-covariant Lie-algebra curvature matrix `coarseCurvMat F V x μ ν ∈ M_d(ℂ)`. -/
def coarseCurvMat
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (V : Link4D Nc → G) (x : Site4D Nc) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (coarseCurvVec F V x μ ν)).1

/-- Exact gauge-covariant discrete derivative of coarse curvature along coarse link `(x, α)`:
    `covCurvGrad F V x α μ ν := ρ(V(x, α)) * F_{μν}(x + α) * ρ(V(x, α))⁻¹ - F_{μν}(x)`. -/
def covCurvGrad
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (V : Link4D Nc → G) (x : Site4D Nc) (α μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  F.rep.ρ (V (x, α)) * coarseCurvMat F V (shiftSite4D x α) μ ν * F.rep.ρ (V (x, α))⁻¹ -
    coarseCurvMat F V x μ ν

private lemma frobNorm_exp_sub_one_sub_linear_cqsr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1 / 2) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ 2 * frobNorm A ^ 2 := by
  have h := exp_sub_exp_sub_linear_bound A 0
  simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at h
  have hexp : Real.exp (frobNorm A) ≤ 2 := exp_le_two_of_le_half hA
  have hA0 := frobNorm_nonneg A
  have hmul : frobNorm A * Real.exp (frobNorm A) * frobNorm A ≤ 2 * frobNorm A ^ 2 := by
    have h1 : frobNorm A * Real.exp (frobNorm A) ≤ 2 * frobNorm A := by nlinarith
    nlinarith
  exact h.trans hmul

private lemma frobNorm_mul_linear_approx_cqsr {d : ℕ}
    {U₁ U₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ} {M₁ M₂ R₁ R₂ : ℝ}
    (hU₁ : frobNorm (U₁ - 1) ≤ M₁) (hU₂ : frobNorm (U₂ - 1) ≤ M₂)
    (hR₁ : frobNorm (U₁ - 1 - Y₁) ≤ R₁) (hR₂ : frobNorm (U₂ - 1 - Y₂) ≤ R₂) :
    frobNorm (U₁ * U₂ - 1 - (Y₁ + Y₂)) ≤ R₁ + R₂ + M₁ * M₂ := by
  have hid : U₁ * U₂ - 1 - (Y₁ + Y₂) =
      (U₁ - 1 - Y₁) + (U₂ - 1 - Y₂) + (U₁ - 1) * (U₂ - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hid]
  have h1 := frobNorm_add_le ((U₁ - 1 - Y₁) + (U₂ - 1 - Y₂)) ((U₁ - 1) * (U₂ - 1))
  have h2 := frobNorm_add_le (U₁ - 1 - Y₁) (U₂ - 1 - Y₂)
  have h3 := (frobNorm_mul_le (U₁ - 1) (U₂ - 1)).trans
    (mul_le_mul hU₁ hU₂ (frobNorm_nonneg _) (frobNorm_nonneg (U₁ - 1) |>.trans hU₁))
  linarith

private lemma frobNorm_mul_sub_one_le_unitary_cqsr {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (a b : G) :
    frobNorm (F.rep.ρ a * F.rep.ρ b - 1) ≤
      frobNorm (F.rep.ρ a - 1) + frobNorm (F.rep.ρ b - 1) := by
  rw [← F.rep.ρ_mul]
  exact frobNorm_rep_sub_one_mul_le_cqsr F a b

private lemma quarterCoeff_plaq_mat_cancel_cqsr {d : ℕ}
    (M : Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hanti : ∀ α β, M β α = -M α β)
    (η : Fin 4 → Bool) {μ ν : Fin 4} (_hne : μ ≠ ν) :
    (if η μ && η ν then M μ ν else 0) +
      (∑ ρ : Fin 4, (quarterCoeff (η μ) (η ρ) : ℂ) • M μ ρ) +
      (∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) • M ν ρ) -
      (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) • M μ ρ) -
      (∑ ρ : Fin 4, (quarterCoeff (η ν) (η ρ) : ℂ) • M ν ρ) =
    ((1 / 4 : ℝ) : ℂ) • M μ ν := by
  have hdiff_μ :
      (∑ ρ : Fin 4, (quarterCoeff (η μ) (η ρ) : ℂ) • M μ ρ) -
      (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) • M μ ρ) =
      (((quarterCoeff (η μ) (η ν) - quarterCoeff (η μ) (!η ν) : ℝ) : ℂ)) • M μ ν := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · simp [sub_smul]
    · intro ρ _ hρ; simp [hρ]
    · intro hnot; exact absurd (Finset.mem_univ ν) hnot
  have hdiff_ν :
      (∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) • M ν ρ) -
      (∑ ρ : Fin 4, (quarterCoeff (η ν) (η ρ) : ℂ) • M ν ρ) =
      (((quarterCoeff (η ν) (η μ) - quarterCoeff (η ν) (!η μ) : ℝ) : ℂ)) • M μ ν := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
    · simp only [↓reduceIte, ← sub_smul, hanti μ ν, smul_neg, ← neg_smul]
      push_cast; congr 1; ring
    · intro ρ _ hρ; simp [hρ]
    · intro hnot; exact absurd (Finset.mem_univ μ) hnot
  have hite : (if η μ && η ν then M μ ν else 0) =
      (((if η μ && η ν then (1 : ℝ) else 0) : ℂ)) • M μ ν := by
    cases η μ && η ν <;> simp
  have hrearr :
      (if η μ && η ν then M μ ν else 0) +
        (∑ ρ : Fin 4, (quarterCoeff (η μ) (η ρ) : ℂ) • M μ ρ) +
        (∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) • M ν ρ) -
        (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) • M μ ρ) -
        (∑ ρ : Fin 4, (quarterCoeff (η ν) (η ρ) : ℂ) • M ν ρ) =
      (((if η μ && η ν then (1 : ℝ) else 0) : ℂ)) • M μ ν +
        ((∑ ρ : Fin 4, (quarterCoeff (η μ) (η ρ) : ℂ) • M μ ρ) -
          (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) • M μ ρ)) +
        ((∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) • M ν ρ) -
          (∑ ρ : Fin 4, (quarterCoeff (η ν) (η ρ) : ℂ) • M ν ρ)) := by
    rw [hite]; abel
  rw [hrearr, hdiff_μ, hdiff_ν, ← add_smul, ← add_smul]
  have hcC : (((if η μ && η ν then (1 : ℝ) else 0) : ℂ) +
      ((quarterCoeff (η μ) (η ν) - quarterCoeff (η μ) (!η ν) : ℝ) : ℂ) +
      ((quarterCoeff (η ν) (η μ) - quarterCoeff (η ν) (!η μ) : ℝ) : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by
    cases η μ <;> cases η ν <;> simp only [quarterCoeff] <;> norm_num
  rw [hcC]

/-- **`CQSR2` (`covSmoothQuarterConfig_plaquette_nonlinear_approx`):**
    Unconditional nonlinear non-Abelian plaquette approximation for `covSmoothQuarterConfig`
    (zero global gauge fixing!): for every small-field `V` (`∀ p_c, D(V_{p_c}) ≤ δ_V`,
    `0 ≤ δ_V`, `2 * √(2 * δ_V) < faithfulChartExtRadius F`, `12 * √(2 * δ_V) ≤ 1 / 10`) and
    every fine plaquette `p_f = (blockSite4D x η, ⟨(μ, ν), hlt⟩)`:
    `frobNorm (ρ(plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V) p_f) - 1 -
      (1 / 4 : ℝ) • coarseCurvMat F V x μ ν) ≤
      (1 / 4) * (∑ ρ, frobNorm (covCurvGrad F V x μ ν ρ) +
        ∑ ρ, frobNorm (covCurvGrad F V x ν μ ρ)) + 400 * δ_V`. -/
theorem covSmoothQuarterConfig_plaquette_nonlinear_approx
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V : Link4D Nc → G} {δ_V : ℝ} (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hlt : μ < ν) :
    frobNorm (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
        (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 -
        ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν) ≤
      (1 / 4 : ℝ) *
        ((∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ)) +
         (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ))) + 400 * δ_V := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  set M : ℝ := 2 * Real.sqrt (2 * δ_V)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 8 * δ_V := by
    dsimp only [M]
    have hrt := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V)
    nlinarith
  have hM_half : M ≤ 1 / 2 := by dsimp only [M]; linarith
  have hplaq_spec : ∀ p_c : Plaquette4D Nc,
      ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V p_c))‖ ≤ M ∧
      expEucl H hCl (logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V p_c))) =
        faithfulOnto F (plaquetteHolonomy4D V p_c) := fun p_c ↦ by
    have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (plaquetteHolonomy4D V p_c)
    rw [hs1] at hid
    have hD := hV p_c
    have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V p_c) - 1) ≤ Real.sqrt (2 * δ_V) := by
      have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V p_c) - 1) ^ 2 ≤ 2 * δ_V := by linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
    have hM_def : M = 2 * Real.sqrt (2 * δ_V) := rfl
    have hsp := logVec_spec_of_frobNorm_lt_half_cqsr F (g := plaquetteHolonomy4D V p_c)
      (by linarith)
    exact ⟨hsp.1.trans (by linarith), hsp.2.2⟩
  have hshift_le_M : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      frobNorm (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α)).1 ≤ M := by
    intro z ζ α
    rw [frobNorm_chartToLie]
    have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
      cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
    have hcurv_le : ∀ β : Fin 4, β ≠ α → ‖coarseCurvVec F V z α β‖ ≤ M := fun β hne ↦ by
      unfold coarseCurvVec
      rcases lt_or_gt_of_ne hne.symm with h1 | h2
      · simp only [h1, ↓reduceDIte]; exact (hplaq_spec (z, ⟨(α, β), h1⟩)).1
      · have hnot : ¬ α < β := not_lt.mpr h2.le
        simp only [hnot, h2, ↓reduceDIte, norm_neg]; exact (hplaq_spec (z, ⟨(β, α), h2⟩)).1
    unfold smoothQuarterLinShift
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    have hdiag0 : coarseCurvVec F V z α α = 0 := by unfold coarseCurvVec; simp
    rw [hdiag0, smul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ β ∈ Finset.univ.erase α, ‖quarterCoeff (ζ α) (ζ β) • coarseCurvVec F V z α β‖)
        ≤ ∑ _β ∈ Finset.univ.erase α, ((1 / 4 : ℝ) * M) := by
          refine Finset.sum_le_sum fun β hβ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hqc_le _ _) (hcurv_le β (Finset.mem_erase.mp hβ).1) (norm_nonneg _)
            (by norm_num)
      _ = (3 / 4 : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ α),
            Finset.card_univ, Fintype.card_fin]; norm_num; ring
      _ ≤ M := by linarith
  have hrep_exp : ∀ v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
      F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
        NormedSpace.exp (chartToLie H hCl v).1 := fun v ↦ by
    have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
    exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
  have hrep_exp_inv : ∀ v : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
      F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v))⁻¹ =
        NormedSpace.exp (-(chartToLie H hCl v).1) := fun v ↦ by
    rw [← rep_conjTranspose_eq_inv_cqsr F, hrep_exp]
    have hneg : (faithfulHomeomorph F).symm (expEucl H hCl (-v)) =
        ((faithfulHomeomorph F).symm (expEucl H hCl v))⁻¹ := by
      apply F.faithful
      rw [hrep_exp, ← rep_conjTranspose_eq_inv_cqsr F, hrep_exp]
      have h1 : (chartToLie H hCl (-v)).1 = -(chartToLie H hCl v).1 := by
        rw [map_neg]; rfl
      rw [h1]
      have hskew := (chartToLie H hCl v).2.1
      have hmul : NormedSpace.exp (chartToLie H hCl v).1 *
          NormedSpace.exp (-(chartToLie H hCl v).1) = 1 :=
        exp_mul_exp_neg (chartToLie H hCl v).1
      calc NormedSpace.exp (-(chartToLie H hCl v).1)
          = ((NormedSpace.exp (chartToLie H hCl v).1)ᴴ *
              NormedSpace.exp (chartToLie H hCl v).1) *
              NormedSpace.exp (-(chartToLie H hCl v).1) := by
              have hu : ((expUnitary (chartToLie H hCl v).1 hskew).1)ᴴ *
                  (expUnitary (chartToLie H hCl v).1 hskew).1 = 1 :=
                (expUnitary (chartToLie H hCl v).1 hskew).2.1
              change _ = ((expUnitary (chartToLie H hCl v).1 hskew).1ᴴ *
                (expUnitary (chartToLie H hCl v).1 hskew).1) * _
              rw [hu, Matrix.one_mul]
        _ = (NormedSpace.exp (chartToLie H hCl v).1)ᴴ *
              (NormedSpace.exp (chartToLie H hCl v).1 *
                NormedSpace.exp (-(chartToLie H hCl v).1)) := Matrix.mul_assoc _ _ _
        _ = (NormedSpace.exp (chartToLie H hCl v).1)ᴴ := by rw [hmul, Matrix.mul_one]
    have heq := congrArg F.rep.ρ hneg.symm
    have h1' : (chartToLie H hCl (-v)).1 = -(chartToLie H hCl v).1 := by
      rw [map_neg]; rfl
    rw [hrep_exp (-v), h1', ← rep_conjTranspose_eq_inv_cqsr F, hrep_exp v] at heq
    exact heq
  -- Set up the 4 (or 5) group factors from `CQSR1b` and Lie-algebra generators `Y0..Y3` (`Yp`).
  let A : Site4D Nc → (Fin 4 → Bool) → Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun z ζ α ↦
    (chartToLie H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α)).1
  let E : Site4D Nc → (Fin 4 → Bool) → Fin 4 → G := fun z ζ α ↦
    (faithfulHomeomorph F).symm
      (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z ζ α))
  let g0 : G := E x η μ
  let g1 : G := if η μ then V (x, μ) * E (shiftSite4D x μ) (Function.update η μ false) ν *
      (V (x, μ))⁻¹ else E x (Function.update η μ true) ν
  let g2 : G := if η ν then V (x, ν) * (E (shiftSite4D x ν) (Function.update η ν false) μ)⁻¹ *
      (V (x, ν))⁻¹ else (E x (Function.update η ν true) μ)⁻¹
  let g3 : G := (E x η ν)⁻¹
  let Y0 : Matrix (Fin d) (Fin d) ℂ := A x η μ
  let Y1 : Matrix (Fin d) (Fin d) ℂ :=
    if η μ then F.rep.ρ (V (x, μ)) * A (shiftSite4D x μ) (Function.update η μ false) ν *
        F.rep.ρ (V (x, μ))⁻¹
    else A x (Function.update η μ true) ν
  let Y2 : Matrix (Fin d) (Fin d) ℂ :=
    if η ν then -(F.rep.ρ (V (x, ν)) * A (shiftSite4D x ν) (Function.update η ν false) μ *
        F.rep.ρ (V (x, ν))⁻¹)
    else -(A x (Function.update η ν true) μ)
  let Y3 : Matrix (Fin d) (Fin d) ℂ := -(A x η ν)
  let Yp : Matrix (Fin d) (Fin d) ℂ := coarseCurvMat F V x μ ν
  have hY0_M : frobNorm Y0 ≤ M := hshift_le_M x η μ
  have hY1_M : frobNorm Y1 ≤ M := by
    dsimp only [Y1]
    cases η μ
    · exact hshift_le_M x _ ν
    · simp only [↓reduceIte]
      rw [frobNorm_rep_conj_cqsr F]; exact hshift_le_M _ _ ν
  have hY2_M : frobNorm Y2 ≤ M := by
    dsimp only [Y2]
    cases η ν
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [frobNorm_neg]; exact hshift_le_M x _ μ
    · simp only [↓reduceIte]
      rw [frobNorm_neg, frobNorm_rep_conj_cqsr F]; exact hshift_le_M _ _ μ
  have hY3_M : frobNorm Y3 ≤ M := by rw [frobNorm_neg]; exact hshift_le_M x η ν
  have hYp_M : frobNorm Yp ≤ M := by
    dsimp only [Yp, coarseCurvMat]
    rw [frobNorm_chartToLie]
    unfold coarseCurvVec
    simp only [hlt, ↓reduceDIte]
    exact (hplaq_spec (x, ⟨(μ, ν), hlt⟩)).1
  have hg0_eq : F.rep.ρ g0 = NormedSpace.exp Y0 := hrep_exp _
  have hg1_eq : F.rep.ρ g1 = NormedSpace.exp Y1 := by
    dsimp only [g1, Y1]
    cases η μ
    · exact hrep_exp _
    · simp only [↓reduceIte]
      rw [F.rep.ρ_mul, F.rep.ρ_mul, hrep_exp, exp_conj_rep_cqsr F (V (x, μ))]
  have hg2_eq : F.rep.ρ g2 = NormedSpace.exp Y2 := by
    dsimp only [g2, Y2]
    cases η ν
    · exact hrep_exp_inv _
    · simp only [↓reduceIte]
      rw [F.rep.ρ_mul, F.rep.ρ_mul, hrep_exp_inv, ← exp_conj_rep_cqsr F (V (x, ν))]
      congr 1; simp
      rfl
  have hg3_eq : F.rep.ρ g3 = NormedSpace.exp Y3 := hrep_exp_inv _
  have hgp_eq : F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) = NormedSpace.exp Yp := by
    dsimp only [Yp, coarseCurvMat]
    unfold coarseCurvVec
    simp only [hlt, ↓reduceDIte]
    have h := congrArg (fun z : H ↦ (z.1 : Matrix (Fin d) (Fin d) ℂ))
      (hplaq_spec (x, ⟨(μ, ν), hlt⟩)).2
    exact h.symm
  -- Helper bounds for each single exponential factor: `‖U - 1‖ ≤ 2 M`, `‖U - 1 - Y‖ ≤ 2 M^2`.
  have hfac_bd : ∀ {U Y : Matrix (Fin d) (Fin d) ℂ},
      U = NormedSpace.exp Y → frobNorm Y ≤ M →
      frobNorm (U - 1) ≤ 2 * M ∧ frobNorm (U - 1 - Y) ≤ 2 * M ^ 2 := fun {U Y} hU hYM ↦ by
    rw [hU]
    have hY_half : frobNorm Y ≤ 1 / 2 := hYM.trans hM_half
    exact ⟨(frobNorm_exp_sub_one_le hY_half).trans (by linarith),
      (frobNorm_exp_sub_one_sub_linear_cqsr hY_half).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg _) hYM 2) (by norm_num))⟩
  obtain ⟨hU0, hR0⟩ := hfac_bd hg0_eq hY0_M
  obtain ⟨hU1, hR1⟩ := hfac_bd hg1_eq hY1_M
  obtain ⟨hU2, hR2⟩ := hfac_bd hg2_eq hY2_M
  obtain ⟨hU3, hR3⟩ := hfac_bd hg3_eq hY3_M
  obtain ⟨hUp, hRp⟩ := hfac_bd hgp_eq hYp_M
  -- Bound the product error `frobNorm (ρ(plaq) - 1 - L_sum) ≤ 50 * M^2 = 400 * δ_V`.
  let L_sum : Matrix (Fin d) (Fin d) ℂ :=
    (if η μ && η ν then Yp else 0) + Y0 + Y1 + Y2 + Y3
  have hprod_err :
      frobNorm (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 - L_sum) ≤ 400 * δ_V := by
    rw [covSmoothQuarterConfig_plaq_transport_exact F hNf V x η hlt]
    change frobNorm (F.rep.ρ (if η μ && η ν then
        g0 * g1 * plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩) * g2 * g3
      else g0 * g1 * g2 * g3) - 1 - L_sum) ≤ 400 * δ_V
    have h01_R := frobNorm_mul_linear_approx_cqsr hU0 hU1 hR0 hR1
    have h01_U : frobNorm (F.rep.ρ g0 * F.rep.ρ g1 - 1) ≤ 4 * M :=
      (frobNorm_mul_sub_one_le_unitary_cqsr F g0 g1).trans (by linarith)
    cases hboth : η μ && η ν
    · simp only [L_sum, hboth, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_mul]
      have h012_R := frobNorm_mul_linear_approx_cqsr h01_U hU2 h01_R hR2
      have h012_U : frobNorm (F.rep.ρ g0 * F.rep.ρ g1 * F.rep.ρ g2 - 1) ≤ 6 * M := by
        rw [← F.rep.ρ_mul]
        exact (frobNorm_mul_sub_one_le_unitary_cqsr F (g0 * g1) g2).trans (by
          rw [F.rep.ρ_mul]; linarith)
      have h0123_R := frobNorm_mul_linear_approx_cqsr h012_U hU3 h012_R hR3
      have h32 : 2 * M ^ 2 + 2 * M ^ 2 + 2 * M * (2 * M) + 2 * M ^ 2 + 4 * M * (2 * M) +
          2 * M ^ 2 + 6 * M * (2 * M) = 32 * M ^ 2 := by ring
      rw [h32, hM_sq] at h0123_R
      linarith
    · simp only [L_sum, hboth, ↓reduceIte]
      rw [F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_mul]
      set gp := plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)
      have h01p_R := frobNorm_mul_linear_approx_cqsr h01_U hUp h01_R hRp
      have h01p_U : frobNorm (F.rep.ρ g0 * F.rep.ρ g1 * F.rep.ρ gp - 1) ≤ 6 * M := by
        rw [← F.rep.ρ_mul]
        exact (frobNorm_mul_sub_one_le_unitary_cqsr F (g0 * g1) gp).trans (by
          rw [F.rep.ρ_mul]; linarith)
      have h01p2_R := frobNorm_mul_linear_approx_cqsr h01p_U hU2 h01p_R hR2
      have h01p2_U : frobNorm (F.rep.ρ g0 * F.rep.ρ g1 * F.rep.ρ gp * F.rep.ρ g2 - 1) ≤ 8 * M := by
        rw [← F.rep.ρ_mul, ← F.rep.ρ_mul]
        exact (frobNorm_mul_sub_one_le_unitary_cqsr F (g0 * g1 * gp) g2).trans (by
          rw [F.rep.ρ_mul, F.rep.ρ_mul]; linarith)
      have h01p23_R := frobNorm_mul_linear_approx_cqsr h01p2_U hU3 h01p2_R hR3
      have h50 : 2 * M ^ 2 + 2 * M ^ 2 + 2 * M * (2 * M) + 2 * M ^ 2 + 4 * M * (2 * M) +
          2 * M ^ 2 + 6 * M * (2 * M) + 2 * M ^ 2 + 8 * M * (2 * M) = 50 * M ^ 2 := by ring
      have hre : Y0 + Y1 + Yp + Y2 + Y3 = Yp + Y0 + Y1 + Y2 + Y3 := by abel
      rw [hre, h50, hM_sq] at h01p23_R
      linarith
  -- Decompose `L_sum - (1 / 4) • Yp` into `covCurvGrad` via `quarterCoeff_plaq_mat_cancel_cqsr`.
  have hA_eq : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (α : Fin 4),
      A z ζ α = ∑ ρ : Fin 4, (quarterCoeff (ζ α) (ζ ρ) : ℂ) • coarseCurvMat F V z α ρ := by
    intro z ζ α
    dsimp only [A, smoothQuarterLinShift, coarseCurvMat]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [map_smul]; rfl
  have hM_anti : ∀ α β, coarseCurvMat F V x β α = -coarseCurvMat F V x α β := fun α β ↦ by
    unfold coarseCurvMat coarseCurvVec
    by_cases h1 : β < α
    · have h2 : ¬ α < β := not_lt.mpr h1.le
      simp only [h1, h2, ↓reduceDIte, map_neg]
      change _ = -(-(chartToLie H hCl _).1)
      simp
      rfl
    · by_cases h2 : α < β
      · simp only [h1, h2, ↓reduceDIte, map_neg]; rfl
      · simp only [h1, h2, ↓reduceDIte, map_zero]
        change (0 : Matrix (Fin d) (Fin d) ℂ) = -0; simp
  have hne : μ ≠ ν := ne_of_lt hlt
  have hY1_decomp : Y1 =
      (∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) •
        coarseCurvMat F V x ν ρ) +
      (if η μ then
        ∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then false else η ρ) : ℂ) •
          covCurvGrad F V x μ ν ρ
      else 0) := by
    dsimp only [Y1]
    cases hημ : η μ
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
      rw [hA_eq]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne.symm]
      by_cases hρ : ρ = μ
      · subst hρ; simp
      · simp [hρ]
    · simp only [↓reduceIte, Bool.not_true]
      rw [hA_eq, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne.symm, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      congr 1
      · by_cases hρ : ρ = μ
        · subst hρ; simp
        · simp [hρ]
      · unfold covCurvGrad; abel
  have hY2_decomp : Y2 =
      -(∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) •
        coarseCurvMat F V x μ ρ) -
      (if η ν then
        ∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
          covCurvGrad F V x ν μ ρ
      else 0) := by
    dsimp only [Y2]
    cases hην : η ν
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Bool.not_false]
      rw [hA_eq]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Function.update_of_ne hne]
      by_cases hρ : ρ = ν
      · subst hρ; simp
      · simp [hρ]
    · simp only [↓reduceIte, Bool.not_true]
      rw [hA_eq, Matrix.mul_sum, Matrix.sum_mul]
      have hsum :
          (∑ ρ : Fin 4, F.rep.ρ (V (x, ν)) *
              ((quarterCoeff (Function.update η ν false μ) (Function.update η ν false ρ) : ℂ) •
                coarseCurvMat F V (shiftSite4D x ν) μ ρ) * F.rep.ρ (V (x, ν))⁻¹) =
          (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
            coarseCurvMat F V x μ ρ) +
          (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
            covCurvGrad F V x ν μ ρ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Function.update_of_ne hne, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
        congr 1
        · by_cases hρ : ρ = ν
          · subst hρ; simp
          · simp [hρ]
        · unfold covCurvGrad; abel
      rw [hsum]; abel
  have hL_diff : L_sum - ((1 / 4 : ℝ) : ℂ) • Yp =
      (if η μ then
        ∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then false else η ρ) : ℂ) •
          covCurvGrad F V x μ ν ρ
      else 0) -
      (if η ν then
        ∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
          covCurvGrad F V x ν μ ρ
      else 0) := by
    dsimp only [L_sum, Y0, Y3]
    rw [hA_eq x η μ, hA_eq x η ν, hY1_decomp, hY2_decomp]
    have hcan := quarterCoeff_plaq_mat_cancel_cqsr (coarseCurvMat F V x) hM_anti η hne
    have hrearr :
        (if η μ && η ν then Yp else 0) +
          (∑ ρ : Fin 4, (quarterCoeff (η μ) (η ρ) : ℂ) • coarseCurvMat F V x μ ρ) +
          ((∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) •
              coarseCurvMat F V x ν ρ) +
            (if η μ then
              ∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then false else η ρ) : ℂ) •
                covCurvGrad F V x μ ν ρ
            else 0)) +
          (-(∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) •
              coarseCurvMat F V x μ ρ) -
            (if η ν then
              ∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
                covCurvGrad F V x ν μ ρ
            else 0)) +
          -(∑ ρ : Fin 4, (quarterCoeff (η ν) (η ρ) : ℂ) • coarseCurvMat F V x ν ρ) -
          ((1 / 4 : ℝ) : ℂ) • Yp =
        ((if η μ && η ν then coarseCurvMat F V x μ ν else 0) +
          (∑ ρ : Fin 4, (quarterCoeff (η μ) (η ρ) : ℂ) • coarseCurvMat F V x μ ρ) +
          (∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then !η μ else η ρ) : ℂ) •
              coarseCurvMat F V x ν ρ) -
          (∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then !η ν else η ρ) : ℂ) •
              coarseCurvMat F V x μ ρ) -
          (∑ ρ : Fin 4, (quarterCoeff (η ν) (η ρ) : ℂ) • coarseCurvMat F V x ν ρ) -
          ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν) +
        (if η μ then
          ∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then false else η ρ) : ℂ) •
            covCurvGrad F V x μ ν ρ
        else 0) -
        (if η ν then
          ∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
            covCurvGrad F V x ν μ ρ
        else 0) := by
      dsimp only [Yp]; abel
    rw [hrearr, hcan, sub_self, zero_add]
  have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
    cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
  have hfrob_smul : ∀ (c : ℝ) (B : Matrix (Fin d) (Fin d) ℂ),
      frobNorm ((c : ℂ) • B) = |c| * frobNorm B := fun c B ↦ by
    change frobNorm (c • B) = |c| * frobNorm B
    exact frobNorm_smul c B
  have hL_bd : frobNorm (L_sum - ((1 / 4 : ℝ) : ℂ) • Yp) ≤
      (1 / 4 : ℝ) *
        ((∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ)) +
         (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ))) := by
    rw [hL_diff]
    have hsub_le : ∀ P Q : Matrix (Fin d) (Fin d) ℂ,
        frobNorm (P - Q) ≤ frobNorm P + frobNorm Q := fun P Q ↦ by
      rw [sub_eq_add_neg]
      exact (frobNorm_add_le P (-Q)).trans_eq (by rw [frobNorm_neg])
    have hb1 : frobNorm (if η μ then
          ∑ ρ : Fin 4, (quarterCoeff (η ν) (if ρ = μ then false else η ρ) : ℂ) •
            covCurvGrad F V x μ ν ρ
        else 0) ≤ (1 / 4 : ℝ) * ∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ) := by
      cases η μ
      · simp only [Bool.false_eq_true, ↓reduceIte, frobNorm_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)
      · simp only [↓reduceIte]
        rw [frobNorm_eq_frob]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [← frobNorm_eq_frob, hfrob_smul]
        exact mul_le_mul_of_nonneg_right (hqc_le _ _) (frobNorm_nonneg _)
    have hb2 : frobNorm (if η ν then
          ∑ ρ : Fin 4, (quarterCoeff (η μ) (if ρ = ν then false else η ρ) : ℂ) •
            covCurvGrad F V x ν μ ρ
        else 0) ≤ (1 / 4 : ℝ) * ∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ) := by
      cases η ν
      · simp only [Bool.false_eq_true, ↓reduceIte, frobNorm_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)
      · simp only [↓reduceIte]
        rw [frobNorm_eq_frob]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [← frobNorm_eq_frob, hfrob_smul]
        exact mul_le_mul_of_nonneg_right (hqc_le _ _) (frobNorm_nonneg _)
    exact (hsub_le _ _).trans (by linarith)
  have htri :
      F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 - ((1 / 4 : ℝ) : ℂ) • Yp =
      (F.rep.ρ (plaquetteHolonomy4D (covSmoothQuarterConfig F hNf V)
          (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1 - L_sum) +
      (L_sum - ((1 / 4 : ℝ) : ℂ) • Yp) := by abel
  rw [htri]
  exact (frobNorm_add_le _ _).trans (by linarith)

end CQSR2

/-! ## Section 3 (`CQSR3`): Full Nonlinear Group `4 * S_W → 1 * S_W + O(δ_V^{3/2})` Relaxation -/

section CQSR3

private lemma abs_frobInner_le_mul_cqsr {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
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

private lemma frobInner_skew_cube_eq_zero_cqsr {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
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

private lemma skew_exp_frobNorm_sq_taylor_cqsr {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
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
      frobInner_skew_cube_eq_zero_cqsr hskew, mul_zero, zero_add]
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

private lemma frobNorm_sq_diff_le_cqsr {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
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

private lemma extendTreeOne_covSmoothQuarterNonTree_eq_gaugeTransform_cqsr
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

/-- **`CQSR3` (`covSmoothQuarterNonTree_wilsonDeficit_relaxation_le`):**
    **Full nonlinear non-Abelian group `4 * S_W → 1 * S_W` Wilson deficit relaxation theorem** on
    the tree-fixed non-tree manifold `extendTreeOne (covSmoothQuarterNonTree F hNf V)` for EVERY
    compact Lie group `G` and EVERY faithful carrier `F` (zero global gauge fixing!):
    1. General small-field `V` with `∀ x α μ ν, frobNorm (covCurvGrad F V x α μ ν) ≤ η_g`:
       `|∑ p_f, D(U_cov_nt_{p_f}) - ∑ p_c, D(V_{p_c})| ≤
        |Plaquette4D Nc| * (16 * (2 * η_g + 400 * δ_V) * (2 * √(2 * δ_V) + 2 * η_g + 400 * δ_V) +
          16 * δ_V ^ 2)`;
    2. Covariantly constant curvature (`η_g = 0`, covering every twisted-torus Maxwell minimum in
       ANY gauge!):
       `|∑ p_f, D(U_cov_nt_{p_f}) - ∑ p_c, D(V_{p_c})| ≤
        192000 * |Plaquette4D Nc| * δ_V ^ (3 / 2 : ℝ)`. -/
theorem covSmoothQuarterNonTree_wilsonDeficit_relaxation_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V : Link4D Nc → G} {δ_V η_g : ℝ} (hδ_nn : 0 ≤ δ_V) (hη_nn : 0 ≤ η_g)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hgrad : ∀ (x : Site4D Nc) (α μ ν : Fin 4), frobNorm (covCurvGrad F V x α μ ν) ≤ η_g) :
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    |(∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
      (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))| ≤
      (Fintype.card (Plaquette4D Nc) : ℝ) *
        (16 * (2 * η_g + 400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) +
          16 * δ_V ^ 2) ∧
    (η_g = 0 →
      |(∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
        (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))| ≤
        192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ)) := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  let U_cov := covSmoothQuarterConfig F hNf V
  let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
  have hplaq_nt_eq : ∀ p_f : Plaquette4D Nf,
      F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f) = F.wilsonPlaq (plaquetteHolonomy4D U_cov p_f) :=
    fun p_f ↦ by
      dsimp only [U_nt, U_cov]
      rw [extendTreeOne_covSmoothQuarterNonTree_eq_gaugeTransform_cqsr F hNf V,
        plaquetteHolonomy4D_gaugeTransform, wilsonPlaq_conj_cqsr F]
  -- Per-plaquette error bound: `|D(U_cov_{p_f}) - (1/16) D(V_{p_c})| ≤ ε_p * (2√(2δ) + ε_p) + δ²`.
  set ε_p : ℝ := 2 * η_g + 400 * δ_V
  have hεp_nn : 0 ≤ ε_p := by dsimp only [ε_p]; linarith
  have hper_plaq : ∀ (x : Site4D Nc) (η : Fin 4 → Bool)
      (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      |((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_cov (blockSite4D x η, pq))) -
        (1 / 16 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)))| ≤
      ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) + δ_V ^ 2 := by
    intro x η pq
    rcases pq with ⟨⟨μ, ν⟩, hlt⟩
    have happ := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10 hV x η
      hlt
    have hgrad_bd : (1 / 4 : ℝ) *
        ((∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ)) +
         (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ))) ≤ 2 * η_g := by
      have hs1' : (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ)) ≤ 4 * η_g := by
        calc (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x μ ν ρ))
            ≤ ∑ _ρ : Fin 4, η_g := Finset.sum_le_sum fun ρ _ ↦ hgrad x μ ν ρ
          _ = 4 * η_g := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
      have hs2' : (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ)) ≤ 4 * η_g := by
        calc (∑ ρ : Fin 4, frobNorm (covCurvGrad F V x ν μ ρ))
            ≤ ∑ _ρ : Fin 4, η_g := Finset.sum_le_sum fun ρ _ ↦ hgrad x ν μ ρ
          _ = 4 * η_g := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
      linarith
    set A : Matrix (Fin d) (Fin d) ℂ :=
      F.rep.ρ (plaquetteHolonomy4D U_cov (blockSite4D x η, ⟨(μ, ν), hlt⟩)) - 1
    set X_p : Matrix (Fin d) (Fin d) ℂ := coarseCurvMat F V x μ ν
    set B : Matrix (Fin d) (Fin d) ℂ := ((1 / 4 : ℝ) : ℂ) • X_p
    have hAB_le : frobNorm (A - B) ≤ ε_p := by
      have h1 : A - B = F.rep.ρ (plaquetteHolonomy4D U_cov (blockSite4D x η, ⟨(μ, ν), hlt⟩)) -
          1 - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V x μ ν := rfl
      rw [h1]; dsimp only [ε_p]; linarith
    -- Relate `X_p` to `plaquetteHolonomy4D V (x, (μ, ν))`.
    have hid_V := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
      (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
    rw [hs1] at hid_V
    have hDV_le : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) ≤ δ_V :=
      hV (x, ⟨(μ, ν), hlt⟩)
    have hfnV : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ≤
        Real.sqrt (2 * δ_V) := by
      have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
          2 * δ_V := by linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
    have hsp := logVec_spec_of_frobNorm_lt_half_cqsr F
      (g := plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) (by linarith)
    have hXp_norm : frobNorm X_p ≤ 2 * Real.sqrt (2 * δ_V) := by
      dsimp only [X_p, coarseCurvMat]
      rw [frobNorm_chartToLie]
      unfold coarseCurvVec
      simp only [hlt, ↓reduceDIte]
      exact hsp.1.trans (by linarith)
    have hXp_10 : frobNorm X_p ≤ 1 / 10 := by linarith
    have hXp_skew : X_pᴴ = -X_p := (chartToLie H hCl (coarseCurvVec F V x μ ν)).2.1
    have hXp_exp : F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) = NormedSpace.exp X_p := by
      dsimp only [X_p, coarseCurvMat]
      unfold coarseCurvVec
      simp only [hlt, ↓reduceDIte]
      exact (congrArg (fun z : H ↦ (z.1 : Matrix (Fin d) (Fin d) ℂ)) hsp.2.2).symm
    have htay := skew_exp_frobNorm_sq_taylor_cqsr hXp_skew
    rw [← hXp_exp] at htay
    have htay_lr := abs_le.mp htay
    have hXp2_100 : frobNorm X_p ^ 2 ≤ 1 / 100 := by
      have h := pow_le_pow_left₀ (frobNorm_nonneg _) hXp_10 2
      norm_num at h; exact h
    have hXp4_le : frobNorm X_p ^ 4 ≤ (1 / 100 : ℝ) * frobNorm X_p ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hXp2_100 (sq_nonneg (frobNorm X_p))
      nlinarith
    have hXp2_bd : (2 / 5 : ℝ) * frobNorm X_p ^ 2 ≤ δ_V := by linarith
    have hXp4_δ2 : (1 / 32 : ℝ) * ((7 / 12 : ℝ) * frobNorm X_p ^ 4) ≤ δ_V ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hXp2_bd 2
      have h4_nn : 0 ≤ frobNorm X_p ^ 4 := by positivity
      nlinarith
    have hB_norm : frobNorm B ≤ (1 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
      dsimp only [B]
      have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = |(1 / 4 : ℝ)| * frobNorm X_p :=
        frobNorm_smul (1 / 4 : ℝ) X_p
      rw [hsm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
    have hsq_diff := frobNorm_sq_diff_le_cqsr A B
    have hsq_bd : |frobNorm A ^ 2 - frobNorm B ^ 2| ≤
        ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) := by
      have h1 : frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) ≤
          ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) :=
        mul_le_mul hAB_le (by linarith [Real.sqrt_nonneg (2 * δ_V)])
          (by linarith [frobNorm_nonneg B, frobNorm_nonneg (A - B)]) hεp_nn
      exact hsq_diff.trans h1
    have hB_sq : frobNorm B ^ 2 = (1 / 16 : ℝ) * frobNorm X_p ^ 2 := by
      dsimp only [B]
      have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = |(1 / 4 : ℝ)| * frobNorm X_p :=
        frobNorm_smul (1 / 4 : ℝ) X_p
      rw [hsm]; norm_num; ring
    have hid_U := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
      (plaquetteHolonomy4D U_cov (blockSite4D x η, ⟨(μ, ν), hlt⟩))
    rw [hs1] at hid_U
    have h1 := abs_le.mp hsq_bd
    have hU_eq : (d : ℝ) - F.wilsonPlaq
        (plaquetteHolonomy4D U_cov (blockSite4D x η, ⟨(μ, ν), hlt⟩)) =
        (1 / 2 : ℝ) * frobNorm A ^ 2 := hid_U
    rw [hU_eq, hid_V]
    have hnn_term : 0 ≤ ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Sum over all `16 * |Plaquette4D Nc|` fine plaquettes using `blockSiteEquiv hNf`.
  have hsum_f :
      (∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) =
      ∑ p_c : Plaquette4D Nc, ∑ η : Fin 4 → Bool,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_cov (blockSite4D p_c.1 η, p_c.2))) := by
    simp_rw [hplaq_nt_eq]
    unfold Plaquette4D
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [← (blockSiteEquiv hNf).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    rfl
  have hgen :
      |(∑ p_f : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
        (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))| ≤
      (Fintype.card (Plaquette4D Nc) : ℝ) *
        (16 * ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) + 16 * δ_V ^ 2) := by
    rw [hsum_f, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ p_c : Plaquette4D Nc,
            |(∑ η : Fin 4 → Bool,
                ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_cov (blockSite4D p_c.1 η, p_c.2)))) -
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))|)
        ≤ ∑ _p_c : Plaquette4D Nc,
            (16 * ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) + 16 * δ_V ^ 2) := by
          refine Finset.sum_le_sum fun p_c _ ↦ ?_
          have h16 : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) =
              ∑ _η : Fin 4 → Bool,
                (1 / 16 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin]; norm_num; ring
          conv_lhs => rw [h16, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ η : Fin 4 → Bool,
                  |((d : ℝ) -
                      F.wilsonPlaq (plaquetteHolonomy4D U_cov (blockSite4D p_c.1 η, p_c.2))) -
                    (1 / 16 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))|)
              ≤ ∑ _η : Fin 4 → Bool, (ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) + δ_V ^ 2) :=
                Finset.sum_le_sum fun η _ ↦ hper_plaq p_c.1 η p_c.2
            _ = 16 * ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) + 16 * δ_V ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin]; norm_num; ring
      _ = (Fintype.card (Plaquette4D Nc) : ℝ) *
            (16 * ε_p * (2 * Real.sqrt (2 * δ_V) + ε_p) + 16 * δ_V ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hε_def : ε_p = 2 * η_g + 400 * δ_V := rfl
  have hgen' : |(∑ p_f : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_nt p_f))) -
      (∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)))| ≤
      (Fintype.card (Plaquette4D Nc) : ℝ) *
        (16 * ε_p * (2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V) + 16 * δ_V ^ 2) := by
    have h2 : 2 * Real.sqrt (2 * δ_V) + 2 * η_g + 400 * δ_V =
        2 * Real.sqrt (2 * δ_V) + ε_p := by rw [hε_def]; ring
    rw [h2]; exact hgen
  refine ⟨hgen', fun hη0 ↦ ?_⟩
  have hgen0 := hgen
  have hε0 : ε_p = 400 * δ_V := by dsimp only [ε_p]; rw [hη0]; ring
  rw [hε0] at hgen0
  have hpow32 : δ_V ^ (3 / 2 : ℝ) = δ_V * Real.sqrt δ_V := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hδ_nn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hrt2 : Real.sqrt (2 * δ_V) ≤ 2 * Real.sqrt δ_V := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      have h2 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h2
    nlinarith [Real.sqrt_nonneg δ_V]
  have hrt_le1 : Real.sqrt δ_V ≤ 1 / 120 := by
    have h1 : Real.sqrt δ_V ≤ Real.sqrt (2 * δ_V) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hδ_le_rt : δ_V ≤ (1 / 120 : ℝ) * Real.sqrt δ_V := by
    have hsq : Real.sqrt δ_V * Real.sqrt δ_V = δ_V := Real.mul_self_sqrt hδ_nn
    nlinarith [Real.sqrt_nonneg δ_V]
  have hcoef : 16 * (400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 400 * δ_V) + 16 * δ_V ^ 2 ≤
      192000 * (δ_V * Real.sqrt δ_V) := by
    have hsum_le : 2 * Real.sqrt (2 * δ_V) + 400 * δ_V ≤ 8 * Real.sqrt δ_V := by linarith
    have h1 : 16 * (400 * δ_V) * (2 * Real.sqrt (2 * δ_V) + 400 * δ_V) ≤
        51200 * (δ_V * Real.sqrt δ_V) := by nlinarith
    have h2 : 16 * δ_V ^ 2 ≤ 16 * (δ_V * Real.sqrt δ_V) := by nlinarith
    nlinarith [mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
  rw [hpow32]
  have hmul := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (Fintype.card (Plaquette4D Nc)))
  linarith

end CQSR3

/-! ## Section 4 (`CQSR4`): Nonlinear `16 * S_W → 8 * S_W` Symanzik Relaxation & Chart Nesting -/

section CQSR4

private lemma shiftSite4D_blockSite4D_cell_mem_nbr_cqsr {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    ((blockSiteEquiv hNf).symm (shiftSite4D (blockSite4D (Nf := Nf) x η) μ)).1 ∈
      cellShiftNbr x := by
  cases hη : η μ
  · have hinv : (blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) x (Function.update η μ true)) = (x, Function.update η μ true) :=
      (blockSiteEquiv hNf).symm_apply_apply (x, Function.update η μ true)
    rw [shiftSite4D_blockSite4D_false_cqsr x η hη, hinv]
    exact Finset.mem_insert_self x _
  · have hinv : (blockSiteEquiv hNf).symm
        (blockSite4D (Nf := Nf) (shiftSite4D x μ) (Function.update η μ false)) =
        (shiftSite4D x μ, Function.update η μ false) :=
      (blockSiteEquiv hNf).symm_apply_apply (shiftSite4D x μ, Function.update η μ false)
    rw [shiftSite4D_blockSite4D_true_cqsr hNf x η hη, hinv]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, rfl⟩)

private lemma frobNorm_intraBlockTreeGauge_cov_le_cqsr
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G) (z : Site4D Nc) {δ_V : ℝ} (_hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hVz : ∀ p_c ∈ coarseCellPlaqFinset Nc z,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (η : Fin 4 → Bool) :
    frobNorm (F.rep.ρ (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) z η)) - 1) ≤ 12 * Real.sqrt (2 * δ_V) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hspec := faithfulChartExtRadius_spec F
  have hrad_10 : faithfulChartExtRadius F ≤ 1 / 10 :=
    hspec.2.1.trans (haarChartRadius_le_tenth H hCl)
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hshift_bd : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ μ‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
    intro ζ μ
    have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
      cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
    have hcurv_le : ∀ ν : Fin 4, ν ≠ μ → ‖coarseCurvVec F V z μ ν‖ ≤ 2 * Real.sqrt (2 * δ_V) :=
      fun ν hne ↦ by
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
          exact (logVec_spec_of_frobNorm_lt_half_cqsr F (by linarith)).1.trans (by linarith)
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
            Finset.card_univ, Fintype.card_fin]; norm_num; ring
  have htree_step : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4), ζ μ = false →
      frobNorm (F.rep.ρ (covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) z ζ, μ)) - 1) ≤
        3 * Real.sqrt (2 * δ_V) := fun ζ μ hζ ↦ by
    unfold covSmoothQuarterConfig
    have hinv : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z ζ) = (z, ζ) :=
      (blockSiteEquiv hNf).left_inv (z, ζ)
    rw [extendTreeOne_coarseBlockBg_apply_cqsr hNf V z ζ μ, hζ]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hinv]
    set v := smoothQuarterLinShift (coarseCurvVec F V) z ζ μ
    have hv_le := hshift_bd ζ μ
    have hv_10 : ‖v‖ ≤ 1 / 10 := by linarith
    have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
      rw [norm_zero]; norm_num
    have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
    rw [sub_zero, expEucl_zero_mat H hCl] at hlip
    have hrep : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
        ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
      have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
      exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
    rw [hrep]; linarith [Real.sqrt_nonneg (2 * δ_V)]
  have hcond_step : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4) (b : Bool), ζ μ = false →
      frobNorm (F.rep.ρ (condStepHol (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) z ζ) μ b) - 1) ≤ 3 * Real.sqrt (2 * δ_V) := fun ζ μ b hζ ↦ by
    cases b
    · have hone : condStepHol (covSmoothQuarterConfig F hNf V)
          (blockSite4D (Nf := Nf) z ζ) μ false = 1 := rfl
      rw [hone, F.rep.ρ_one, sub_self, frobNorm_zero]
      positivity
    · exact htree_step ζ μ hζ
  unfold intraBlockTreeGauge
  have hinv_zη : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η) = (z, η) :=
    (blockSiteEquiv hNf).symm_apply_apply (z, η)
  rw [hinv_zη]
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  have hw0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
    (blockSite4D_zeroParity z).symm
  have hcs_upd : ∀ (ζ : Fin 4 → Bool) (μ : Fin 4) (b : Bool), ζ μ = false →
      condStepSite (blockSite4D (Nf := Nf) z ζ) μ b =
        blockSite4D (Nf := Nf) z (Function.update ζ μ b) := fun ζ μ b hζ ↦ by
    cases b
    · have h1 : condStepSite (blockSite4D (Nf := Nf) z ζ) μ false =
          blockSite4D (Nf := Nf) z ζ := rfl
      rw [h1, ← hζ, Function.update_eq_self]
    · exact shiftSite4D_blockSite4D_false_cqsr z ζ hζ
  have hw1 : condStepSite (dblSite4D (Nf := Nf) z) 0 (η 0) =
      blockSite4D z ![η 0, false, false, false] := by
    rw [hw0, hcs_upd _ 0 (η 0) rfl]; congr 1; funext i; fin_cases i <;> simp
  have hw2 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, false, false, false]) 1 (η 1) =
      blockSite4D z ![η 0, η 1, false, false] := by
    rw [hcs_upd _ 1 (η 1) rfl]; congr 1; funext i; fin_cases i <;> simp
  have hw3 : condStepSite (blockSite4D (Nf := Nf) z ![η 0, η 1, false, false]) 2 (η 2) =
      blockSite4D z ![η 0, η 1, η 2, false] := by
    rw [hcs_upd _ 2 (η 2) rfl]; congr 1; funext i; fin_cases i <;> simp
  rw [hw1, hw2, hw3, hw0]
  have h1 := frobNorm_rep_sub_one_mul_le_cqsr F
    (condStepHol (covSmoothQuarterConfig F hNf V) (blockSite4D z (fun _ ↦ false)) 0 (η 0) *
      condStepHol (covSmoothQuarterConfig F hNf V)
        (blockSite4D z ![η 0, false, false, false]) 1 (η 1) *
      condStepHol (covSmoothQuarterConfig F hNf V)
        (blockSite4D z ![η 0, η 1, false, false]) 2 (η 2))
    (condStepHol (covSmoothQuarterConfig F hNf V)
      (blockSite4D z ![η 0, η 1, η 2, false]) 3 (η 3))
  have h2 := frobNorm_rep_sub_one_mul_le_cqsr F
    (condStepHol (covSmoothQuarterConfig F hNf V) (blockSite4D z (fun _ ↦ false)) 0 (η 0) *
      condStepHol (covSmoothQuarterConfig F hNf V)
        (blockSite4D z ![η 0, false, false, false]) 1 (η 1))
    (condStepHol (covSmoothQuarterConfig F hNf V)
      (blockSite4D z ![η 0, η 1, false, false]) 2 (η 2))
  have h3 := frobNorm_rep_sub_one_mul_le_cqsr F
    (condStepHol (covSmoothQuarterConfig F hNf V) (blockSite4D z (fun _ ↦ false)) 0 (η 0))
    (condStepHol (covSmoothQuarterConfig F hNf V)
      (blockSite4D z ![η 0, false, false, false]) 1 (η 1))
  have hb0 := hcond_step (fun _ ↦ false) 0 (η 0) rfl
  have hb1 := hcond_step ![η 0, false, false, false] 1 (η 1) rfl
  have hb2 := hcond_step ![η 0, η 1, false, false] 2 (η 2) rfl
  have hb3 := hcond_step ![η 0, η 1, η 2, false] 3 (η 3) rfl
  linarith

private lemma frobNorm_prod4_diff_le_cqsr
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (v0 v1 v2 v3 w0 w1 w2 w3 : G) :
    frobNorm (F.rep.ρ (v0 * v1 * v2⁻¹ * v3⁻¹) - F.rep.ρ (w0 * w1 * w2⁻¹ * w3⁻¹)) ≤
      frobNorm (F.rep.ρ (w0⁻¹ * v0) - 1) + frobNorm (F.rep.ρ (w1⁻¹ * v1) - 1) +
        frobNorm (F.rep.ρ (w2⁻¹ * v2) - 1) + frobNorm (F.rep.ρ (w3⁻¹ * v3) - 1) := by
  have hsub_eq : ∀ g h : G, frobNorm (F.rep.ρ g - F.rep.ρ h) = frobNorm (F.rep.ρ (h⁻¹ * g) - 1) :=
    fun g h ↦ by
      have heq : F.rep.ρ h⁻¹ * (F.rep.ρ g - F.rep.ρ h) = F.rep.ρ (h⁻¹ * g) - 1 := by
        rw [mul_sub, ← F.rep.ρ_mul, (rep_inv_eq_cqsr F h).2]
      rw [← frobNorm_rep_mul_left_cqsr F h⁻¹ (F.rep.ρ g - F.rep.ρ h), heq]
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
    rw [frobNorm_rep_mul_right_cqsr F _ b, frobNorm_rep_mul_left_cqsr F c _] at h1
    exact h1
  have hinv_diff : ∀ (v w : G),
      frobNorm (F.rep.ρ v⁻¹ - F.rep.ρ w⁻¹) = frobNorm (F.rep.ρ (w⁻¹ * v) - 1) := by
    intro v w
    rw [hsub_eq v⁻¹ w⁻¹, inv_inv]
    have hconj : w * v⁻¹ = w * (w⁻¹ * v)⁻¹ * w⁻¹ := by group
    rw [hconj, frobNorm_rep_sub_one_conj_cqsr F, frobNorm_rep_sub_one_inv_cqsr F]
  have h1 := hstep (v0 * v1 * v2⁻¹) v3⁻¹ (w0 * w1 * w2⁻¹) w3⁻¹
  have h2 := hstep (v0 * v1) v2⁻¹ (w0 * w1) w2⁻¹
  have h3 := hstep v0 v1 w0 w1
  rw [hsub_eq v0 w0, hsub_eq v1 w1] at h3
  rw [hinv_diff v2 w2] at h2
  rw [hinv_diff v3 w3] at h1
  linarith

set_option maxHeartbeats 1600000 in
-- one long theorem: the default budget of heartbeats ends inside its proof
/-- **`CQSR4` (`covSmoothQuarterNonTree_symanzikRect_relaxation_and_chart_nesting`):**
    1. **Full nonlinear non-Abelian group `16 * S_W → 8 * S_W` Symanzik `1 × 2` rectangle
       relaxation** on `U_nt = extendTreeOne (covSmoothQuarterNonTree F hNf V)` (zero global gauge
       fixing!): for every covariantly constant small-field `V` (`∀ x α μ ν, covCurvGrad = 0`),
       `|(12 * |Site4D Nf| * d - symanzikRectAction4D F.wilsonPlaq U_nt) -
         8 * ∑ p_c, D(V_{p_c})| ≤ 1600000 * |Plaquette4D Nc| * δ_V ^ (3 / 2 : ℝ)`;
    2. **Covariant shifted-chart nesting & local `Λᶜ` fine-cutoff saturation** around
       `covSmoothQuarterNonTree F hNf V`: for every cell `x` and fluctuation `ζ`
       (`∀ z ∈ cellShiftNbr x, ∀ j, ‖ζ (z, j)‖ < r_w / 8`, `120 * √(2 * δ_V) ≤ r_w`,
       `2 * δ_V + 64 * r_w ^ 2 ≤ δ_f`), `cellInChart F hNf r_w V W_ζ x` and
       `fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W_ζ) x = 1` identically! -/
theorem covSmoothQuarterNonTree_symanzikRect_relaxation_and_chart_nesting
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V : Link4D Nc → G} {δ_V δ_f r_w : ℝ} (hδ_nn : 0 ≤ δ_V) (hδf : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsep_sm : 120 * Real.sqrt (2 * δ_V) ≤ r_w)
    (hsat : 2 * δ_V + 64 * r_w ^ 2 ≤ δ_f)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (x : Site4D Nc) (α μ ν : Fin 4), covCurvGrad F V x α μ ν = 0)
    (x : Site4D Nc)
    (ζ : (Site4D Nc × CellNonTreeIdx) →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (hζx : ∀ z ∈ cellShiftNbr x, ∀ j : CellNonTreeIdx, ‖ζ (z, j)‖ < r_w / 8) :
    let U_nt := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    let W_ζ : NonTreeLink4D Nc Nf → G := fun w ↦
      covSmoothQuarterNonTree F hNf V w *
        (faithfulHomeomorph F).symm
          (expEucl (faithfulRange F) (isClosed_faithfulRange F)
            (ζ ((nonTreeCellEquiv hNf).symm w)))
    |(12 * (Fintype.card (Site4D Nf) : ℝ) * (d : ℝ) - symanzikRectAction4D F.wilsonPlaq U_nt) -
      8 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
      1600000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) ∧
    cellInChart F hNf r_w V W_ζ x ∧
    fineCellSmallCutoff hNf F.wilsonPlaq δ_f (extendTreeOne W_ζ) x = 1 := by
  dsimp only
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hspec := faithfulChartExtRadius_spec F
  have hrw_10 : r_w ≤ 1 / 10 := hrw_le.trans (hspec.2.1.trans (haarChartRadius_le_tenth H hCl))
  have hrt_nn : 0 ≤ Real.sqrt (2 * δ_V) := Real.sqrt_nonneg _
  have hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F := by linarith
  have hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10 := by linarith
  let U_bg : Link4D Nf → G := extendTreeOne (coarseBlockBg hNf V)
  let U_cov : Link4D Nf → G := covSmoothQuarterConfig F hNf V
  let U_nt : Link4D Nf → G := extendTreeOne (covSmoothQuarterNonTree F hNf V)
  let g_tr : Site4D Nf → G := intraBlockTreeGauge hNf U_cov
  let W_ζ : NonTreeLink4D Nc Nf → G := fun w ↦
    covSmoothQuarterNonTree F hNf V w *
      (faithfulHomeomorph F).symm (expEucl H hCl (ζ ((nonTreeCellEquiv hNf).symm w)))
  -- Part 1: Nonlinear `16 * S_W → 8 * S_W + O(δ_V^{3/2})` Symanzik `1 × 2` rectangle relaxation.
  have hrect_part :
      |(12 * (Fintype.card (Site4D Nf) : ℝ) * (d : ℝ) - symanzikRectAction4D F.wilsonPlaq U_nt) -
        8 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))| ≤
        1600000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) := by
    have hrect_nt_eq : symanzikRectAction4D F.wilsonPlaq U_nt =
        symanzikRectAction4D F.wilsonPlaq U_cov := by
      unfold symanzikRectAction4D
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ν _ ↦ ?_
      dsimp only [U_nt]
      rw [extendTreeOne_covSmoothQuarterNonTree_eq_gaugeTransform_cqsr F hNf V]
      have hconj : rect1x2Holonomy4D (gaugeTransform4D g_tr U_cov) y μ ν =
          g_tr y * rect1x2Holonomy4D U_cov y μ ν * (g_tr y)⁻¹ :=
        Aperanton.CoupledSchurExitAndDressedHeatBath4D.rect1x2Holonomy4D_gaugeTransform_conj
          g_tr U_cov y μ ν
      rw [hconj, wilsonPlaq_conj_cqsr F]
    rw [hrect_nt_eq]
    -- Per-rectangle approximation: for `μ < ν`, `|D(rect(blockSite x η, μ, ν)) - (1/4) D(V_p)|`.
    set M : ℝ := 2 * Real.sqrt (2 * δ_V)
    have hM_nn : 0 ≤ M := by positivity
    have hM_sq : M ^ 2 = 8 * δ_V := by
      dsimp only [M]; have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * δ_V); nlinarith
    have hshift_M : ∀ (z : Site4D Nc) (ζ0 : Fin 4 → Bool) (α : Fin 4),
        ‖smoothQuarterLinShift (coarseCurvVec F V) z ζ0 α‖ ≤ M := fun z ζ0 α ↦ by
      have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
        cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
      have hcurv_M : ∀ β : Fin 4, β ≠ α → ‖coarseCurvVec F V z α β‖ ≤ M := fun β hne ↦ by
        have hfn_M : ∀ (a b : Fin 4) (h : a < b),
            ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)))‖ ≤ M :=
          fun a b h ↦ by
            have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
              (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩))
            rw [hs1] at hid
            have hD := hV (z, ⟨(a, b), h⟩)
            have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ≤
                Real.sqrt (2 * δ_V) := by
              have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(a, b), h⟩)) - 1) ^ 2 ≤
                  2 * δ_V := by linarith
              have hrt := Real.sqrt_le_sqrt hsq
              rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
            exact (logVec_spec_of_frobNorm_lt_half_cqsr F (by linarith)).1.trans
              (by dsimp only [M]; linarith)
        unfold coarseCurvVec
        rcases lt_or_gt_of_ne hne.symm with h1 | h2
        · simp only [h1, ↓reduceDIte]; exact hfn_M α β h1
        · have hnot : ¬ α < β := not_lt.mpr h2.le
          simp only [hnot, h2, ↓reduceDIte, norm_neg]; exact hfn_M β α h2
      unfold smoothQuarterLinShift
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
      have hdiag0 : coarseCurvVec F V z α α = 0 := by unfold coarseCurvVec; simp
      rw [hdiag0, smul_zero, zero_add]
      refine (norm_sum_le _ _).trans ?_
      calc (∑ β ∈ Finset.univ.erase α, ‖quarterCoeff (ζ0 α) (ζ0 β) • coarseCurvVec F V z α β‖)
          ≤ ∑ _β ∈ Finset.univ.erase α, ((1 / 4 : ℝ) * M) := by
            refine Finset.sum_le_sum fun β hβ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hqc_le _ _) (hcurv_M β (Finset.mem_erase.mp hβ).1) (norm_nonneg _)
              (by norm_num)
        _ = (3 / 4 : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ α),
              Finset.card_univ, Fintype.card_fin]; norm_num; ring
        _ ≤ M := by dsimp only [M]; linarith
    have hrect_lt : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hlt : μ < ν),
        |((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν)) -
          (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)))| ≤
          40000 * δ_V ^ (3 / 2 : ℝ) := by
      intro z η μ ν hlt
      have hsr := (rect1x2Holonomy4D_eq_conj_plaq_mul_plaq U_cov (blockSite4D z η) μ ν).1 hlt
      set P₂ := plaquetteHolonomy4D U_cov (blockSite4D z η, ⟨(μ, ν), hlt⟩)
      set P₁ := plaquetteHolonomy4D U_cov (shiftSite4D (blockSite4D z η) μ, ⟨(μ, ν), hlt⟩)
      set L := U_cov (blockSite4D z η, μ)
      set X_p := coarseCurvMat F V z μ ν
      -- Bound `P₂`: `frobNorm (ρ P₂ - 1 - (1/4) X_p) ≤ 400 δ_V`.
      have hP₂_err : frobNorm (F.rep.ρ P₂ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 400 * δ_V := by
        have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10 hV z η
          hlt
        simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
          zero_add] at h
        exact h
      -- Bound `L * P₁ * L⁻¹`: `frobNorm (ρ (L * P₁ * L⁻¹) - 1 - (1/4) X_p) ≤ 408 δ_V`.
      set E0 := (faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z η μ))
      have hE0_fn : frobNorm (F.rep.ρ E0 - 1) ≤ 2 * M := by
        set v := smoothQuarterLinShift (coarseCurvVec F V) z η μ
        have hv_10 : ‖v‖ ≤ 1 / 10 := (hshift_M z η μ).trans (by dsimp only [M]; linarith)
        have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
          rw [norm_zero]; norm_num
        have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
        rw [sub_zero, expEucl_zero_mat H hCl] at hlip
        have hrep : F.rep.ρ E0 = ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
          have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hrep]
        exact hlip.trans (by linarith [hshift_M z η μ])
      have hXp_M : frobNorm X_p ≤ M := by
        dsimp only [X_p, coarseCurvMat]
        rw [frobNorm_chartToLie]
        unfold coarseCurvVec
        simp only [hlt, ↓reduceDIte]
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩))
        rw [hs1] at hid
        have hD := hV (z, ⟨(μ, ν), hlt⟩)
        have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)) - 1) ≤
            Real.sqrt (2 * δ_V) := by
          have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
              2 * δ_V := by linarith
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
        exact (logVec_spec_of_frobNorm_lt_half_cqsr F (by linarith)).1.trans
          (by dsimp only [M]; linarith)
      have hconj_E0 : ∀ B : Matrix (Fin d) (Fin d) ℂ,
          frobNorm (F.rep.ρ E0 * B * F.rep.ρ E0⁻¹ - B) ≤ 4 * M * frobNorm B := fun B ↦ by
        have hinv_fn : frobNorm (F.rep.ρ E0⁻¹ - 1) ≤ 2 * M := by
          rw [frobNorm_rep_sub_one_inv_cqsr F]; exact hE0_fn
        have htri : F.rep.ρ E0 * B * F.rep.ρ E0⁻¹ - B =
            (F.rep.ρ E0 - 1) * (B * F.rep.ρ E0⁻¹) + B * (F.rep.ρ E0⁻¹ - 1) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
        rw [htri]
        have h1 := frobNorm_add_le ((F.rep.ρ E0 - 1) * (B * F.rep.ρ E0⁻¹)) (B * (F.rep.ρ E0⁻¹ - 1))
        have h2 := (frobNorm_mul_le (F.rep.ρ E0 - 1) (B * F.rep.ρ E0⁻¹)).trans_eq
          (by rw [frobNorm_rep_mul_right_cqsr F B E0⁻¹])
        have h3 := frobNorm_mul_le B (F.rep.ρ E0⁻¹ - 1)
        have hB0 := frobNorm_nonneg B
        nlinarith [hE0_fn, hinv_fn]
      have hP₁_conj_err :
          frobNorm (F.rep.ρ (L * P₁ * L⁻¹) - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 408 * δ_V := by
        have hL_eq : L = E0 * (if η μ then V (z, μ) else 1) := by
          dsimp only [L, U_cov, covSmoothQuarterConfig, E0]
          have hinv_zη : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η) = (z, η) :=
            (blockSiteEquiv hNf).symm_apply_apply (z, η)
          rw [hinv_zη, extendTreeOne_coarseBlockBg_apply_cqsr]
        cases hημ : η μ
        · have hL1 : L = E0 := by rw [hL_eq, hημ]; simp
          have hP₁_sh : P₁ = plaquetteHolonomy4D U_cov
              (blockSite4D z (Function.update η μ true), ⟨(μ, ν), hlt⟩) := by
            dsimp only [P₁]; rw [shiftSite4D_blockSite4D_false_cqsr z η hημ]
          have hP₁_e : frobNorm (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 400 * δ_V := by
            rw [hP₁_sh]
            have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10
              hV z (Function.update η μ true) hlt
            simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
              zero_add] at h
            exact h
          rw [hL1, F.rep.ρ_mul, F.rep.ρ_mul]
          have hsplit : F.rep.ρ E0 * F.rep.ρ P₁ * F.rep.ρ E0⁻¹ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p =
              F.rep.ρ E0 * (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ +
              (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ -
                ((1 / 4 : ℝ) : ℂ) • X_p) := by
            rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
              (rep_inv_eq_cqsr F E0).1]
            abel
          rw [hsplit]
          have h1 := frobNorm_add_le
            (F.rep.ρ E0 * (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹)
            (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ - ((1 / 4 : ℝ) : ℂ) • X_p)
          rw [frobNorm_rep_conj_cqsr F E0] at h1
          have h2 := hconj_E0 (((1 / 4 : ℝ) : ℂ) • X_p)
          have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = (1 / 4 : ℝ) * frobNorm X_p := by
            change frobNorm ((1 / 4 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
          rw [hsm] at h2
          nlinarith [hP₁_e, hXp_M, hM_sq]
        · have hL1 : L = E0 * V (z, μ) := by rw [hL_eq, hημ]; simp
          have hP₁_sh : P₁ = plaquetteHolonomy4D U_cov
              (blockSite4D (shiftSite4D z μ) (Function.update η μ false), ⟨(μ, ν), hlt⟩) := by
            dsimp only [P₁]; rw [shiftSite4D_blockSite4D_true_cqsr hNf z η hημ]
          have hP₁_e : frobNorm (F.rep.ρ P₁ - 1 -
              ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V (shiftSite4D z μ) μ ν) ≤ 400 * δ_V := by
            rw [hP₁_sh]
            have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10
              hV (shiftSite4D z μ) (Function.update η μ false) hlt
            simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
              zero_add] at h
            exact h
          have htrans : F.rep.ρ (V (z, μ)) * coarseCurvMat F V (shiftSite4D z μ) μ ν *
              F.rep.ρ (V (z, μ))⁻¹ = X_p := by
            have h0 := hcov_const z μ μ ν
            unfold covCurvGrad at h0
            exact sub_eq_zero.mp h0
          have hVP₁ : frobNorm (F.rep.ρ (V (z, μ) * P₁ * (V (z, μ))⁻¹) - 1 -
              ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 400 * δ_V := by
            have heq : F.rep.ρ (V (z, μ) * P₁ * (V (z, μ))⁻¹) - 1 - ((1 / 4 : ℝ) : ℂ) • X_p =
                F.rep.ρ (V (z, μ)) *
                  (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V (shiftSite4D z μ) μ ν) *
                  F.rep.ρ (V (z, μ))⁻¹ := by
              rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.sub_mul, Matrix.mul_one, (rep_inv_eq_cqsr F (V (z, μ))).1,
                Matrix.mul_smul, Matrix.smul_mul, htrans]
            rw [heq, frobNorm_rep_conj_cqsr F (V (z, μ))]
            exact hP₁_e
          have hL_rew : L * P₁ * L⁻¹ = E0 * (V (z, μ) * P₁ * (V (z, μ))⁻¹) * E0⁻¹ := by
            rw [hL1]; group
          rw [hL_rew, F.rep.ρ_mul, F.rep.ρ_mul]
          set Q₁ := V (z, μ) * P₁ * (V (z, μ))⁻¹
          have hsplit : F.rep.ρ E0 * F.rep.ρ Q₁ * F.rep.ρ E0⁻¹ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p =
              F.rep.ρ E0 * (F.rep.ρ Q₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ +
              (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ -
                ((1 / 4 : ℝ) : ℂ) • X_p) := by
            rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
              (rep_inv_eq_cqsr F E0).1]
            abel
          rw [hsplit]
          have h1 := frobNorm_add_le
            (F.rep.ρ E0 * (F.rep.ρ Q₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹)
            (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ - ((1 / 4 : ℝ) : ℂ) • X_p)
          rw [frobNorm_rep_conj_cqsr F E0] at h1
          have h2 := hconj_E0 (((1 / 4 : ℝ) : ℂ) • X_p)
          have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = (1 / 4 : ℝ) * frobNorm X_p := by
            change frobNorm ((1 / 4 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
          rw [hsm] at h2
          nlinarith [hVP₁, hXp_M, hM_sq]
      -- Multiply `(L * P₁ * L⁻¹) * P₂` via `frobNorm_mul_linear_approx_cqsr`.
      have h400_le_M : 408 * δ_V ≤ M := by
        have hM_le : M ≤ 1 / 60 := by dsimp only [M]; linarith
        nlinarith [hM_sq, hM_le]
      have hsm4 : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) ≤ (1 / 4 : ℝ) * M := by
        have h : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = (1 / 4 : ℝ) * frobNorm X_p := by
          change frobNorm ((1 / 4 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
        rw [h]; linarith
      have hU1_bd : frobNorm (F.rep.ρ (L * P₁ * L⁻¹) - 1) ≤ 2 * M := by
        have h : F.rep.ρ (L * P₁ * L⁻¹) - 1 =
            (F.rep.ρ (L * P₁ * L⁻¹) - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) + ((1 / 4 : ℝ) : ℂ) • X_p := by
          abel
        rw [h]; exact (frobNorm_add_le _ _).trans (by dsimp only [M]; linarith)
      have hU2_bd : frobNorm (F.rep.ρ P₂ - 1) ≤ 2 * M := by
        have h : F.rep.ρ P₂ - 1 =
            (F.rep.ρ P₂ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) + ((1 / 4 : ℝ) : ℂ) • X_p := by abel
        rw [h]; exact (frobNorm_add_le _ _).trans (by dsimp only [M]; linarith)
      have hrect_err : frobNorm (F.rep.ρ (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν) - 1 -
          ((1 / 2 : ℝ) : ℂ) • X_p) ≤ 840 * δ_V := by
        rw [hsr, F.rep.ρ_mul]
        have hm := frobNorm_mul_linear_approx_cqsr hU1_bd hU2_bd hP₁_conj_err hP₂_err
        have hhalf : ((1 / 4 : ℝ) : ℂ) • X_p + ((1 / 4 : ℝ) : ℂ) • X_p =
            ((1 / 2 : ℝ) : ℂ) • X_p := by
          rw [← add_smul]; congr 1; norm_num
        rw [hhalf] at hm
        nlinarith [hM_sq]
      -- Convert to Wilson deficit bound.
      set A := F.rep.ρ (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν) - 1
      set B := ((1 / 2 : ℝ) : ℂ) • X_p
      have hB_norm : frobNorm B = (1 / 2 : ℝ) * frobNorm X_p := by
        dsimp only [B]; change frobNorm ((1 / 2 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
      have hsq_d := frobNorm_sq_diff_le_cqsr A B
      have hB_sq : frobNorm B ^ 2 = (1 / 4 : ℝ) * frobNorm X_p ^ 2 := by rw [hB_norm]; ring
      have hid_r := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν)
      have hid_V := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩))
      rw [hs1] at hid_r hid_V
      have hfnV : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (z, ⟨(μ, ν), hlt⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      have hsp := logVec_spec_of_frobNorm_lt_half_cqsr F
        (g := plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)) (by linarith)
      have hXp_exp : F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)) = NormedSpace.exp X_p := by
        dsimp only [X_p, coarseCurvMat]; unfold coarseCurvVec; simp only [hlt, ↓reduceDIte]
        exact (congrArg (fun u : H ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) hsp.2.2).symm
      have hXp_skew : X_pᴴ = -X_p := (chartToLie H hCl (coarseCurvVec F V z μ ν)).2.1
      have htay := skew_exp_frobNorm_sq_taylor_cqsr hXp_skew
      rw [← hXp_exp] at htay
      have htay_lr := abs_le.mp htay
      have hXp_10 : frobNorm X_p ≤ 1 / 10 := hXp_M.trans (by dsimp only [M]; linarith)
      have hXp4_le : frobNorm X_p ^ 4 ≤ (1 / 100 : ℝ) * frobNorm X_p ^ 2 := by
        have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) hXp_10 2
        have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (frobNorm X_p))
        nlinarith
      have hXp2_bd : (2 / 5 : ℝ) * frobNorm X_p ^ 2 ≤ δ_V := by linarith [hV (z, ⟨(μ, ν), hlt⟩)]
      have hXp4_δ2 : (1 / 8 : ℝ) * ((7 / 12 : ℝ) * frobNorm X_p ^ 4) ≤ 2 * δ_V ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hXp2_bd 2
        have h4_nn : 0 ≤ frobNorm X_p ^ 4 := by positivity
        nlinarith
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
      have hsq_bd : |frobNorm A ^ 2 - frobNorm B ^ 2| ≤
          840 * δ_V * (2 * Real.sqrt (2 * δ_V) + 840 * δ_V) := by
        have h1 : frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) ≤
            840 * δ_V * (2 * Real.sqrt (2 * δ_V) + 840 * δ_V) :=
          mul_le_mul hrect_err (by rw [hB_norm]; dsimp only [M] at hXp_M; linarith)
            (by linarith [frobNorm_nonneg B, frobNorm_nonneg (A - B)]) (by positivity)
        exact hsq_d.trans h1
      have hsq_lr := abs_le.mp hsq_bd
      rw [hid_r, hid_V, hpow32]
      have hfin_est : (1 / 2 : ℝ) * (840 * δ_V * (2 * Real.sqrt (2 * δ_V) + 840 * δ_V)) +
          2 * δ_V ^ 2 ≤ 40000 * (δ_V * Real.sqrt δ_V) := by
        have hs_le : 2 * Real.sqrt (2 * δ_V) + 840 * δ_V ≤ 12 * Real.sqrt δ_V := by linarith
        nlinarith [mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Same bound for `ν < μ` using `rect1x2Holonomy4D_eq_conj_plaq_mul_plaq.2` (`g⁻¹` invariance).
    have hrect_gt : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hgt : ν < μ),
        |((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν)) -
          (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)))| ≤
          40000 * δ_V ^ (3 / 2 : ℝ) := by
      intro z η μ ν hgt
      -- Notice `rect1x2Holonomy4D U y μ ν` for `ν < μ` is `(P₂ * (L * P₁ * L⁻¹))⁻¹`,
      -- whose `F.wilsonPlaq` equals `F.wilsonPlaq (P₂ * (L * P₁ * L⁻¹))` and matches `hrect_lt`
      -- with the exact same `P₁, P₂` bounds!
      have hsr := (rect1x2Holonomy4D_eq_conj_plaq_mul_plaq U_cov (blockSite4D z η) μ ν).2 hgt
      set P₂ := plaquetteHolonomy4D U_cov (blockSite4D z η, ⟨(ν, μ), hgt⟩)
      set P₁ := plaquetteHolonomy4D U_cov (shiftSite4D (blockSite4D z η) μ, ⟨(ν, μ), hgt⟩)
      set L := U_cov (blockSite4D z η, μ)
      set X_p := coarseCurvMat F V z ν μ
      have hinv_eq : rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν = (P₂ * (L * P₁ * L⁻¹))⁻¹ := by
        rw [hsr]; group
      have hwp_inv : F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν) =
          F.wilsonPlaq (P₂ * (L * P₁ * L⁻¹)) := by
        rw [hinv_eq]
        unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
        rw [← rep_conjTranspose_eq_inv_cqsr F, Matrix.trace_conjTranspose, Complex.star_def,
          Complex.conj_re]
      rw [hwp_inv]
      have hP₂_err : frobNorm (F.rep.ρ P₂ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 400 * δ_V := by
        have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10 hV z η
          hgt
        simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
          zero_add] at h
        exact h
      set E0 := (faithfulHomeomorph F).symm
        (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) z η μ))
      have hE0_fn : frobNorm (F.rep.ρ E0 - 1) ≤ 2 * M := by
        set v := smoothQuarterLinShift (coarseCurvVec F V) z η μ
        have hv_10 : ‖v‖ ≤ 1 / 10 := (hshift_M z η μ).trans (by dsimp only [M]; linarith)
        have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
          rw [norm_zero]; norm_num
        have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
        rw [sub_zero, expEucl_zero_mat H hCl] at hlip
        have hrep : F.rep.ρ E0 = ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
          have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hrep]; exact hlip.trans (by linarith [hshift_M z η μ])
      have hXp_M : frobNorm X_p ≤ M := by
        dsimp only [X_p, coarseCurvMat]; rw [frobNorm_chartToLie]; unfold coarseCurvVec
        simp only [hgt, ↓reduceDIte]
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩))
        rw [hs1] at hid
        have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)) - 1) ≤
            Real.sqrt (2 * δ_V) := by
          have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)) - 1) ^ 2 ≤
              2 * δ_V := by linarith [hV (z, ⟨(ν, μ), hgt⟩)]
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
        exact (logVec_spec_of_frobNorm_lt_half_cqsr F (by linarith)).1.trans
          (by dsimp only [M]; linarith)
      have hconj_E0 : ∀ B : Matrix (Fin d) (Fin d) ℂ,
          frobNorm (F.rep.ρ E0 * B * F.rep.ρ E0⁻¹ - B) ≤ 4 * M * frobNorm B := fun B ↦ by
        have hinv_fn : frobNorm (F.rep.ρ E0⁻¹ - 1) ≤ 2 * M := by
          rw [frobNorm_rep_sub_one_inv_cqsr F]; exact hE0_fn
        have htri : F.rep.ρ E0 * B * F.rep.ρ E0⁻¹ - B =
            (F.rep.ρ E0 - 1) * (B * F.rep.ρ E0⁻¹) + B * (F.rep.ρ E0⁻¹ - 1) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
        rw [htri]
        have h1 := frobNorm_add_le ((F.rep.ρ E0 - 1) * (B * F.rep.ρ E0⁻¹)) (B * (F.rep.ρ E0⁻¹ - 1))
        have h2 := (frobNorm_mul_le (F.rep.ρ E0 - 1) (B * F.rep.ρ E0⁻¹)).trans_eq
          (by rw [frobNorm_rep_mul_right_cqsr F B E0⁻¹])
        have h3 := frobNorm_mul_le B (F.rep.ρ E0⁻¹ - 1)
        have hB0 := frobNorm_nonneg B
        nlinarith [hE0_fn, hinv_fn]
      have hP₁_conj_err :
          frobNorm (F.rep.ρ (L * P₁ * L⁻¹) - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 408 * δ_V := by
        have hL_eq : L = E0 * (if η μ then V (z, μ) else 1) := by
          dsimp only [L, U_cov, covSmoothQuarterConfig, E0]
          have hinv_zη : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z η) = (z, η) :=
            (blockSiteEquiv hNf).symm_apply_apply (z, η)
          rw [hinv_zη, extendTreeOne_coarseBlockBg_apply_cqsr]
        cases hημ : η μ
        · have hL1 : L = E0 := by rw [hL_eq, hημ]; simp
          have hP₁_sh : P₁ = plaquetteHolonomy4D U_cov
              (blockSite4D z (Function.update η μ true), ⟨(ν, μ), hgt⟩) := by
            dsimp only [P₁]; rw [shiftSite4D_blockSite4D_false_cqsr z η hημ]
          have hP₁_e : frobNorm (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 400 * δ_V := by
            rw [hP₁_sh]
            have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10
              hV z (Function.update η μ true) hgt
            simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
              zero_add] at h
            exact h
          rw [hL1, F.rep.ρ_mul, F.rep.ρ_mul]
          have hsplit : F.rep.ρ E0 * F.rep.ρ P₁ * F.rep.ρ E0⁻¹ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p =
              F.rep.ρ E0 * (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ +
              (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ -
                ((1 / 4 : ℝ) : ℂ) • X_p) := by
            rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
              (rep_inv_eq_cqsr F E0).1]
            abel
          rw [hsplit]
          have h1 := frobNorm_add_le
            (F.rep.ρ E0 * (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹)
            (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ - ((1 / 4 : ℝ) : ℂ) • X_p)
          rw [frobNorm_rep_conj_cqsr F E0] at h1
          have h2 := hconj_E0 (((1 / 4 : ℝ) : ℂ) • X_p)
          have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = (1 / 4 : ℝ) * frobNorm X_p := by
            change frobNorm ((1 / 4 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
          rw [hsm] at h2
          nlinarith [hP₁_e, hXp_M, hM_sq]
        · have hL1 : L = E0 * V (z, μ) := by rw [hL_eq, hημ]; simp
          have hP₁_sh : P₁ = plaquetteHolonomy4D U_cov
              (blockSite4D (shiftSite4D z μ) (Function.update η μ false), ⟨(ν, μ), hgt⟩) := by
            dsimp only [P₁]; rw [shiftSite4D_blockSite4D_true_cqsr hNf z η hημ]
          have hP₁_e : frobNorm (F.rep.ρ P₁ - 1 -
              ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V (shiftSite4D z μ) ν μ) ≤ 400 * δ_V := by
            rw [hP₁_sh]
            have h := covSmoothQuarterConfig_plaquette_nonlinear_approx F hNf hδ_nn hrad hδ_10
              hV (shiftSite4D z μ) (Function.update η μ false) hgt
            simp only [hcov_const, frobNorm_zero, Finset.sum_const_zero, add_zero, mul_zero,
              zero_add] at h
            exact h
          have htrans : F.rep.ρ (V (z, μ)) * coarseCurvMat F V (shiftSite4D z μ) ν μ *
              F.rep.ρ (V (z, μ))⁻¹ = X_p := by
            have h0 := hcov_const z μ ν μ
            unfold covCurvGrad at h0
            exact sub_eq_zero.mp h0
          have hVP₁ : frobNorm (F.rep.ρ (V (z, μ) * P₁ * (V (z, μ))⁻¹) - 1 -
              ((1 / 4 : ℝ) : ℂ) • X_p) ≤ 400 * δ_V := by
            have heq : F.rep.ρ (V (z, μ) * P₁ * (V (z, μ))⁻¹) - 1 - ((1 / 4 : ℝ) : ℂ) • X_p =
                F.rep.ρ (V (z, μ)) *
                  (F.rep.ρ P₁ - 1 - ((1 / 4 : ℝ) : ℂ) • coarseCurvMat F V (shiftSite4D z μ) ν μ) *
                  F.rep.ρ (V (z, μ))⁻¹ := by
              rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.sub_mul, Matrix.mul_one, (rep_inv_eq_cqsr F (V (z, μ))).1,
                Matrix.mul_smul, Matrix.smul_mul, htrans]
            rw [heq, frobNorm_rep_conj_cqsr F (V (z, μ))]
            exact hP₁_e
          have hL_rew : L * P₁ * L⁻¹ = E0 * (V (z, μ) * P₁ * (V (z, μ))⁻¹) * E0⁻¹ := by
            rw [hL1]; group
          rw [hL_rew, F.rep.ρ_mul, F.rep.ρ_mul]
          set Q₁ := V (z, μ) * P₁ * (V (z, μ))⁻¹
          have hsplit : F.rep.ρ E0 * F.rep.ρ Q₁ * F.rep.ρ E0⁻¹ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p =
              F.rep.ρ E0 * (F.rep.ρ Q₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ +
              (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ -
                ((1 / 4 : ℝ) : ℂ) • X_p) := by
            rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
              (rep_inv_eq_cqsr F E0).1]
            abel
          rw [hsplit]
          have h1 := frobNorm_add_le
            (F.rep.ρ E0 * (F.rep.ρ Q₁ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹)
            (F.rep.ρ E0 * (((1 / 4 : ℝ) : ℂ) • X_p) * F.rep.ρ E0⁻¹ - ((1 / 4 : ℝ) : ℂ) • X_p)
          rw [frobNorm_rep_conj_cqsr F E0] at h1
          have h2 := hconj_E0 (((1 / 4 : ℝ) : ℂ) • X_p)
          have hsm : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = (1 / 4 : ℝ) * frobNorm X_p := by
            change frobNorm ((1 / 4 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
          rw [hsm] at h2
          nlinarith [hVP₁, hXp_M, hM_sq]
      have h400_le_M : 408 * δ_V ≤ M := by
        have hM_le : M ≤ 1 / 60 := by dsimp only [M]; linarith
        nlinarith [hM_sq, hM_le]
      have hsm4 : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) ≤ (1 / 4 : ℝ) * M := by
        have h : frobNorm (((1 / 4 : ℝ) : ℂ) • X_p) = (1 / 4 : ℝ) * frobNorm X_p := by
          change frobNorm ((1 / 4 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
        rw [h]; linarith
      have hU1_bd : frobNorm (F.rep.ρ (L * P₁ * L⁻¹) - 1) ≤ 2 * M := by
        have h : F.rep.ρ (L * P₁ * L⁻¹) - 1 =
            (F.rep.ρ (L * P₁ * L⁻¹) - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) + ((1 / 4 : ℝ) : ℂ) • X_p := by
          abel
        rw [h]; exact (frobNorm_add_le _ _).trans (by dsimp only [M]; linarith)
      have hU2_bd : frobNorm (F.rep.ρ P₂ - 1) ≤ 2 * M := by
        have h : F.rep.ρ P₂ - 1 =
            (F.rep.ρ P₂ - 1 - ((1 / 4 : ℝ) : ℂ) • X_p) + ((1 / 4 : ℝ) : ℂ) • X_p := by abel
        rw [h]; exact (frobNorm_add_le _ _).trans (by dsimp only [M]; linarith)
      have hrect_err : frobNorm (F.rep.ρ (P₂ * (L * P₁ * L⁻¹)) - 1 -
          ((1 / 2 : ℝ) : ℂ) • X_p) ≤ 840 * δ_V := by
        rw [F.rep.ρ_mul]
        have hm := frobNorm_mul_linear_approx_cqsr hU2_bd hU1_bd hP₂_err hP₁_conj_err
        have hhalf : ((1 / 4 : ℝ) : ℂ) • X_p + ((1 / 4 : ℝ) : ℂ) • X_p =
            ((1 / 2 : ℝ) : ℂ) • X_p := by
          rw [← add_smul]; congr 1; norm_num
        rw [hhalf] at hm
        nlinarith [hM_sq]
      set A := F.rep.ρ (P₂ * (L * P₁ * L⁻¹)) - 1
      set B := ((1 / 2 : ℝ) : ℂ) • X_p
      have hB_norm : frobNorm B = (1 / 2 : ℝ) * frobNorm X_p := by
        dsimp only [B]; change frobNorm ((1 / 2 : ℝ) • X_p) = _; rw [frobNorm_smul]; norm_num
      have hsq_d := frobNorm_sq_diff_le_cqsr A B
      have hB_sq : frobNorm B ^ 2 = (1 / 4 : ℝ) * frobNorm X_p ^ 2 := by rw [hB_norm]; ring
      have hid_r := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (P₂ * (L * P₁ * L⁻¹))
      have hid_V := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩))
      rw [hs1] at hid_r hid_V
      have hfnV : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)) - 1) ≤
          Real.sqrt (2 * δ_V) := by
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (z, ⟨(ν, μ), hgt⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
      have hsp := logVec_spec_of_frobNorm_lt_half_cqsr F
        (g := plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)) (by linarith)
      have hXp_exp : F.rep.ρ (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)) = NormedSpace.exp X_p := by
        dsimp only [X_p, coarseCurvMat]; unfold coarseCurvVec; simp only [hgt, ↓reduceDIte]
        exact (congrArg (fun u : H ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) hsp.2.2).symm
      have hXp_skew : X_pᴴ = -X_p := (chartToLie H hCl (coarseCurvVec F V z ν μ)).2.1
      have htay := skew_exp_frobNorm_sq_taylor_cqsr hXp_skew
      rw [← hXp_exp] at htay
      have htay_lr := abs_le.mp htay
      have hXp_10 : frobNorm X_p ≤ 1 / 10 := hXp_M.trans (by dsimp only [M]; linarith)
      have hXp4_le : frobNorm X_p ^ 4 ≤ (1 / 100 : ℝ) * frobNorm X_p ^ 2 := by
        have h2 := pow_le_pow_left₀ (frobNorm_nonneg _) hXp_10 2
        have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (frobNorm X_p))
        nlinarith
      have hXp2_bd : (2 / 5 : ℝ) * frobNorm X_p ^ 2 ≤ δ_V := by linarith [hV (z, ⟨(ν, μ), hgt⟩)]
      have hXp4_δ2 : (1 / 8 : ℝ) * ((7 / 12 : ℝ) * frobNorm X_p ^ 4) ≤ 2 * δ_V ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hXp2_bd 2
        have h4_nn : 0 ≤ frobNorm X_p ^ 4 := by positivity
        nlinarith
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
      have hsq_bd : |frobNorm A ^ 2 - frobNorm B ^ 2| ≤
          840 * δ_V * (2 * Real.sqrt (2 * δ_V) + 840 * δ_V) := by
        have h1 : frobNorm (A - B) * (2 * frobNorm B + frobNorm (A - B)) ≤
            840 * δ_V * (2 * Real.sqrt (2 * δ_V) + 840 * δ_V) :=
          mul_le_mul hrect_err (by rw [hB_norm]; dsimp only [M] at hXp_M; linarith)
            (by linarith [frobNorm_nonneg B, frobNorm_nonneg (A - B)]) (by positivity)
        exact hsq_d.trans h1
      have hsq_lr := abs_le.mp hsq_bd
      rw [hid_r, hid_V, hpow32]
      have hfin_est : (1 / 2 : ℝ) * (840 * δ_V * (2 * Real.sqrt (2 * δ_V) + 840 * δ_V)) +
          2 * δ_V ^ 2 ≤ 40000 * (δ_V * Real.sqrt δ_V) := by
        have hs_le : 2 * Real.sqrt (2 * δ_V) + 840 * δ_V ≤ 12 * Real.sqrt δ_V := by linarith
        nlinarith [mul_nonneg hδ_nn (Real.sqrt_nonneg δ_V)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Sum over all fine sites and ordered pairs `(μ, ν)` (`μ ≠ ν`), totaling `32 * |Plaq_c|`.
    have hrect_def :
        12 * (Fintype.card (Site4D Nf) : ℝ) * (d : ℝ) - symanzikRectAction4D F.wilsonPlaq U_cov =
        ∑ z : Site4D Nc, ∑ η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν)) := by
      unfold symanzikRectAction4D
      have hcard : 12 * (Fintype.card (Site4D Nf) : ℝ) * (d : ℝ) =
          ∑ _y : Site4D Nf, ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ, (d : ℝ) := by
        have hinner : ∀ μ : Fin 4, (∑ _ν ∈ Finset.univ.erase μ, (d : ℝ)) = 3 * (d : ℝ) := fun μ ↦ by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
            Fintype.card_fin]; norm_num
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
        norm_num; ring
      rw [hcard, ← Finset.sum_sub_distrib]
      have hsub : ∀ y : Site4D Nf,
          (∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ, (d : ℝ)) -
            (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
              F.wilsonPlaq (rect1x2Holonomy4D U_cov y μ ν)) =
          ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U_cov y μ ν)) := fun y ↦ by
        simp_rw [← Finset.sum_sub_distrib]
      simp_rw [hsub]
      rw [← (blockSiteEquiv hNf).sum_comp, Fintype.sum_prod_type]
      rfl
    have h8_sum :
        8 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) =
        ∑ z : Site4D Nc, ∑ η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (if hlt : μ < ν then
              (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)))
            else if hgt : ν < μ then
              (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)))
            else 0) := by
      unfold Plaquette4D
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hpair : ∀ g : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ,
          (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
            (if hlt : μ < ν then g ⟨(μ, ν), hlt⟩
             else if hgt : ν < μ then g ⟨(ν, μ), hgt⟩ else 0)) =
          2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq := fun g ↦ by
        let G : Fin 4 → Fin 4 → ℝ := fun a b ↦ if h : a < b then g ⟨(a, b), h⟩ else 0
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
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
          simp [G]
        have hgt_eq : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν := by
          have h1 : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, G ν μ) =
              ∑ μ : Fin 4, ∑ ν : Fin 4, G ν μ := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
            simp [G]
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
          · have h2 : ¬ ν < μ := not_lt.mpr h1.le
            simp [h1, h2]
          · by_cases h2 : ν < μ
            · simp [h1, h2]
            · simp [h1, h2]
        rw [hsplit, hlt_eq, hgt_eq, hsub]; ring
      have h1 := hpair (fun pq ↦
        (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, pq))))
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
      norm_num; ring
    let target : Site4D Nc → Fin 4 → Fin 4 → ℝ := fun z μ ν ↦
      if hlt : μ < ν then
        (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, ⟨(μ, ν), hlt⟩)))
      else if hgt : ν < μ then
        (1 / 4 : ℝ) * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V (z, ⟨(ν, μ), hgt⟩)))
      else 0
    have h8_sum_t :
        8 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) =
        ∑ z : Site4D Nc, ∑ _η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          target z μ ν := h8_sum
    rw [hrect_def, h8_sum_t, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) = 6 * (Fintype.card (Site4D Nc) : ℝ) := by
      have h1 : Fintype.card (Plaquette4D Nc) =
          Fintype.card (Site4D Nc) * Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
        Fintype.card_prod _ _
      have h6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
      rw [h1, h6]; push_cast; ring
    calc (∑ z : Site4D Nc,
            |(∑ η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
                ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν))) -
              (∑ _η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, target z μ ν)|)
        ≤ ∑ _z : Site4D Nc, (16 * 12 * (40000 * δ_V ^ (3 / 2 : ℝ))) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ η : Fin 4 → Bool,
                  |(∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
                      ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν))) -
                    (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, target z μ ν)|)
              ≤ ∑ _η : Fin 4 → Bool, (12 * (40000 * δ_V ^ (3 / 2 : ℝ))) := by
                refine Finset.sum_le_sum fun η _ ↦ ?_
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc (∑ μ : Fin 4,
                        |(∑ ν ∈ Finset.univ.erase μ,
                            ((d : ℝ) -
                              F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν))) -
                          (∑ ν ∈ Finset.univ.erase μ, target z μ ν)|)
                    ≤ ∑ _μ : Fin 4, (3 * (40000 * δ_V ^ (3 / 2 : ℝ))) := by
                      refine Finset.sum_le_sum fun μ _ ↦ ?_
                      rw [← Finset.sum_sub_distrib]
                      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                      calc (∑ ν ∈ Finset.univ.erase μ,
                              |((d : ℝ) -
                                  F.wilsonPlaq (rect1x2Holonomy4D U_cov (blockSite4D z η) μ ν)) -
                                target z μ ν|)
                          ≤ ∑ _ν ∈ Finset.univ.erase μ, (40000 * δ_V ^ (3 / 2 : ℝ)) := by
                            refine Finset.sum_le_sum fun ν hν ↦ ?_
                            have hne : ν ≠ μ := (Finset.mem_erase.mp hν).1
                            dsimp only [target]
                            rcases lt_or_gt_of_ne hne.symm with hlt | hgt
                            · simp only [hlt, ↓reduceDIte]; exact hrect_lt z η hlt
                            · have hnot : ¬ μ < ν := not_lt.mpr hgt.le
                              simp only [hnot, hgt, ↓reduceDIte]; exact hrect_gt z η hgt
                        _ = 3 * (40000 * δ_V ^ (3 / 2 : ℝ)) := by
                            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ μ),
                              Finset.card_univ, Fintype.card_fin]; norm_num
                  _ = 12 * (40000 * δ_V ^ (3 / 2 : ℝ)) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
            _ = 16 * 12 * (40000 * δ_V ^ (3 / 2 : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin]; norm_num; ring
      _ = (Fintype.card (Site4D Nc) : ℝ) * (16 * 12 * (40000 * δ_V ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1600000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) := by
          rw [hcard_p]
          have hpow_nn : 0 ≤ δ_V ^ (3 / 2 : ℝ) := Real.rpow_nonneg hδ_nn _
          have hcard_nn : (0 : ℝ) ≤ Fintype.card (Site4D Nc) := Nat.cast_nonneg _
          nlinarith
  -- Part 2 & 3: Covariant shifted-chart nesting & local `Λᶜ` fine-cutoff saturation.
  have hlink_close : ∀ e : Link4D Nf,
      ((blockSiteEquiv hNf).symm e.1).1 ∈ cellShiftNbr x →
      frobNorm (F.rep.ρ ((U_bg e)⁻¹ * extendTreeOne W_ζ e) - 1) < (1 / 2 : ℝ) * r_w := by
    intro e he_nbr
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he]
      set p := (blockSiteEquiv hNf).symm e.1
      have he1_eq : e.1 = blockSite4D (Nf := Nf) p.1 p.2 :=
        ((blockSiteEquiv hNf).right_inv e.1).symm
      set q := (blockSiteEquiv hNf).symm (shiftSite4D e.1 e.2)
      have hq_eq : shiftSite4D e.1 e.2 = blockSite4D (Nf := Nf) q.1 q.2 :=
        ((blockSiteEquiv hNf).right_inv (shiftSite4D e.1 e.2)).symm
      have hg1 : frobNorm (F.rep.ρ (g_tr e.1) - 1) ≤ 12 * Real.sqrt (2 * δ_V) := by
        rw [he1_eq]
        exact frobNorm_intraBlockTreeGauge_cov_le_cqsr F hNf V p.1 hδ_nn hrad (fun p_c _ ↦ hV p_c)
          p.2
      have hg2 : frobNorm (F.rep.ρ (g_tr (shiftSite4D e.1 e.2)) - 1) ≤
          12 * Real.sqrt (2 * δ_V) := by
        rw [hq_eq]
        exact frobNorm_intraBlockTreeGauge_cov_le_cqsr F hNf V q.1 hδ_nn hrad (fun p_c _ ↦ hV p_c)
          q.2
      -- Left-multiplied: `U_cov e = E_e * U_bg e`, so `U_bg e⁻¹ * U_cov e` conjugates `E_e`.
      have hsm_diff : frobNorm (F.rep.ρ ((U_bg e)⁻¹ * U_cov e) - 1) ≤
          3 * Real.sqrt (2 * δ_V) := by
        set E_e := (faithfulHomeomorph F).symm
          (expEucl H hCl (smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 e.2))
        have hcov_e : U_cov e = E_e * U_bg e := rfl
        have hconj : (U_bg e)⁻¹ * U_cov e = (U_bg e)⁻¹ * E_e * ((U_bg e)⁻¹)⁻¹ := by
          rw [hcov_e]; group
        rw [hconj, frobNorm_rep_sub_one_conj_cqsr F]
        set v := smoothQuarterLinShift (coarseCurvVec F V) p.1 p.2 e.2
        have hv_bd : ‖v‖ ≤ (3 / 2 : ℝ) * Real.sqrt (2 * δ_V) := by
          have hqc_le : ∀ a b : Bool, |quarterCoeff a b| ≤ 1 / 4 := fun a b ↦ by
            cases a <;> cases b <;> simp only [quarterCoeff] <;> norm_num
          have hcurv_le : ∀ ν : Fin 4, ν ≠ e.2 →
              ‖coarseCurvVec F V p.1 e.2 ν‖ ≤ 2 * Real.sqrt (2 * δ_V) := fun ν hne ↦ by
            have hplaq_fn : ∀ (α β : Fin 4) (hlt : α < β),
                ‖logVec H hCl (faithfulOnto F (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩)))‖ ≤
                  2 * Real.sqrt (2 * δ_V) := fun α β hlt ↦ by
              have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
                (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩))
              rw [hs1] at hid
              have hfn_le : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩)) - 1) ≤
                  Real.sqrt (2 * δ_V) := by
                have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(α, β), hlt⟩)) - 1) ^ 2 ≤
                    2 * δ_V := by linarith [hV (p.1, ⟨(α, β), hlt⟩)]
                have hrt := Real.sqrt_le_sqrt hsq
                rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
              exact (logVec_spec_of_frobNorm_lt_half_cqsr F (by linarith)).1.trans (by linarith)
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
                  Finset.card_univ, Fintype.card_fin]; norm_num; ring
        have hv_10 : ‖v‖ ≤ 1 / 10 := by linarith
        have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
          rw [norm_zero]; norm_num
        have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
        rw [sub_zero, expEucl_zero_mat H hCl] at hlip
        have hrep : F.rep.ρ E_e = ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
          have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
          exact congrArg (fun h : H ↦ (h.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        rw [hrep]; linarith
      set idx := (nonTreeCellEquiv hNf).symm ⟨e, he⟩
      have hidx1 : idx.1 = p.1 := rfl
      have hζ_lt : ‖ζ idx‖ < r_w / 8 := hζx idx.1 (by rw [hidx1]; exact he_nbr) idx.2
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
      have hfac : (U_bg e)⁻¹ * W_ζ ⟨e, he⟩ =
          ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) * ((U_bg e)⁻¹ * U_cov e) *
            (g_tr (shiftSite4D e.1 e.2))⁻¹ *
            (faithfulHomeomorph F).symm (expEucl H hCl (ζ idx)) := by
        dsimp only [W_ζ, covSmoothQuarterNonTree, gaugeTransform4D, U_cov, g_tr, idx]
        group
      rw [hfac]
      have ht1 := frobNorm_rep_sub_one_mul_le_cqsr F
        (((U_bg e)⁻¹ * g_tr e.1 * U_bg e) * ((U_bg e)⁻¹ * U_cov e) *
          (g_tr (shiftSite4D e.1 e.2))⁻¹)
        ((faithfulHomeomorph F).symm (expEucl H hCl (ζ idx)))
      have ht2 := frobNorm_rep_sub_one_mul_le_cqsr F
        (((U_bg e)⁻¹ * g_tr e.1 * U_bg e) * ((U_bg e)⁻¹ * U_cov e))
        (g_tr (shiftSite4D e.1 e.2))⁻¹
      have ht3 := frobNorm_rep_sub_one_mul_le_cqsr F
        ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) ((U_bg e)⁻¹ * U_cov e)
      have hconj_g1 : frobNorm (F.rep.ρ ((U_bg e)⁻¹ * g_tr e.1 * U_bg e) - 1) =
          frobNorm (F.rep.ρ (g_tr e.1) - 1) := by
        have h : (U_bg e)⁻¹ * g_tr e.1 * U_bg e = (U_bg e)⁻¹ * g_tr e.1 * ((U_bg e)⁻¹)⁻¹ := by group
        rw [h, frobNorm_rep_sub_one_conj_cqsr F]
      rw [hconj_g1] at ht3
      rw [frobNorm_rep_sub_one_inv_cqsr F] at ht2
      linarith
    · simp only [he, ↓reduceDIte]
      have hbg1 : U_bg e = 1 := by dsimp only [U_bg]; unfold extendTreeOne; simp [he]
      rw [hbg1, inv_one, mul_one, F.rep.ρ_one, sub_self, frobNorm_zero]
      linarith
  refine ⟨hrect_part, ?_, ?_⟩
  · intro j
    set w := nonTreeCellEquiv hNf (x, j)
    have hw_cell : ((blockSiteEquiv hNf).symm w.1.1).1 = x :=
      congrArg Prod.fst ((nonTreeCellEquiv hNf).left_inv (x, j))
    have hcl := hlink_close w.1 (by rw [hw_cell]; exact Finset.mem_insert_self x _)
    have hbg_w : U_bg w.1 = coarseBlockBg hNf V w := by
      dsimp only [U_bg]; unfold extendTreeOne; simp [w.2]
    have hW_w : extendTreeOne W_ζ w.1 = W_ζ w := by unfold extendTreeOne; simp [w.2]
    rw [hbg_w, hW_w] at hcl
    exact mem_expBall_of_frobNorm_lt_half_cqsr F hrw_pos hrw_le hcl
  · unfold fineCellSmallCutoff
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
      rw [hy]; dsimp only [U_bg]
      rw [coarseBlockBg_plaquetteHolonomy_eq hNf V x p.2 hlt]
      cases p.2 μ && p.2 ν
      · simp only [Bool.false_eq_true, ↓reduceIte, F.rep.ρ_one, sub_self, frobNorm_zero]
        exact Real.sqrt_nonneg _
      · simp only [↓reduceIte]
        have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
          (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
        rw [hs1] at hid
        have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
            2 * δ_V := by linarith [hV (x, ⟨(μ, ν), hlt⟩)]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
    have hdiff : frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
        F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩))) ≤ 2 * r_w := by
      unfold plaquetteHolonomy4D; dsimp only
      have h4 := frobNorm_prod4_diff_le_cqsr F
        (extendTreeOne W_ζ (y, μ)) (extendTreeOne W_ζ (shiftSite4D y μ, ν))
        (extendTreeOne W_ζ (shiftSite4D y ν, μ)) (extendTreeOne W_ζ (y, ν))
        (U_bg (y, μ)) (U_bg (shiftSite4D y μ, ν)) (U_bg (shiftSite4D y ν, μ)) (U_bg (y, ν))
      have hm_y : ((blockSiteEquiv hNf).symm y).1 ∈ cellShiftNbr x := by
        change p.1 ∈ cellShiftNbr x; rw [hp1]; exact Finset.mem_insert_self x _
      have hm_μ : ((blockSiteEquiv hNf).symm (shiftSite4D y μ)).1 ∈ cellShiftNbr x := by
        rw [hy]; exact shiftSite4D_blockSite4D_cell_mem_nbr_cqsr hNf x p.2 μ
      have hm_ν : ((blockSiteEquiv hNf).symm (shiftSite4D y ν)).1 ∈ cellShiftNbr x := by
        rw [hy]; exact shiftSite4D_blockSite4D_cell_mem_nbr_cqsr hNf x p.2 ν
      linarith [(hlink_close (y, μ) hm_y).le, (hlink_close (shiftSite4D y μ, ν) hm_μ).le,
        (hlink_close (shiftSite4D y ν, μ) hm_ν).le, (hlink_close (y, ν) hm_y).le]
    have htri : frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
        1) ≤ Real.sqrt (2 * δ_V) + 2 * r_w := by
      have heq : F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) - 1 =
          (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_ζ) (y, ⟨(μ, ν), hlt⟩)) -
            F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩))) +
          (F.rep.ρ (plaquetteHolonomy4D U_bg (y, ⟨(μ, ν), hlt⟩)) - 1) := by abel
      rw [heq]; exact (frobNorm_add_le _ _).trans (by linarith)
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

end CQSR4

end
end Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
