/-
  Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
  The class average on SU(2) and the covariance bound in the frame of the test direction. The
  test coordinate is `sc g = χ g / 2`; the tilt is `kp · sc g + pr B₀ g` with `pr B₀ 1 = 0` and
  `kp ≥ 0`. For a test function `ψ` of Lipschitz constant one for the chordal distance, the
  covariance of `ψ` with `sc` under the density `exp (kp · sc + pr B₀)` is at most the
  covariance of `sc + exc` with `sc`, `exc = (arcsin |sc| - |sc|) + √qn B₀ · sc²`.
-/
import Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D

set_option linter.style.header false

/-!
# The class average on SU(2) and the covariance bound in the frame of the test direction

## What it binds
Root 482's `pr`, `qn`; root 468's `QShape`; root 1293's `su2ChordDist`; root 73's invariance
of Haar measure under left and right translation (`probHaar_mul_left`, `probHaar_mul_right`);
`fold_cov_le` of `Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution`;
`tilt_change_le` and the class `BM` of
`Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds`; the conjugates of the
diagonal members and the reflection of
`Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D`.

## The statement it supplies
`frame_cov_le` reduces the covariance of an arbitrary chordal Lipschitz test function with
the coordinate to the covariance of one explicit class function with the coordinate. The two
parts of that covariance are evaluated in
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D` and
`Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D`.

## What it proves
* `sc`, `continuous_sc`, `abs_sc_le`, `sc_conj`, `sc_refl`, `bm_sc`: the coordinate
  `sc g = χ g / 2` is a continuous class function with `|sc| ≤ 1`, odd under the reflection.
* `abs_le_of_chordLip`, `bm_of_chordLip`, `abs_cos_sub_cos_le`: a function of Lipschitz
  constant one for the chordal distance is bounded by `|ψ 1| + 2`; `|cos a - cos b| ≤ |a - b|`.
* `integral_mul_right_eq`, `integral_mul_left_eq`, `integral_conj_eq`: Haar integrals are
  invariant under translations and under conjugation.
* `wt`, `cw`, `cnum`, `cavg`: `wt B₀ g k = exp (pr B₀ (k g k⁻¹))`, the class weight
  `cw B₀ g = ∫ wt B₀ g k dk`, the weighted class sum `cnum B₀ ψ g = ∫ ψ (k g k⁻¹) wt B₀ g k dk`
  and the class average `cavg B₀ ψ g = cnum B₀ ψ g / cw B₀ g`.
* `bm_exp_pr`, `bm_wt`, `wt_nonneg`, `cw_ge`, `cw_pos`, `cw_le`, `wt_conj`, `cw_conj`,
  `cnum_conj`, `cavg_conj`, `wt_refl`, `cw_refl`, `measurable_cnum`, `measurable_cw`, `bm_cw`,
  `abs_cnum_le`, `bm_cavg`, `cnum_one`, `cnum_neg`, `cavg_neg`: the class weight lies between
  `exp (-2 √qn B₀)` and `exp (2 √qn B₀)`; `cw`, `cnum`, `cavg` are class functions; for
  `pr B₀ 1 = 0` the weights are even under the reflection; boundedness and measurability.
* `integral_cnum_mul`, `integral_cw_mul`: against a bounded measurable class function `Φ`,
  `∫ cnum B₀ ψ · Φ = ∫ ψ exp (pr B₀) Φ` and `∫ cw B₀ · Φ = ∫ exp (pr B₀) Φ`.
* `cavg_refl_ge`: for `pr B₀ 1 = 0` and `ψ` of chordal Lipschitz constant one,
  `cavg B₀ ψ (reflNeg g) ≥ cavg B₀ ψ g - 2 |sc g|`.
* `meridianA`, `meridian`: for `sin θ₁ ≥ 0` and `sin θ₂ ≥ 0`,
  `|cavg B₀ ψ (dg θ₁) - cavg B₀ ψ (dg θ₂)| ≤ |θ₁ - θ₂| + √qn B₀ · |cos² θ₁ - cos² θ₂|`.
* `exc`, `dens`, `exc_conj`, `exc_refl`, `bm_exc`:
  `exc B₀ g = (π/2 - arccos |sc g| - |sc g|) + √qn B₀ · sc g ^ 2` is an even bounded class
  function; `dens B₀ kp g = exp (kp · sc g + pr B₀ g)`.
* `frame_cov_le`: for `B₀` of the shape with `pr B₀ 1 = 0`, `kp ≥ 0` and `ψ` measurable of
  chordal Lipschitz constant one, with `e = dens B₀ kp`:
  `∫ e · ∫ ψ sc e - ∫ ψ e · ∫ sc e ≤ ∫ e · ∫ (sc + exc B₀) sc e - ∫ (sc + exc B₀) e · ∫ sc e`.

## From which hypotheses
As named: `QShape B₀`, `pr B₀ 1 = 0`, `kp ≥ 0`, and a measurable test function with
`|ψ x - ψ y| ≤ su2ChordDist x y`.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution (fold_cov_le)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- The coordinate along the identity. -/
noncomputable def sc (g : SU2Group) : ℝ := χ g / 2

lemma continuous_sc : Continuous sc := continuous_chi.div_const 2

lemma abs_sc_le (g : SU2Group) : |sc g| ≤ 1 := chi_le_two g

lemma sc_conj (k g : SU2Group) : sc (k * g * k⁻¹) = sc g := by
  unfold sc
  rw [chi_conj_all k g]

lemma sc_refl (g : SU2Group) : sc (reflNeg g) = -sc g := chi_refl g

lemma bm_sc : BM sc := ⟨continuous_sc.measurable, 1, abs_sc_le⟩

lemma abs_le_of_chordLip {ψ : SU2Group → ℝ}
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) (g : SU2Group) : |ψ g| ≤ |ψ 1| + 2 := by
  have h1 := (hlip g 1).trans (chord_le_two g 1)
  have h2 : |ψ g| ≤ |ψ g - ψ 1| + |ψ 1| := by
    have h3 := abs_add_le (ψ g - ψ 1) (ψ 1)
    rwa [sub_add_cancel] at h3
  linarith

lemma bm_of_chordLip {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) : BM ψ :=
  ⟨hψm, |ψ 1| + 2, abs_le_of_chordLip hlip⟩

lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h2 := Real.one_sub_sq_div_two_le_cos (x := a - b)
  rw [Real.cos_sub] at h2
  have h1 : (Real.cos a - Real.cos b) ^ 2 ≤ (a - b) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b,
      sq_nonneg (Real.sin a - Real.sin b)]
  exact sq_le_sq.mp h1

/-! ### Invariance of the Haar integral -/

lemma integral_mul_right_eq (v : SU2Group) {F : SU2Group → ℝ} (hF : Measurable F) :
    ∫ k, F (k * v) ∂μH = ∫ k, F k ∂μH := by
  have h := integral_map (μ := μH) (measurable_mul_const v).aemeasurable (f := F)
    (by rw [probHaar_mul_right SU2Group v]; exact hF.aestronglyMeasurable)
  rw [probHaar_mul_right SU2Group v] at h
  exact h.symm

lemma integral_mul_left_eq (v : SU2Group) {F : SU2Group → ℝ} (hF : Measurable F) :
    ∫ k, F (v * k) ∂μH = ∫ k, F k ∂μH := by
  have h := integral_map (μ := μH) (measurable_const_mul v).aemeasurable (f := F)
    (by rw [probHaar_mul_left SU2Group v]; exact hF.aestronglyMeasurable)
  rw [probHaar_mul_left SU2Group v] at h
  exact h.symm

lemma integral_conj_eq (v : SU2Group) {F : SU2Group → ℝ} (hF : Measurable F) :
    ∫ g, F (v * g * v⁻¹) ∂μH = ∫ g, F g ∂μH := by
  have h1 : ∫ k, F (v * (k * v⁻¹)) ∂μH = ∫ k, F (v * k) ∂μH :=
    integral_mul_right_eq v⁻¹ (F := fun g ↦ F (v * g)) (hF.comp (measurable_const_mul v))
  have h2 : ∫ k, F (v * k) ∂μH = ∫ k, F k ∂μH := integral_mul_left_eq v hF
  rw [← h2, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change F (v * g * v⁻¹) = F (v * (g * v⁻¹))
  rw [mul_assoc]

/-! ### The class weights and the class average -/

/-- The weight of the conjugate `k g k⁻¹`. -/
noncomputable def wt (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g k : SU2Group) : ℝ :=
  Real.exp (pr B₀ (k * g * k⁻¹))

/-- The class weight. -/
noncomputable def cw (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : ℝ :=
  ∫ k, wt B₀ g k ∂μH

/-- The weighted class sum of `ψ`. -/
noncomputable def cnum (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : SU2Group → ℝ) (g : SU2Group) : ℝ :=
  ∫ k, ψ (k * g * k⁻¹) * wt B₀ g k ∂μH

/-- The class average of `ψ`. -/
noncomputable def cavg (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (ψ : SU2Group → ℝ) (g : SU2Group) : ℝ :=
  cnum B₀ ψ g / cw B₀ g

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

lemma bm_exp_pr (hB : QShape B₀) : BM (fun g : SU2Group ↦ Real.exp (pr B₀ g)) :=
  ⟨(continuous_pr B₀).measurable.exp, Real.exp (2 * Real.sqrt (qn B₀)), fun g ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_pr_le hB g))⟩

lemma bm_wt (hB : QShape B₀) (g : SU2Group) : BM (fun k : SU2Group ↦ wt B₀ g k) :=
  (bm_exp_pr hB).comp (measurable_conj g)

lemma wt_nonneg (g k : SU2Group) : 0 ≤ wt B₀ g k := (Real.exp_pos _).le

lemma cw_ge (hB : QShape B₀) (g : SU2Group) :
    Real.exp (-(2 * Real.sqrt (qn B₀))) ≤ cw B₀ g := by
  have h := integral_mono (μ := μH) (integrable_const (Real.exp (-(2 * Real.sqrt (qn B₀)))))
    (bm_wt hB g).integrable (fun k ↦ by
      change Real.exp (-(2 * Real.sqrt (qn B₀))) ≤ wt B₀ g k
      unfold wt
      exact Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (abs_pr_le hB (k * g * k⁻¹))).1]))
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

lemma cw_pos (hB : QShape B₀) (g : SU2Group) : 0 < cw B₀ g :=
  lt_of_lt_of_le (Real.exp_pos _) (cw_ge hB g)

lemma cw_le (hB : QShape B₀) (g : SU2Group) : cw B₀ g ≤ Real.exp (2 * Real.sqrt (qn B₀)) := by
  have h := integral_mono (μ := μH) (bm_wt hB g).integrable
    (integrable_const (Real.exp (2 * Real.sqrt (qn B₀)))) (fun k ↦ by
      change wt B₀ g k ≤ Real.exp (2 * Real.sqrt (qn B₀))
      unfold wt
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_pr_le hB _)))
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

lemma wt_conj (v g k : SU2Group) : wt B₀ (v * g * v⁻¹) k = wt B₀ g (k * v) := by
  unfold wt
  congr 2
  group

lemma cw_conj (hB : QShape B₀) (v g : SU2Group) : cw B₀ (v * g * v⁻¹) = cw B₀ g := by
  have h : ∫ k, wt B₀ g (k * v) ∂μH = ∫ k, wt B₀ g k ∂μH :=
    integral_mul_right_eq v (F := fun k ↦ wt B₀ g k) (bm_wt hB g).1
  unfold cw
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ wt_conj v g k)

lemma cnum_conj (hB : QShape B₀) {ψ : SU2Group → ℝ} (hψm : Measurable ψ) (v g : SU2Group) :
    cnum B₀ ψ (v * g * v⁻¹) = cnum B₀ ψ g := by
  have h : ∫ k, ψ (k * v * g * (k * v)⁻¹) * wt B₀ g (k * v) ∂μH =
      ∫ k, ψ (k * g * k⁻¹) * wt B₀ g k ∂μH :=
    integral_mul_right_eq v (F := fun k ↦ ψ (k * g * k⁻¹) * wt B₀ g k)
      ((hψm.comp (measurable_conj g)).mul (bm_wt hB g).1)
  unfold cnum
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change ψ (k * (v * g * v⁻¹) * k⁻¹) * wt B₀ (v * g * v⁻¹) k =
    ψ (k * v * g * (k * v)⁻¹) * wt B₀ g (k * v)
  rw [wt_conj]
  congr 2
  group

lemma cavg_conj (hB : QShape B₀) {ψ : SU2Group → ℝ} (hψm : Measurable ψ) (v g : SU2Group) :
    cavg B₀ ψ (v * g * v⁻¹) = cavg B₀ ψ g := by
  unfold cavg
  rw [cnum_conj hB hψm, cw_conj hB]

lemma wt_refl (hB1 : pr B₀ 1 = 0) (g k : SU2Group) :
    wt B₀ (reflNeg g) k = wt B₀ g k := by
  unfold wt
  rw [refl_conj, pr_refl hB1]

lemma cw_refl (hB1 : pr B₀ 1 = 0) (g : SU2Group) : cw B₀ (reflNeg g) = cw B₀ g := by
  unfold cw
  exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ wt_refl hB1 g k)

lemma measurable_cnum {ψ : SU2Group → ℝ} (hψm : Measurable ψ) : Measurable (cnum B₀ ψ) := by
  have hF : Measurable fun p : SU2Group × SU2Group ↦
      ψ (p.2 * p.1 * p.2⁻¹) * Real.exp (pr B₀ (p.2 * p.1 * p.2⁻¹)) :=
    (hψm.comp measurable_conj₂).mul ((continuous_pr B₀).measurable.comp measurable_conj₂).exp
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μH)).measurable

lemma measurable_cw : Measurable (cw B₀) := by
  have hF : Measurable fun p : SU2Group × SU2Group ↦ Real.exp (pr B₀ (p.2 * p.1 * p.2⁻¹)) :=
    ((continuous_pr B₀).measurable.comp measurable_conj₂).exp
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μH)).measurable

lemma bm_cw (hB : QShape B₀) : BM (cw B₀) :=
  ⟨measurable_cw, Real.exp (2 * Real.sqrt (qn B₀)), fun g ↦ by
    rw [abs_of_pos (cw_pos hB g)]
    exact cw_le hB g⟩

lemma abs_cnum_le (hB : QShape B₀) {ψ : SU2Group → ℝ} (hψ : BM ψ) {C : ℝ}
    (hC : ∀ g, |ψ g| ≤ C) (g : SU2Group) : |cnum B₀ ψ g| ≤ C * cw B₀ g := by
  have h1 : ∫ k, ψ (k * g * k⁻¹) * wt B₀ g k ∂μH ≤ C * ∫ k, wt B₀ g k ∂μH :=
    avg_le_of_le (μ := μH) (hψ.comp (measurable_conj g)) (bm_wt hB g) (wt_nonneg g)
      (fun k ↦ (le_abs_self _).trans (hC _))
  have h2 : ∫ k, -ψ (k * g * k⁻¹) * wt B₀ g k ∂μH ≤ C * ∫ k, wt B₀ g k ∂μH :=
    avg_le_of_le (μ := μH) ((hψ.comp (measurable_conj g)).neg) (bm_wt hB g) (wt_nonneg g)
      (fun k ↦ (neg_le_abs _).trans (hC _))
  have h3 : ∫ k, -ψ (k * g * k⁻¹) * wt B₀ g k ∂μH =
      -∫ k, ψ (k * g * k⁻¹) * wt B₀ g k ∂μH := by
    rw [← integral_neg]
    congr 1
    funext k
    ring
  rw [h3] at h2
  rw [abs_le]
  unfold cnum cw
  constructor <;> linarith

lemma bm_cavg (hB : QShape B₀) {ψ : SU2Group → ℝ} (hψ : BM ψ) : BM (cavg B₀ ψ) := by
  obtain ⟨hψm, C, hC⟩ := hψ
  refine ⟨(measurable_cnum hψm).div measurable_cw, C, fun g ↦ ?_⟩
  unfold cavg
  rw [abs_div, abs_of_pos (cw_pos hB g), div_le_iff₀ (cw_pos hB g)]
  exact abs_cnum_le hB ⟨hψm, C, hC⟩ hC g

/-- **The reduction.**  Against a class function, the class sum integrates as `ψ` does under
the weight `exp (pr B₀ ·)`. -/
lemma integral_cnum_mul (hB : QShape B₀) {ψ : SU2Group → ℝ} (hψ : BM ψ) {Φ : SU2Group → ℝ}
    (hΦ : BM Φ) (hΦc : ∀ k g, Φ (k * g * k⁻¹) = Φ g) :
    ∫ g, cnum B₀ ψ g * Φ g ∂μH = ∫ g, ψ g * Real.exp (pr B₀ g) * Φ g ∂μH := by
  obtain ⟨T, hT'⟩ : ∃ T : SU2Group → ℝ, T = fun h ↦ ψ h * Real.exp (pr B₀ h) * Φ h := ⟨_, rfl⟩
  have hT : ∀ h, T h = ψ h * Real.exp (pr B₀ h) * Φ h := fun h ↦ by rw [hT']
  have hTbm : BM T := by
    rw [hT']
    exact (hψ.mul (bm_exp_pr hB)).mul hΦ
  have h1 : ∀ g, cnum B₀ ψ g * Φ g = ∫ k, T (k * g * k⁻¹) ∂μH := fun g ↦ by
    unfold cnum
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change ψ (k * g * k⁻¹) * wt B₀ g k * Φ g = T (k * g * k⁻¹)
    rw [hT, hΦc k g]
    rfl
  have hint : Integrable (Function.uncurry fun (g k : SU2Group) ↦ T (k * g * k⁻¹))
      ((probHaar SU2Group).prod (probHaar SU2Group)) := by
    obtain ⟨hTm, C, hC⟩ := hTbm
    exact integrable_of_bdd (hTm.comp measurable_conj₂) (C := C) fun p ↦ hC _
  calc ∫ g, cnum B₀ ψ g * Φ g ∂μH = ∫ g, ∫ k, T (k * g * k⁻¹) ∂μH ∂μH :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ k, ∫ g, T (k * g * k⁻¹) ∂μH ∂μH := integral_integral_swap hint
    _ = ∫ _k : SU2Group, (∫ g, T g ∂μH) ∂μH :=
        integral_congr_ae (Filter.Eventually.of_forall fun k ↦ integral_conj_eq k hTbm.1)
    _ = ∫ g, T g ∂μH := by simp
    _ = ∫ g, ψ g * Real.exp (pr B₀ g) * Φ g ∂μH :=
        integral_congr_ae (Filter.Eventually.of_forall hT)

lemma cnum_one (g : SU2Group) : cnum B₀ (fun _ ↦ (1 : ℝ)) g = cw B₀ g := by
  unfold cnum cw
  simp only [one_mul]

lemma integral_cw_mul (hB : QShape B₀) {Φ : SU2Group → ℝ} (hΦ : BM Φ)
    (hΦc : ∀ k g, Φ (k * g * k⁻¹) = Φ g) :
    ∫ g, cw B₀ g * Φ g ∂μH = ∫ g, Real.exp (pr B₀ g) * Φ g ∂μH := by
  have h := integral_cnum_mul hB (ψ := fun _ ↦ (1 : ℝ)) (BM.const 1) hΦ hΦc
  simp only [cnum_one, one_mul] at h
  exact h

lemma cnum_neg (ψ : SU2Group → ℝ) (g : SU2Group) :
    cnum B₀ (fun x ↦ -ψ x) g = -cnum B₀ ψ g := by
  unfold cnum
  rw [← integral_neg]
  congr 1
  funext k
  ring

lemma cavg_neg (ψ : SU2Group → ℝ) (g : SU2Group) :
    cavg B₀ (fun x ↦ -ψ x) g = -cavg B₀ ψ g := by
  unfold cavg
  rw [cnum_neg, neg_div]

/-! ### The reflection bound -/

lemma cavg_refl_ge (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ) (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) (g : SU2Group) :
    cavg B₀ ψ g - 2 * |sc g| ≤ cavg B₀ ψ (reflNeg g) := by
  have hψ := bm_of_chordLip hψm hlip
  have hcw := cw_pos hB g
  have hne : cw B₀ g ≠ 0 := hcw.ne'
  have i1 : Integrable (fun k ↦ ψ (k * g * k⁻¹) * wt B₀ g k) μH :=
    ((hψ.comp (measurable_conj g)).mul (bm_wt hB g)).integrable
  have i2 : Integrable (fun k ↦ 2 * |sc g| * wt B₀ g k) μH :=
    (bm_wt hB g).integrable.const_mul _
  have i3 : Integrable (fun k ↦ ψ (k * g * k⁻¹) * wt B₀ g k - 2 * |sc g| * wt B₀ g k) μH :=
    i1.sub i2
  have i4 : Integrable (fun k ↦ ψ (k * reflNeg g * k⁻¹) * wt B₀ (reflNeg g) k) μH :=
    ((hψ.comp (measurable_conj _)).mul (bm_wt hB _)).integrable
  have hm := integral_mono i3 i4 (fun k ↦ by
    change ψ (k * g * k⁻¹) * wt B₀ g k - 2 * |sc g| * wt B₀ g k ≤
      ψ (k * reflNeg g * k⁻¹) * wt B₀ (reflNeg g) k
    rw [wt_refl hB1, refl_conj]
    have h1 := hlip (k * g * k⁻¹) (reflNeg (k * g * k⁻¹))
    rw [chord_refl] at h1
    have h2 : |χ (k * g * k⁻¹) / 2| = |sc g| := by
      rw [← sc_conj k g]
      rfl
    rw [h2] at h1
    have h3 := (abs_le.mp h1).2
    have h4 : (ψ (k * g * k⁻¹) - 2 * |sc g|) * wt B₀ g k ≤
        ψ (reflNeg (k * g * k⁻¹)) * wt B₀ g k :=
      mul_le_mul_of_nonneg_right (by linarith) (wt_nonneg g k)
    linarith)
  rw [integral_sub i1 i2, integral_const_mul] at hm
  have key : cnum B₀ ψ g - 2 * |sc g| * cw B₀ g ≤ cnum B₀ ψ (reflNeg g) := hm
  unfold cavg
  rw [cw_refl hB1 g]
  have h5 : cnum B₀ ψ g / cw B₀ g - 2 * |sc g| =
      (cnum B₀ ψ g - 2 * |sc g| * cw B₀ g) / cw B₀ g := by
    field_simp
  rw [h5]
  exact div_le_div_of_nonneg_right key hcw.le

/-! ### The meridian bound -/

/-- One half of the meridian bound: the chord, and the change of the class weights carried by
the class of the second member. -/
lemma meridianA (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) (θ₁ : ℝ) {θ₂ : ℝ}
    (h₂ : 0 ≤ Real.sin θ₂) :
    cavg B₀ ψ (dg θ₁) - cavg B₀ ψ (dg θ₂) ≤
      su2ChordDist (dg θ₁) (dg θ₂) +
        |Real.sin θ₁ - Real.sin θ₂| * Real.sin θ₂ * (2 * Real.sqrt (qn B₀)) := by
  have hψ := bm_of_chordLip hψm hlip
  obtain ⟨β, hβ'⟩ : ∃ β : SU2Group → ℝ, β = fun k ↦ pr B₀ (k * tracelessRef * k⁻¹) :=
    ⟨_, rfl⟩
  have hβ : ∀ k, β k = pr B₀ (k * tracelessRef * k⁻¹) := fun k ↦ by rw [hβ']
  have hβb : ∀ k, |β k| ≤ 2 * Real.sqrt (qn B₀) := fun k ↦ by
    rw [hβ k]
    exact abs_pr_le hB _
  have hβbm : BM β := by
    rw [hβ']
    exact ⟨(continuous_pr B₀).measurable.comp (measurable_conj _), 2 * Real.sqrt (qn B₀),
      fun k ↦ abs_pr_le hB _⟩
  have hwt : ∀ θ k, wt B₀ (dg θ) k = Real.exp (Real.sin θ * β k) := fun θ k ↦ by
    unfold wt
    rw [pr_conj_dg, hB1, hβ k, mul_zero, zero_add]
  obtain ⟨f₁, hf₁'⟩ : ∃ f₁ : SU2Group → ℝ, f₁ = fun k ↦ ψ (k * dg θ₁ * k⁻¹) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂'⟩ : ∃ f₂ : SU2Group → ℝ, f₂ = fun k ↦ ψ (k * dg θ₂ * k⁻¹) := ⟨_, rfl⟩
  have hf₁ : ∀ k, f₁ k = ψ (k * dg θ₁ * k⁻¹) := fun k ↦ by rw [hf₁']
  have hf₂ : ∀ k, f₂ k = ψ (k * dg θ₂ * k⁻¹) := fun k ↦ by rw [hf₂']
  have hf₁bm : BM f₁ := by
    rw [hf₁']
    exact hψ.comp (measurable_conj _)
  have hf₂bm : BM f₂ := by
    rw [hf₂']
    exact hψ.comp (measurable_conj _)
  have he : ∀ r : ℝ, BM (fun k ↦ Real.exp (r * β k)) := fun r ↦ (hβbm.const_mul r).exp
  have hcw : ∀ θ, cw B₀ (dg θ) = ∫ k, Real.exp (Real.sin θ * β k) ∂μH := fun θ ↦ by
    unfold cw
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ hwt θ k)
  have hcn₁ : cnum B₀ ψ (dg θ₁) = ∫ k, f₁ k * Real.exp (Real.sin θ₁ * β k) ∂μH := by
    unfold cnum
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change ψ (k * dg θ₁ * k⁻¹) * wt B₀ (dg θ₁) k = f₁ k * Real.exp (Real.sin θ₁ * β k)
    rw [hwt, hf₁]
  have hcn₂ : cnum B₀ ψ (dg θ₂) = ∫ k, f₂ k * Real.exp (Real.sin θ₂ * β k) ∂μH := by
    unfold cnum
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change ψ (k * dg θ₂ * k⁻¹) * wt B₀ (dg θ₂) k = f₂ k * Real.exp (Real.sin θ₂ * β k)
    rw [hwt, hf₂]
  have hN₁ : 0 < ∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH := by
    rw [← hcw θ₁]
    exact cw_pos hB _
  -- the first bracket: the same weights, the two members
  have hd : ∀ k, f₁ k - f₂ k ≤ su2ChordDist (dg θ₁) (dg θ₂) := fun k ↦ by
    rw [hf₁, hf₂]
    exact (le_abs_self _).trans ((hlip _ _).trans_eq (chord_conj k _ _))
  have hA : ∫ k, (f₁ k - f₂ k) * Real.exp (Real.sin θ₁ * β k) ∂μH ≤
      su2ChordDist (dg θ₁) (dg θ₂) * ∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH :=
    avg_le_of_le (μ := μH) (hf₁bm.sub hf₂bm) (he (Real.sin θ₁))
      (fun k ↦ (Real.exp_pos _).le) hd
  have i1 : Integrable (fun k ↦ f₁ k * Real.exp (Real.sin θ₁ * β k)) μH :=
    (hf₁bm.mul (he (Real.sin θ₁))).integrable
  have i2 : Integrable (fun k ↦ f₂ k * Real.exp (Real.sin θ₁ * β k)) μH :=
    (hf₂bm.mul (he (Real.sin θ₁))).integrable
  have hsub : ∫ k, (f₁ k - f₂ k) * Real.exp (Real.sin θ₁ * β k) ∂μH =
      (∫ k, f₁ k * Real.exp (Real.sin θ₁ * β k) ∂μH) -
        ∫ k, f₂ k * Real.exp (Real.sin θ₁ * β k) ∂μH := by
    rw [← integral_sub i1 i2]
    congr 1
    funext k
    ring
  rw [hsub] at hA
  -- the second bracket: the same member, the two weights
  have hosc : ∀ k k', f₂ k - f₂ k' ≤ 2 * Real.sin θ₂ := fun k k' ↦ by
    rw [hf₂, hf₂]
    exact (le_abs_self _).trans ((hlip _ _).trans (chord_conj_dg_le h₂ k k'))
  obtain ⟨c, hc⟩ := exists_midrange (F := f₂) (C := |ψ 1| + 2) (D := 2 * Real.sin θ₂)
    (fun k ↦ by rw [hf₂]; exact abs_le_of_chordLip hlip _) hosc
  have hmid : ∀ k, |f₂ k - c| ≤ Real.sin θ₂ := fun k ↦ by
    have h := hc k
    linarith
  have hT := tilt_change_le (μ := μH) hf₂bm hβbm hmid hβb (Real.sin θ₁) (Real.sin θ₂)
  unfold cavg
  rw [hcn₁, hcn₂, hcw θ₁, hcw θ₂]
  have h1 : (∫ k, f₁ k * Real.exp (Real.sin θ₁ * β k) ∂μH) /
        (∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH) -
      (∫ k, f₂ k * Real.exp (Real.sin θ₁ * β k) ∂μH) /
        (∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH) ≤ su2ChordDist (dg θ₁) (dg θ₂) := by
    rw [← sub_div, div_le_iff₀ hN₁]
    exact hA
  linarith

/-- **The meridian bound.** -/
lemma meridian (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ Real.sin θ₁)
    (h₂ : 0 ≤ Real.sin θ₂) :
    |cavg B₀ ψ (dg θ₁) - cavg B₀ ψ (dg θ₂)| ≤
      |θ₁ - θ₂| + Real.sqrt (qn B₀) * |Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2| := by
  have hlip' : ∀ x y, |(-ψ x) - (-ψ y)| ≤ su2ChordDist x y := fun x y ↦ by
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip x y
  have hsym : su2ChordDist (dg θ₂) (dg θ₁) = su2ChordDist (dg θ₁) (dg θ₂) :=
    su2ChordDist_isBoundedPseudometric.2.1 _ _
  have a12 := meridianA hB hB1 hψm hlip θ₁ h₂
  have a21 := meridianA hB hB1 hψm hlip θ₂ h₁
  have hψn : Measurable (fun x ↦ -ψ x) := hψm.neg
  have b12 := meridianA hB hB1 hψn hlip' θ₁ h₂
  have b21 := meridianA hB hB1 hψn hlip' θ₂ h₁
  rw [cavg_neg, cavg_neg] at b12 b21
  have hsw : |Real.sin θ₂ - Real.sin θ₁| = |Real.sin θ₁ - Real.sin θ₂| := abs_sub_comm _ _
  rw [hsym, hsw] at a21 b21
  have hd := chord_dg_le θ₁ θ₂
  have hr : |Real.sin θ₁ - Real.sin θ₂| * (Real.sin θ₁ + Real.sin θ₂) =
      |Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2| := by
    have e : Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2 =
        -((Real.sin θ₁ - Real.sin θ₂) * (Real.sin θ₁ + Real.sin θ₂)) := by
      nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
    rw [e, abs_neg, abs_mul, abs_of_nonneg (add_nonneg h₁ h₂)]
  rw [← hr, abs_le]
  constructor <;> linarith

/-! ### The comparison function and the covariance bound -/

/-- The excess of the comparison function over the coordinate. -/
noncomputable def exc (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : ℝ :=
  (Real.pi / 2 - Real.arccos |sc g| - |sc g|) + Real.sqrt (qn B₀) * sc g ^ 2

/-- The density of the tilt, in the frame of the test direction. -/
noncomputable def dens (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (kp : ℝ) (g : SU2Group) : ℝ :=
  Real.exp (kp * sc g + pr B₀ g)

lemma exc_conj (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (k g : SU2Group) :
    exc B₀ (k * g * k⁻¹) = exc B₀ g := by
  unfold exc
  rw [sc_conj]

lemma exc_refl (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    exc B₀ (reflNeg g) = exc B₀ g := by
  unfold exc
  rw [sc_refl, abs_neg, neg_sq]

lemma bm_exc (B₀ : Matrix (Fin 2) (Fin 2) ℂ) : BM (exc B₀) := by
  refine ⟨?_, Real.pi / 2 + 1 + Real.sqrt (qn B₀), fun g ↦ ?_⟩
  · exact (((continuous_const.sub (Real.continuous_arccos.comp continuous_sc.abs)).sub
      continuous_sc.abs).add (continuous_const.mul (continuous_sc.pow 2))).measurable
  · have h1 : 0 ≤ Real.arccos |sc g| := Real.arccos_nonneg _
    have h2 : Real.arccos |sc g| ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
    have h3 : |sc g| ≤ 1 := abs_sc_le g
    have h4 : 0 ≤ Real.sqrt (qn B₀) * sc g ^ 2 :=
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have h6 : sc g ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h3
    have h5 : Real.sqrt (qn B₀) * sc g ^ 2 ≤ Real.sqrt (qn B₀) := by
      nlinarith [Real.sqrt_nonneg (qn B₀)]
    unfold exc
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (sc g), Real.pi_pos]

/-- **The covariance bound in the frame of the test direction.** -/
theorem frame_cov_le (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp)
    {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, ψ g * sc g * dens B₀ kp g ∂μH) -
        (∫ g, ψ g * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + exc B₀ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, (sc g + exc B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) := by
  have hψ := bm_of_chordLip hψm hlip
  have hcwpos : ∀ g, 0 < cw B₀ g := cw_pos hB
  have hexp : BM (fun g ↦ Real.exp (kp * sc g)) := (bm_sc.const_mul kp).exp
  -- conversions between the class weight and the density
  have conv_class : ∀ {Φ₀ : SU2Group → ℝ}, BM Φ₀ → (∀ k g, Φ₀ (k * g * k⁻¹) = Φ₀ g) →
      ∫ g, Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH = ∫ g, Φ₀ g * dens B₀ kp g ∂μH := by
    intro Φ₀ hΦ hΦc
    have hΦ' : BM (fun g ↦ Φ₀ g * Real.exp (kp * sc g)) := hΦ.mul hexp
    have h : ∫ g, cw B₀ g * (Φ₀ g * Real.exp (kp * sc g)) ∂μH =
        ∫ g, Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) ∂μH :=
      integral_cw_mul hB hΦ' (fun k g ↦ by
        show Φ₀ (k * g * k⁻¹) * Real.exp (kp * sc (k * g * k⁻¹)) =
          Φ₀ g * Real.exp (kp * sc g)
        rw [hΦc k g, sc_conj k g])
    have e1 : (fun g ↦ Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g)) =
        fun g ↦ cw B₀ g * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      ring
    have e2 : (fun g ↦ Φ₀ g * dens B₀ kp g) =
        fun g ↦ Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      unfold dens
      rw [Real.exp_add]
      ring
    rw [e1, e2]
    exact h
  have conv_psi : ∀ {Φ₀ : SU2Group → ℝ}, BM Φ₀ → (∀ k g, Φ₀ (k * g * k⁻¹) = Φ₀ g) →
      ∫ g, cavg B₀ ψ g * Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
        ∫ g, ψ g * Φ₀ g * dens B₀ kp g ∂μH := by
    intro Φ₀ hΦ hΦc
    have hΦ' : BM (fun g ↦ Φ₀ g * Real.exp (kp * sc g)) := hΦ.mul hexp
    have h : ∫ g, cnum B₀ ψ g * (Φ₀ g * Real.exp (kp * sc g)) ∂μH =
        ∫ g, ψ g * Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) ∂μH :=
      integral_cnum_mul hB hψ hΦ' (fun k g ↦ by
        show Φ₀ (k * g * k⁻¹) * Real.exp (kp * sc (k * g * k⁻¹)) =
          Φ₀ g * Real.exp (kp * sc g)
        rw [hΦc k g, sc_conj k g])
    have e1 : (fun g ↦ cavg B₀ ψ g * Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g)) =
        fun g ↦ cnum B₀ ψ g * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      have hne : cw B₀ g ≠ 0 := (hcwpos g).ne'
      unfold cavg
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne]
      ring
    have e2 : (fun g ↦ ψ g * Φ₀ g * dens B₀ kp g) =
        fun g ↦ ψ g * Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      unfold dens
      rw [Real.exp_add]
      ring
    rw [e1, e2]
    exact h
  have hone : BM (fun _ : SU2Group ↦ (1 : ℝ)) := BM.const 1
  have c0 : ∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH = ∫ g, dens B₀ kp g ∂μH := by
    have h : ∫ g, (1 : ℝ) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
        ∫ g, (1 : ℝ) * dens B₀ kp g ∂μH := conv_class hone (fun _ _ ↦ rfl)
    simpa only [one_mul] using h
  have c1 : ∫ g, sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, sc g * dens B₀ kp g ∂μH := conv_class bm_sc sc_conj
  have c2 : ∫ g, (sc g + exc B₀ g) * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, (sc g + exc B₀ g) * sc g * dens B₀ kp g ∂μH :=
    conv_class (Φ₀ := fun g ↦ (sc g + exc B₀ g) * sc g) ((bm_sc.add (bm_exc B₀)).mul bm_sc)
      (fun k g ↦ by
        show (sc (k * g * k⁻¹) + exc B₀ (k * g * k⁻¹)) * sc (k * g * k⁻¹) =
          (sc g + exc B₀ g) * sc g
        rw [sc_conj, exc_conj])
  have c3 : ∫ g, (sc g + exc B₀ g) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, (sc g + exc B₀ g) * dens B₀ kp g ∂μH :=
    conv_class (Φ₀ := fun g ↦ sc g + exc B₀ g) (bm_sc.add (bm_exc B₀)) (fun k g ↦ by
      show sc (k * g * k⁻¹) + exc B₀ (k * g * k⁻¹) = sc g + exc B₀ g
      rw [sc_conj, exc_conj])
  have c4 : ∫ g, cavg B₀ ψ g * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, ψ g * sc g * dens B₀ kp g ∂μH := conv_psi bm_sc sc_conj
  have c5 : ∫ g, cavg B₀ ψ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, ψ g * dens B₀ kp g ∂μH := by
    have h : ∫ g, cavg B₀ ψ g * (1 : ℝ) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
        ∫ g, ψ g * (1 : ℝ) * dens B₀ kp g ∂μH := conv_psi hone (fun _ _ ↦ rfl)
    simpa only [mul_one] using h
  -- the hypotheses of the folding lemma
  have hNpos : 0 < ∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH := by
    have hb : ∀ g, Real.exp (-kp) * Real.exp (-(2 * Real.sqrt (qn B₀))) ≤
        Real.exp (kp * sc g) * cw B₀ g := fun g ↦ by
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (cw_ge hB g) (Real.exp_pos _).le
        (Real.exp_pos _).le
      nlinarith [(abs_le.mp (abs_sc_le g)).1]
    have h := integral_mono (μ := μH)
      (integrable_const (Real.exp (-kp) * Real.exp (-(2 * Real.sqrt (qn B₀)))))
      (hexp.mul (bm_cw hB)).integrable hb
    simp only [integral_const, probReal_univ, one_smul] at h
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h
  have hrefl : ∀ x, 0 ≤ sc x → cavg B₀ ψ x - 2 * sc x ≤ cavg B₀ ψ (reflNeg x) :=
    fun x hx ↦ by
      have h := cavg_refl_ge hB hB1 hψm hlip x
      rwa [abs_of_nonneg hx] at h
  have hcos : ∀ x, Real.cos (Real.arccos (sc x)) = sc x := fun x ↦
    Real.cos_arccos (abs_le.mp (abs_sc_le x)).1 (abs_le.mp (abs_sc_le x)).2
  have hmod : ∀ x y, 0 ≤ sc x → 0 ≤ sc y →
      |cavg B₀ ψ x - cavg B₀ ψ y| ≤ |(sc x + exc B₀ x) - (sc y + exc B₀ y)| := by
    intro x y hx hy
    obtain ⟨vx, hvx⟩ := exists_conj_dg x
    obtain ⟨vy, hvy⟩ := exists_conj_dg y
    have hvx' : x = vx * dg (Real.arccos (sc x)) * vx⁻¹ := hvx
    have hvy' : y = vy * dg (Real.arccos (sc y)) * vy⁻¹ := hvy
    have hcx : cavg B₀ ψ x = cavg B₀ ψ (dg (Real.arccos (sc x))) := by
      have h := cavg_conj hB hψm vx (dg (Real.arccos (sc x)))
      rw [← hvx'] at h
      exact h
    have hcy : cavg B₀ ψ y = cavg B₀ ψ (dg (Real.arccos (sc y))) := by
      have h := cavg_conj hB hψm vy (dg (Real.arccos (sc y)))
      rw [← hvy'] at h
      exact h
    have hsx : 0 ≤ Real.sin (Real.arccos (sc x)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsy : 0 ≤ Real.sin (Real.arccos (sc y)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hm := meridian hB hB1 hψm hlip hsx hsy
    rw [← hcx, ← hcy, hcos x, hcos y] at hm
    have e : (sc x + exc B₀ x) - (sc y + exc B₀ y) =
        (Real.arccos (sc y) - Real.arccos (sc x)) +
          Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) := by
      unfold exc
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      ring
    rw [e]
    rcases le_total (sc y) (sc x) with h | h
    · have h1 : Real.arccos (sc x) ≤ Real.arccos (sc y) := Real.arccos_le_arccos h
      have h2 : 0 ≤ sc x ^ 2 - sc y ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      rw [abs_of_nonpos (by linarith : Real.arccos (sc x) - Real.arccos (sc y) ≤ 0),
        abs_of_nonneg h2] at hm
      rw [abs_of_nonneg (add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) h2))]
      linarith
    · have h1 : Real.arccos (sc y) ≤ Real.arccos (sc x) := Real.arccos_le_arccos h
      have h2 : sc x ^ 2 - sc y ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      rw [abs_of_nonneg (by linarith : 0 ≤ Real.arccos (sc x) - Real.arccos (sc y)),
        abs_of_nonpos h2] at hm
      have h3 : Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h2
      rw [abs_of_nonpos (by linarith : Real.arccos (sc y) - Real.arccos (sc x) +
        Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) ≤ 0)]
      linarith
  have hcomon : ∀ x y, 0 ≤ sc x → 0 ≤ sc y →
      0 ≤ (exc B₀ x - exc B₀ y) * (sc x - sc y) := by
    intro x y hx hy
    have hlipc := abs_cos_sub_cos_le (Real.arccos (sc x)) (Real.arccos (sc y))
    rw [hcos x, hcos y] at hlipc
    have e : exc B₀ x - exc B₀ y =
        (Real.arccos (sc y) - Real.arccos (sc x)) - (sc x - sc y) +
          Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) := by
      unfold exc
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      ring
    rw [e]
    rcases le_total (sc y) (sc x) with h | h
    · have h1 : Real.arccos (sc x) ≤ Real.arccos (sc y) := Real.arccos_le_arccos h
      rw [abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonpos (by linarith : Real.arccos (sc x) - Real.arccos (sc y) ≤ 0)] at hlipc
      have h2 : 0 ≤ sc x ^ 2 - sc y ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      have h3 := mul_nonneg (Real.sqrt_nonneg (qn B₀)) h2
      exact mul_nonneg (by linarith) (sub_nonneg.mpr h)
    · have h1 : Real.arccos (sc y) ≤ Real.arccos (sc x) := Real.arccos_le_arccos h
      rw [abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonneg (by linarith : 0 ≤ Real.arccos (sc x) - Real.arccos (sc y))] at hlipc
      have h2 : sc x ^ 2 - sc y ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      have h3 : Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr h)
  have hfold := fold_cov_le (μ := μH) (R := reflNeg) measurable_refl map_refl
    refl_refl (s := sc) (w := cw B₀) (H := cavg B₀ ψ) (a := exc B₀)
    (E := fun g ↦ Real.exp (kp * sc g) * cw B₀ g)
    bm_sc (bm_cw hB) (bm_cavg hB hψ) (bm_exc B₀) sc_refl (cw_refl hB1) (exc_refl B₀)
    (fun g ↦ (hcwpos g).le) hkp (fun _ ↦ rfl) hNpos hrefl hmod hcomon
  have hfold' : (∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH) *
        (∫ g, cavg B₀ ψ g * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) -
      (∫ g, cavg B₀ ψ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) *
        (∫ g, sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) ≤
      (∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH) *
          (∫ g, (sc g + exc B₀ g) * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) -
        (∫ g, (sc g + exc B₀ g) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) *
          (∫ g, sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) := hfold
  rw [c0, c1, c2, c3, c4, c5] at hfold'
  exact hfold'

end Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
