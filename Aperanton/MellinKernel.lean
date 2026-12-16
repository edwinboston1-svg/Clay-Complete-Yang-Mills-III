/-
  Aperanton/MellinKernel.lean -- THE MELLIN KERNEL `t^{ip} e^{-t} / Γ(1 + ip)` AND THE MELLIN
  OPERATOR OF A SYMMETRIC CONTRACTION SEMIGROUP: ITS NORM IS AT MOST 1.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 50
  (staked alone, `b6140a026a`, before any line of this file), row G1 of 50.6.  It is step 1 of the
  node W1 of the wall W0 staked there; the statements W0 and W1 are in `OffDiagTimeGapWall4D`.
  No datum, no family of a field theory and no lattice in this file.

  `gam p = Γ(1 + ip)`.  `mk p t = t^{ip} e^{-t} / gam p` for `t > 0`, and `0` for `t ≤ 0`.
  `IsContrSemi T`: `T (s + t) = T s ∘ T t` and `‖T t v‖ ≤ ‖v‖` for `s, t > 0`, and `t ↦ T t v`
  continuous on `t > 0`.  `IsSymm T`: `⟪T t u, v⟫ = ⟪u, T t v⟫` for `t > 0`.
  `mel T p v = ∫ mk p t • T t v dt`, the Mellin operator on a vector: for `T t = e^{-tH}` it is
  `(1 + H)^{-1-ip} v`.

  What is proved.
   The Gamma function on the line: `gam_ne_zero`; `gam_neg` (`gam (−p)` is the conjugate of
      `gam p`); `norm_gam_sq`: `‖gam p‖² = πp / sinh(πp)` for `p ≠ 0` (the reflection formula);
      `inv_norm_gam_le`: `‖gam p‖⁻¹ ≤ e^{π|p|/2}`; `norm_gam_sq_le`:
      `‖gam p‖² ≤ 4 (1 + π|p|) e^{-π|p|}`.
   The kernel: `norm_mk_of_pos`, `integrable_mk`, `integral_norm_mk` (`∫ ‖mk p t‖ dt = ‖gam p‖⁻¹`).
   G1  `norm_sq_mel`: for a symmetric contraction semigroup,
       `‖mel T p v‖² = ∫₀^∞ x e^{-x} Re⟪v, T x v⟫ dx`;  `norm_mel_le`: `‖mel T p v‖ ≤ ‖v‖`.
       The ground is `inner_mel_mel`: `⟪mel T p v, mel T p v⟫ = ∫₀^∞ x e^{-x} ⟪v, T x v⟫ dx`, by the
       convolution on the half line (`integral_posConvolution`) and the Beta integral
       `∫₀^x t^{-ip} (x − t)^{ip} dt = x Γ(1 − ip) Γ(1 + ip)`.

  Classical (the Mellin transform of a semigroup; the Beta integral).  `W = 0`; the claim is the
  build.  NOT proved here: any statement about a word, a letter or a family.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## Two inequalities of the hyperbolic sine -/

/-- `sinh y ≤ y e^y` for `y ≥ 0`. -/
lemma sinh_le_mul_exp {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.exp y := by
  rw [Real.sinh_eq]
  have h1 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 1 ≤ Real.exp y := Real.one_le_exp hy
  have h4 : 0 < Real.exp y := Real.exp_pos y
  have h5 : Real.exp y * (1 - Real.exp (-y)) ≤ Real.exp y * y :=
    mul_le_mul_of_nonneg_left (by linarith) h4.le
  have h6 : y * 1 ≤ y * Real.exp y := mul_le_mul_of_nonneg_left h3 hy
  have h7 : Real.exp y * (1 - Real.exp (-y)) = Real.exp y - 1 := by
    rw [mul_sub, mul_one, h2]
  linarith

/-- `y e^y ≤ 4 (1 + y) sinh y` for `y ≥ 0`. -/
lemma mul_exp_le_sinh {y : ℝ} (hy : 0 ≤ y) :
    y * Real.exp y ≤ 4 * (1 + y) * Real.sinh y := by
  rw [Real.sinh_eq]
  have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have h2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have h4 : (2 + y) * (y + 1) ≤ (2 + y) * Real.exp y :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : 2 * (1 + y) * Real.exp (-y) ≤ 2 * (1 + y) * 1 :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith [mul_nonneg hy hy]

/-! ## The Gamma function on the line `1 + ip` -/

/-- `Γ(1 + ip)`. -/
def gam (p : ℝ) : ℂ := Complex.Gamma (1 + (p : ℂ) * Complex.I)

lemma gam_zero : gam 0 = 1 := by
  unfold gam
  simp [Complex.Gamma_one]

lemma gam_ne_zero (p : ℝ) : gam p ≠ 0 := by
  unfold gam
  refine Complex.Gamma_ne_zero fun m h ↦ ?_
  have hre := congrArg Complex.re h
  simp at hre
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- `Γ(1 − ip)` is the conjugate of `Γ(1 + ip)`. -/
lemma gam_neg (p : ℝ) : gam (-p) = (starRingEnd ℂ) (gam p) := by
  unfold gam
  rw [← Complex.Gamma_conj]
  congr 1
  apply Complex.ext <;> simp

/-- The reflection formula on the line: `Γ(1 + ip) Γ(1 − ip) = πp / sinh(πp)`. -/
lemma gam_mul_gam_neg {p : ℝ} (hp : p ≠ 0) :
    gam p * gam (-p) = ((Real.pi * p / Real.sinh (Real.pi * p) : ℝ) : ℂ) := by
  have hz : ((p : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hp) Complex.I_ne_zero
  have h1 : gam p = ((p : ℂ) * Complex.I) * Complex.Gamma ((p : ℂ) * Complex.I) := by
    unfold gam
    rw [add_comm, Complex.Gamma_add_one _ hz]
  have h2 : gam (-p) = Complex.Gamma (1 - (p : ℂ) * Complex.I) := by
    unfold gam
    congr 1
    push_cast
    ring
  have h3 := Complex.Gamma_mul_Gamma_one_sub ((p : ℂ) * Complex.I)
  have h4 : Complex.sin ((Real.pi : ℂ) * ((p : ℂ) * Complex.I)) =
      Complex.sinh ((Real.pi : ℂ) * (p : ℂ)) * Complex.I := by
    rw [← Complex.sin_mul_I, mul_assoc]
  have hs' : Real.sinh (Real.pi * p) ≠ 0 :=
    Real.sinh_eq_zero.not.mpr (mul_ne_zero Real.pi_ne_zero hp)
  have hs : Complex.sinh ((Real.pi : ℂ) * (p : ℂ)) ≠ 0 := by
    have e : Complex.sinh ((Real.pi : ℂ) * (p : ℂ)) = ((Real.sinh (Real.pi * p) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sinh, Complex.ofReal_mul]
    rw [e]
    exact Complex.ofReal_ne_zero.mpr hs'
  rw [h1, h2, mul_assoc, h3, h4]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sinh, Complex.ofReal_mul]
  rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hs Complex.I_ne_zero) hs]
  ring

/-- `‖Γ(1 + ip)‖² = πp / sinh(πp)` for `p ≠ 0`. -/
lemma norm_gam_sq {p : ℝ} (hp : p ≠ 0) :
    ‖gam p‖ ^ 2 = Real.pi * p / Real.sinh (Real.pi * p) := by
  have h := gam_mul_gam_neg hp
  rw [gam_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- The same with `|p|`. -/
lemma norm_gam_sq_abs {p : ℝ} (hp : p ≠ 0) :
    ‖gam p‖ ^ 2 = Real.pi * |p| / Real.sinh (Real.pi * |p|) := by
  rw [norm_gam_sq hp]
  rcases abs_cases p with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, mul_neg, Real.sinh_neg, neg_div_neg_eq]

/-- `‖Γ(1 + ip)‖⁻¹ ≤ e^{π|p|/2}`. -/
lemma inv_norm_gam_le (p : ℝ) : ‖gam p‖⁻¹ ≤ Real.exp (Real.pi * |p| / 2) := by
  by_cases hp : p = 0
  · subst hp
    rw [gam_zero]
    simp
  · have hy : 0 < Real.pi * |p| := mul_pos Real.pi_pos (abs_pos.mpr hp)
    have hsh : 0 < Real.sinh (Real.pi * |p|) := Real.sinh_pos_iff.mpr hy
    have hle : Real.sinh (Real.pi * |p|) ≤ Real.pi * |p| * Real.exp (Real.pi * |p|) :=
      sinh_le_mul_exp hy.le
    have e2 : (Real.exp (Real.pi * |p| / 2)) ^ 2 = Real.exp (Real.pi * |p|) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h1 : (‖gam p‖⁻¹) ^ 2 ≤ (Real.exp (Real.pi * |p| / 2)) ^ 2 := by
      rw [e2, inv_pow, norm_gam_sq_abs hp, inv_div, div_le_iff₀ hy]
      exact hle.trans_eq (mul_comm _ _)
    exact (abs_le_of_sq_le_sq' h1 (Real.exp_pos _).le).2

/-- `‖Γ(1 + ip)‖² ≤ 4 (1 + π|p|) e^{−π|p|}`. -/
lemma norm_gam_sq_le (p : ℝ) :
    ‖gam p‖ ^ 2 ≤ 4 * (1 + Real.pi * |p|) * Real.exp (-(Real.pi * |p|)) := by
  by_cases hp : p = 0
  · subst hp
    rw [gam_zero]
    simp
  · have hy : 0 < Real.pi * |p| := mul_pos Real.pi_pos (abs_pos.mpr hp)
    have hsh : 0 < Real.sinh (Real.pi * |p|) := Real.sinh_pos_iff.mpr hy
    have hle := mul_exp_le_sinh hy.le
    have hee : Real.exp (Real.pi * |p|) * Real.exp (-(Real.pi * |p|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hen : 0 < Real.exp (-(Real.pi * |p|)) := Real.exp_pos _
    rw [norm_gam_sq_abs hp, div_le_iff₀ hsh]
    have h2 : Real.pi * |p| * Real.exp (Real.pi * |p|) * Real.exp (-(Real.pi * |p|)) ≤
        4 * (1 + Real.pi * |p|) * Real.sinh (Real.pi * |p|) * Real.exp (-(Real.pi * |p|)) :=
      mul_le_mul_of_nonneg_right hle hen.le
    have h3 : Real.pi * |p| * Real.exp (Real.pi * |p|) * Real.exp (-(Real.pi * |p|)) =
        Real.pi * |p| := by
      rw [mul_assoc, hee, mul_one]
    linarith

/-! ## The kernel -/

/-- **THE MELLIN KERNEL** `t^{ip} e^{−t} / Γ(1 + ip)` on `t > 0`, and `0` for `t ≤ 0`. -/
def mk (p t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ ((p : ℂ) * Complex.I) * Complex.exp (-(t : ℂ)) / gam p else 0

lemma mk_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    mk p t = (t : ℂ) ^ ((p : ℂ) * Complex.I) * Complex.exp (-(t : ℂ)) / gam p := by
  simp only [mk, ht, ite_true]

lemma mk_of_nonpos (p : ℝ) {t : ℝ} (ht : t ≤ 0) : mk p t = 0 := by
  simp only [mk, not_lt.mpr ht, ite_false]

lemma norm_mk_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖mk p t‖ = Real.exp (-t) * ‖gam p‖⁻¹ := by
  rw [mk_of_pos p ht, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_exp]
  simp [div_eq_mul_inv]

/-- The norm of the kernel, as an indicator. -/
lemma norm_mk_eq (p t : ℝ) :
    ‖mk p t‖ = (Set.Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-s) * ‖gam p‖⁻¹) t := by
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht), norm_mk_of_pos p ht]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht),
      mk_of_nonpos p (not_lt.mp ht), norm_zero]

lemma norm_mk_le (p t : ℝ) : ‖mk p t‖ ≤ ‖gam p‖⁻¹ := by
  by_cases ht : 0 < t
  · rw [norm_mk_of_pos p ht]
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) h1
  · rw [mk_of_nonpos p (not_lt.mp ht), norm_zero]
    exact inv_nonneg.mpr (norm_nonneg _)

lemma measurable_mk (p : ℝ) : Measurable (mk p) := by
  unfold mk
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact ((Complex.measurable_ofReal.pow_const _).mul
    (Complex.measurable_exp.comp Complex.measurable_ofReal.neg)).div_const _

lemma integrable_norm_mk (p : ℝ) : Integrable (fun t ↦ ‖mk p t‖) := by
  have h0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * ‖gam p‖⁻¹) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mul_const _
  have h : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-s) * ‖gam p‖⁻¹)) :=
    h0.integrable_indicator measurableSet_Ioi
  have e : (fun t ↦ ‖mk p t‖) =
      (Set.Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-s) * ‖gam p‖⁻¹) :=
    funext fun t ↦ norm_mk_eq p t
  rw [e]
  exact h

lemma integrable_mk (p : ℝ) : Integrable (mk p) :=
  (integrable_norm_mk p).mono' (measurable_mk p).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ le_refl _)

/-- The `L¹` norm of the kernel is `‖Γ(1 + ip)‖⁻¹`. -/
lemma integral_norm_mk (p : ℝ) : ∫ t, ‖mk p t‖ = ‖gam p‖⁻¹ := by
  have e : (fun t ↦ ‖mk p t‖) =
      (Set.Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-s) * ‖gam p‖⁻¹) :=
    funext fun t ↦ norm_mk_eq p t
  rw [e, integral_indicator measurableSet_Ioi, integral_mul_const, integral_exp_neg_Ioi_zero,
    one_mul]

/-! ## Contraction semigroups and the Mellin operator -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A contraction semigroup for `t > 0`, continuous on every vector. -/
structure IsContrSemi (T : ℝ → K →L[ℂ] K) : Prop where
  add : ∀ {s t : ℝ}, 0 < s → 0 < t → T (s + t) = (T s).comp (T t)
  norm_le : ∀ {t : ℝ}, 0 < t → ∀ v : K, ‖T t v‖ ≤ ‖v‖
  cont : ∀ v : K, ContinuousOn (fun t : ℝ ↦ T t v) (Set.Ioi 0)

/-- The semigroup is symmetric. -/
def IsSymm (T : ℝ → K →L[ℂ] K) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ u v : K, inner ℂ (T t u) v = inner ℂ u (T t v)

/-- **THE MELLIN OPERATOR ON A VECTOR**: `mel T p v = ∫ mk p t • T t v dt`. -/
def mel (T : ℝ → K →L[ℂ] K) (p : ℝ) (v : K) : K := ∫ t : ℝ, mk p t • T t v

/-- The integrand of the Mellin operator, on the half line. -/
lemma integrableOn_mel (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (p : ℝ) (v : K) :
    IntegrableOn (fun t : ℝ ↦ mk p t • T t v) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ mk p t • T t v)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((measurable_mk p).aestronglyMeasurable).smul
      ((hT.cont v).aestronglyMeasurable measurableSet_Ioi)
  have hb : IntegrableOn (fun t : ℝ ↦ ‖mk p t‖ * ‖v‖) (Set.Ioi 0) :=
    ((integrable_norm_mk p).mul_const _).integrableOn
  refine Integrable.mono' hb hm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hT.norm_le ht v) (norm_nonneg _)

/-- The integrand of the Mellin operator vanishes off the half line. -/
lemma mel_integrand_eq_indicator (T : ℝ → K →L[ℂ] K) (p : ℝ) (v : K) :
    (fun t : ℝ ↦ mk p t • T t v) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ mk p t • T t v) := by
  funext t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht),
      mk_of_nonpos p (not_lt.mp ht), zero_smul]

lemma integrable_mel (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (p : ℝ) (v : K) :
    Integrable (fun t : ℝ ↦ mk p t • T t v) := by
  rw [mel_integrand_eq_indicator T p v]
  exact (integrableOn_mel T hT p v).integrable_indicator measurableSet_Ioi

lemma mel_eq_setIntegral (T : ℝ → K →L[ℂ] K) (p : ℝ) (v : K) :
    mel T p v = ∫ t in Set.Ioi (0 : ℝ), mk p t • T t v := by
  have h : mel T p v =
      ∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ mk p t • T t v) t := by
    unfold mel
    exact congrArg (fun f : ℝ → K ↦ ∫ t, f t) (mel_integrand_eq_indicator T p v)
  rw [h, integral_indicator measurableSet_Ioi]

/-- The a-priori bound of the Mellin operator: the `L¹` norm of the kernel. -/
lemma norm_mel_le_apriori (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (p : ℝ) (v : K) :
    ‖mel T p v‖ ≤ ‖gam p‖⁻¹ * ‖v‖ := by
  rw [mel_eq_setIntegral]
  have hb : IntegrableOn (fun t : ℝ ↦ ‖mk p t‖ * ‖v‖) (Set.Ioi 0) :=
    ((integrable_norm_mk p).mul_const _).integrableOn
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), mk p t • T t v‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖mk p t‖ * ‖v‖ := by
    refine norm_integral_le_of_norm_le hb ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hT.norm_le ht v) (norm_nonneg _)
  have h2 : ∫ t in Set.Ioi (0 : ℝ), ‖mk p t‖ * ‖v‖ ≤ ∫ t, ‖mk p t‖ * ‖v‖ :=
    setIntegral_le_integral ((integrable_norm_mk p).mul_const _)
      (Eventually.of_forall fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h3 : ∫ t, ‖mk p t‖ * ‖v‖ = ‖gam p‖⁻¹ * ‖v‖ := by
    rw [integral_mul_const, integral_norm_mk]
  exact (h1.trans h2).trans h3.le

/-! ## G1. The norm of the Mellin operator -/

/-- The inner product as a continuous map, linear over `ℝ` in both places. -/
def innerR : K →L[ℝ] K →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : K ↦ inner ℂ u v)
      (fun u u' v ↦ inner_add_left u u' v)
      (fun (c : ℝ) u v ↦ by
        show inner ℂ (c • u) v = c • inner ℂ u v
        rw [Complex.real_smul, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal])
      (fun u v v' ↦ inner_add_right u v v')
      (fun (c : ℝ) u v ↦ by
        show inner ℂ u (c • v) = c • inner ℂ u v
        rw [Complex.real_smul, ← Complex.coe_smul, inner_smul_right]))
    1 (fun u v ↦ by
      rw [one_mul]
      exact norm_inner_le_norm u v)

lemma innerR_apply (u v : K) : innerR u v = inner ℂ u v := rfl

/-- The conjugate of the kernel. -/
lemma conj_mk (p : ℝ) {t : ℝ} (ht : 0 < t) :
    (starRingEnd ℂ) (mk p t) =
      (t : ℂ) ^ (-((p : ℂ) * Complex.I)) * Complex.exp (-(t : ℂ)) / gam (-p) := by
  rw [mk_of_pos p ht, map_div₀, map_mul, gam_neg]
  have harg : ((t : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]
    exact Real.pi_ne_zero.symm
  have h1 : (starRingEnd ℂ) ((t : ℂ) ^ ((p : ℂ) * Complex.I)) =
      (t : ℂ) ^ (-((p : ℂ) * Complex.I)) := by
    have h := Complex.cpow_conj (t : ℂ) ((p : ℂ) * Complex.I) harg
    rw [Complex.conj_ofReal] at h
    rw [← h]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h2 : (starRingEnd ℂ) (Complex.exp (-(t : ℂ))) = Complex.exp (-(t : ℂ)) := by
    rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  rw [h1, h2]

/-- The Beta integral of the two kernels: `∫₀^x conj(mk p t) · mk p (x − t) dt = x e^{−x}`. -/
lemma intervalIntegral_conj_mk_mul_mk (p : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, (starRingEnd ℂ) (mk p t) * mk p (x - t) =
      ((x * Real.exp (-x) : ℝ) : ℂ) := by
  have hg1 := gam_ne_zero p
  have hg2 := gam_ne_zero (-p)
  -- the integrand, almost everywhere on the interval
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc 0 x →
      (starRingEnd ℂ) (mk p t) * mk p (x - t) =
        (Complex.exp (-(x : ℂ)) / (gam (-p) * gam p)) *
          ((t : ℂ) ^ ((1 - (p : ℂ) * Complex.I) - 1) *
            ((x : ℂ) - (t : ℂ)) ^ ((1 + (p : ℂ) * Complex.I) - 1)) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := by
      have h0 : (volume : Measure ℝ) {x} = 0 := Real.volume_singleton
      exact compl_mem_ae_iff.mpr h0
    filter_upwards [hne] with t htx ht
    rw [Set.uIoc_of_le hx.le] at ht
    have ht0 : 0 < t := ht.1
    have htx' : 0 < x - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htx)
    rw [conj_mk p ht0, mk_of_pos p htx']
    have e1 : (1 - (p : ℂ) * Complex.I) - 1 = -((p : ℂ) * Complex.I) := by ring
    have e2 : (1 + (p : ℂ) * Complex.I) - 1 = (p : ℂ) * Complex.I := by ring
    have e3 : Complex.exp (-(t : ℂ)) * Complex.exp (-((x - t : ℝ) : ℂ)) =
        Complex.exp (-(x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e4 : ((x - t : ℝ) : ℂ) = (x : ℂ) - (t : ℂ) := Complex.ofReal_sub x t
    rw [e1, e2, ← e3, e4]
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_left_inj' (mul_ne_zero hg2 hg1)]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    Complex.betaIntegral_scaled _ _ hx]
  have hB : Complex.Gamma (1 - (p : ℂ) * Complex.I) * Complex.Gamma (1 + (p : ℂ) * Complex.I) =
      Complex.Gamma ((1 - (p : ℂ) * Complex.I) + (1 + (p : ℂ) * Complex.I)) *
        Complex.betaIntegral (1 - (p : ℂ) * Complex.I) (1 + (p : ℂ) * Complex.I) :=
    Complex.Gamma_mul_Gamma_eq_betaIntegral (by simp) (by simp)
  have h2 : (1 - (p : ℂ) * Complex.I) + (1 + (p : ℂ) * Complex.I) = ((1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have hG2 : Complex.Gamma (((1 : ℕ) : ℂ) + 1) = 1 := by
    rw [Complex.Gamma_nat_eq_factorial]
    simp
  rw [h2, hG2, one_mul] at hB
  have hgm : gam (-p) = Complex.Gamma (1 - (p : ℂ) * Complex.I) := by
    unfold gam
    congr 1
    push_cast
    ring
  have hpow : (x : ℂ) ^ ((1 - (p : ℂ) * Complex.I) + (1 + (p : ℂ) * Complex.I) - 1) = (x : ℂ) := by
    have e : (1 - (p : ℂ) * Complex.I) + (1 + (p : ℂ) * Complex.I) - 1 = 1 := by ring
    rw [e, Complex.cpow_one]
  rw [hpow, ← hB, ← hgm]
  have hgp : Complex.Gamma (1 + (p : ℂ) * Complex.I) = gam p := rfl
  rw [hgp]
  have hex : Complex.exp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hex]
  have hgg : gam (-p) * gam p ≠ 0 := mul_ne_zero hg2 hg1
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, div_self hgg, mul_one]
  push_cast
  ring

/-- **THE GRAM OF THE MELLIN OPERATOR** of a symmetric contraction semigroup:
`⟪mel T p v, mel T p v⟫ = ∫₀^∞ x e^{−x} ⟪v, T x v⟫ dx`. -/
theorem inner_mel_mel {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (p : ℝ) (v : K) :
    inner ℂ (mel T p v) (mel T p v) =
      ∫ x in Set.Ioi (0 : ℝ), ((x * Real.exp (-x) : ℝ) : ℂ) * inner ℂ v (T x v) := by
  have hf := integrableOn_mel T hT p v
  have hconv : ∫ x in Set.Ioi (0 : ℝ), ∫ t in (0 : ℝ)..x,
      innerR (mk p t • T t v) (mk p (x - t) • T (x - t) v) =
        innerR (mel T p v) (mel T p v) := by
    have h := integral_posConvolution (μ := volume) (ν := volume) hf hf (innerR (K := K))
    rw [mel_eq_setIntegral]
    exact h
  show innerR (mel T p v) (mel T p v) = _
  rw [← hconv]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  show ∫ t in (0 : ℝ)..x, innerR (mk p t • T t v) (mk p (x - t) • T (x - t) v) =
    ((x * Real.exp (-x) : ℝ) : ℂ) * inner ℂ v (T x v)
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc 0 x →
      innerR (mk p t • T t v) (mk p (x - t) • T (x - t) v) =
        ((starRingEnd ℂ) (mk p t) * mk p (x - t)) * inner ℂ v (T x v) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ x := by
      have h0 : (volume : Measure ℝ) {x} = 0 := Real.volume_singleton
      exact compl_mem_ae_iff.mpr h0
    filter_upwards [hne] with t htx ht
    rw [Set.uIoc_of_le hx0.le] at ht
    have ht0 : 0 < t := ht.1
    have htx' : 0 < x - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htx)
    rw [innerR_apply, inner_smul_left, inner_smul_right, hS ht0]
    have hsum : T t (T (x - t) v) = T x v := by
      have h := hT.add ht0 htx'
      rw [add_sub_cancel] at h
      rw [h]
      rfl
    rw [hsum]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const,
    intervalIntegral_conj_mk_mul_mk p hx0]

/-- The integrand of the Gram of the Mellin operator is integrable on the half line. -/
lemma integrableOn_gram_integrand {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (v : K) :
    IntegrableOn (fun x : ℝ ↦ ((x * Real.exp (-x) : ℝ) : ℂ) * inner ℂ v (T x v)) (Set.Ioi 0) := by
  have hG : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  have hb : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1) * ‖v‖ ^ 2) (Set.Ioi 0) :=
    hG.mul_const _
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ ((x * Real.exp (-x) : ℝ) : ℂ) * inner ℂ v (T x v))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Continuous fun x : ℝ ↦ ((x * Real.exp (-x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_id.mul (Real.continuous_exp.comp continuous_neg))
    have h2 : ContinuousOn (fun x : ℝ ↦ inner ℂ v (T x v)) (Set.Ioi 0) :=
      continuousOn_const.inner (hT.cont v)
    exact (h1.continuousOn.mul h2).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hb hm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
  have hx0 : 0 < x := hx
  have e1 : x ^ ((2 : ℝ) - 1) = x := by
    have : ((2 : ℝ) - 1) = 1 := by norm_num
    rw [this, Real.rpow_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le), e1]
  have h3 : ‖inner ℂ v (T x v)‖ ≤ ‖v‖ ^ 2 := by
    refine (norm_inner_le_norm v (T x v)).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hT.norm_le hx0 v) (norm_nonneg _)
  calc x * Real.exp (-x) * ‖inner ℂ v (T x v)‖ ≤ x * Real.exp (-x) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hx0.le (Real.exp_pos _).le)
    _ = Real.exp (-x) * x * ‖v‖ ^ 2 := by ring

/-- `∫₀^∞ x e^{−x} dx = 1`. -/
lemma integral_mul_exp_neg : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) = 1 := by
  rw [← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2), Real.Gamma_two]

/-- **G1: THE NORM OF THE MELLIN OPERATOR**, as an integral:
`‖mel T p v‖² = ∫₀^∞ x e^{−x} Re⟪v, T x v⟫ dx`. -/
theorem norm_sq_mel {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (p : ℝ) (v : K) :
    ‖mel T p v‖ ^ 2 =
      ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x) * (inner ℂ v (T x v)).re := by
  have h := inner_mel_mel hT hS p v
  have h1 : (inner ℂ (mel T p v) (mel T p v)).re = ‖mel T p v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, h]
  have hre := Complex.reCLM.integral_comp_comm (integrableOn_gram_integrand hT v)
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  show (((x * Real.exp (-x) : ℝ) : ℂ) * inner ℂ v (T x v)).re =
    x * Real.exp (-x) * (inner ℂ v (T x v)).re
  rw [Complex.re_ofReal_mul]

/-- **G1: THE MELLIN OPERATOR OF A SYMMETRIC CONTRACTION SEMIGROUP HAS NORM AT MOST 1.** -/
theorem norm_mel_le {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (p : ℝ) (v : K) :
    ‖mel T p v‖ ≤ ‖v‖ := by
  have h := inner_mel_mel hT hS p v
  have h1 : inner ℂ (mel T p v) (mel T p v) = ((‖mel T p v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hG : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1) * ‖v‖ ^ 2) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)).mul_const _
  have hbd : ‖∫ x in Set.Ioi (0 : ℝ), ((x * Real.exp (-x) : ℝ) : ℂ) * inner ℂ v (T x v)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((2 : ℝ) - 1) * ‖v‖ ^ 2 := by
    refine norm_integral_le_of_norm_le hG ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x := hx
    have e1 : x ^ ((2 : ℝ) - 1) = x := by
      have : ((2 : ℝ) - 1) = 1 := by norm_num
      rw [this, Real.rpow_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le), e1]
    have h3 : ‖inner ℂ v (T x v)‖ ≤ ‖v‖ ^ 2 := by
      refine (norm_inner_le_norm v (T x v)).trans ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hT.norm_le hx0 v) (norm_nonneg _)
    calc x * Real.exp (-x) * ‖inner ℂ v (T x v)‖ ≤ x * Real.exp (-x) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hx0.le (Real.exp_pos _).le)
      _ = Real.exp (-x) * x * ‖v‖ ^ 2 := by ring
  rw [integral_mul_const, integral_mul_exp_neg, one_mul] at hbd
  rw [← h, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbd
  exact (abs_le_of_sq_le_sq' hbd (norm_nonneg v)).2

end

end Aperanton.MellinGap

#print axioms Aperanton.MellinGap.inv_norm_gam_le
#print axioms Aperanton.MellinGap.norm_gam_sq_le
#print axioms Aperanton.MellinGap.integral_norm_mk
#print axioms Aperanton.MellinGap.norm_mel_le_apriori
#print axioms Aperanton.MellinGap.inner_mel_mel
#print axioms Aperanton.MellinGap.norm_sq_mel
#print axioms Aperanton.MellinGap.norm_mel_le
