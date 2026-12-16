/-
  Aperanton/MellinInversion.lean -- THE INVERSION OF THE MELLIN TRANSFORM OF A WORD: IN ONE GAP,
  AND IN EVERY GAP AT ONCE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 50
  (staked alone, `b6140a026a`, before any line of this file), rows G2 and G6 of 50.6.  It is step 3
  of the node W1 of the wall W0 staked there; rows G1 and G3 to G5 are in `MellinKernel` and
  `MellinDoubling`.  No datum, no family of a field theory and no lattice in this file.

  `expWt δ k p = (1 + |p|)^k e^{-δ|p|}`, the weight of every bound here.
  `invKer q z = (2π)⁻¹ Γ(1 + iq) z^{-1-iq}`, the kernel of the inverse transform in one gap;
  `invKerN r p ζ = ∏ invKer (p j) (ζ j)`.  `melL T hT p`: the Mellin operator as a continuous
  linear map.

  What is proved.
   The weight: `integral_exp_neg_mul_abs` (`∫ e^{-c|p|} dp = 2/c`), `expWt_le`, `integrable_expWt`,
      `integral_expWt_le`.
   The Gamma function on the line: `continuous_gam`; `norm_gam_le_expWt`:
      `‖gam p‖ ≤ 2π (1 + |p|) e^{-(π/2)|p|}`.
   The kernels in the exponent: `continuous_mk_left`, `continuous_mel`,
      `continuous_integral_kerN_smul`, `WordSystem.continuous_phi` (the transform of a word is
      continuous in the exponents).
   The inverse kernel: `abs_arg_le` (`|arg z| ≤ π/2 − Re z/|z|` on the right half-plane),
      `norm_invKer_le`: `‖invKer q z‖ ≤ |z|⁻¹ (1 + |q|) e^{-(Re z/|z|)|q|}`.
   G2  `mel_inversion`: for a symmetric contraction semigroup and `t > 0`,
       `e^{-t} T t v = ∫ invKer p t • mel T p v dp`, with `integrable_invKer_smul_mel`; by
       Mathlib's Mellin inversion at `σ = 1` for `s ↦ e^{-s} T s v`, whose transform on the line is
       `gam p • mel T p v`, integrable in `p` by G1.
   The bound of G4 as a product over the gaps: `WordSystem.norm_invKerN_smul_phi_le`,
      `WordSystem.integrable_invKerN_smul_phi` (for exponents `ζ` in the product of right
      half-planes).
   G6  `WordSystem.inversion`: under the laws, the identity of the adjoint, the symmetry, the
       growth and the density of the span of the vectors `vec P`: at gaps `t_j > 0`,
       `e^{-Σ t_j} vec (wg r a t) = ∫ invKerN r p t • Phi r a p dp`.

  Classical (the Mellin inversion; Fubini in the exponents).  `W = 0`; the claim is the build.
  NOT proved here: the continuation (G7), the known answer and the live sides (G8, G9, G1′), any
  statement about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinDoubling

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

/-! ## The weight `(1 + |p|)^k e^{-δ|p|}` -/

/-- `∫ e^{-c|p|} dp = 2/c`. -/
lemma integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ p : ℝ, Real.exp (-(c * |p|)) = 2 / c := by
  have h : ∫ p : ℝ, Real.exp (-(c * |p|)) = 2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) :=
    integral_comp_abs (f := fun x : ℝ ↦ Real.exp (-(c * x)))
  have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) = 1 / c := by
    have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := c) one_pos hc
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h2
    exact h2
  rw [h, h1]
  ring

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ ↦ Real.exp (-(c * |p|))) := by
  by_contra h
  have h1 := integral_undef h
  rw [integral_exp_neg_mul_abs hc] at h1
  have h2 : (2 : ℝ) / c ≠ 0 := by positivity
  exact h2 h1

/-- The weight `(1 + |p|)^k e^{-δ|p|}`. -/
def expWt (δ : ℝ) (k : ℕ) (p : ℝ) : ℝ := (1 + |p|) ^ k * Real.exp (-(δ * |p|))

lemma expWt_nonneg (δ : ℝ) (k : ℕ) (p : ℝ) : 0 ≤ expWt δ k p := by
  unfold expWt
  positivity

lemma continuous_expWt (δ : ℝ) (k : ℕ) : Continuous (fun p : ℝ ↦ expWt δ k p) := by
  show Continuous fun p : ℝ ↦ (1 + |p|) ^ k * Real.exp (-(δ * |p|))
  exact ((continuous_const.add continuous_abs).pow k).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg)

lemma expWt_mul_pow (δ : ℝ) (k m : ℕ) (p : ℝ) :
    expWt δ k p * (1 + |p|) ^ m = expWt δ (k + m) p := by
  unfold expWt
  rw [pow_add]
  ring

/-- The weight is at most a constant times `e^{-(δ/2)|p|}`. -/
lemma expWt_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (p : ℝ) :
    expWt δ k p ≤
      (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2) * Real.exp (-(δ / 2 * |p|)) := by
  unfold expWt
  have hy : 0 ≤ δ / 2 * (1 + |p|) := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy k
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hk] at h1
  have h2δ : δ * 2 ≠ 0 := by positivity
  have e : 2 / δ * (δ / 2 * (1 + |p|)) = 1 + |p| := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm 2 δ, div_self h2δ, one_mul]
  have h3 : (1 + |p|) ^ k = (2 / δ) ^ k * (δ / 2 * (1 + |p|)) ^ k := by
    rw [← mul_pow, e]
  have h2 : (1 + |p|) ^ k ≤
      (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2 * (1 + |p|)) := by
    rw [h3]
    calc (2 / δ) ^ k * (δ / 2 * (1 + |p|)) ^ k
        ≤ (2 / δ) ^ k * (Real.exp (δ / 2 * (1 + |p|)) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2 * (1 + |p|)) := by ring
  have h4 : Real.exp (δ / 2 * (1 + |p|)) * Real.exp (-(δ * |p|)) =
      Real.exp (δ / 2) * Real.exp (-(δ / 2 * |p|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (1 + |p|) ^ k * Real.exp (-(δ * |p|))
      ≤ (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2 * (1 + |p|)) *
          Real.exp (-(δ * |p|)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (2 / δ) ^ k *
          (Real.exp (δ / 2 * (1 + |p|)) * Real.exp (-(δ * |p|))) := by ring
    _ = (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2) * Real.exp (-(δ / 2 * |p|)) := by
        rw [h4]
        ring

lemma integrable_expWt {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Integrable (fun p : ℝ ↦ expWt δ k p) := by
  have hb : Integrable (fun p : ℝ ↦
      (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2) * Real.exp (-(δ / 2 * |p|))) :=
    (integrable_exp_neg_mul_abs (half_pos hδ)).const_mul _
  refine hb.mono' (continuous_expWt δ k).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (expWt_nonneg δ k p)]
  exact expWt_le hδ k p

/-- The integral of the weight. -/
lemma integral_expWt_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∫ p : ℝ, expWt δ k p ≤
      (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2) * (2 / (δ / 2)) := by
  have hb : Integrable (fun p : ℝ ↦
      (k.factorial : ℝ) * (2 / δ) ^ k * Real.exp (δ / 2) * Real.exp (-(δ / 2 * |p|))) :=
    (integrable_exp_neg_mul_abs (half_pos hδ)).const_mul _
  have h := integral_mono (integrable_expWt hδ k) hb (fun p ↦ expWt_le hδ k p)
  rw [integral_const_mul, integral_exp_neg_mul_abs (half_pos hδ)] at h
  exact h

/-! ## The Gamma function on the line: continuity and decay -/

lemma continuous_gam : Continuous gam := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have h1 : ContinuousAt Complex.Gamma (1 + (p : ℂ) * Complex.I) := by
    refine (Complex.differentiableAt_Gamma _ fun m ↦ ?_).continuousAt
    intro h
    have hre : (1 : ℝ) = -(m : ℝ) := by simpa using congrArg Complex.re h
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h2 : Continuous fun q : ℝ ↦ 1 + (q : ℂ) * Complex.I := by fun_prop
  show ContinuousAt (fun q : ℝ ↦ Complex.Gamma (1 + (q : ℂ) * Complex.I)) p
  exact ContinuousAt.comp (g := Complex.Gamma) (f := fun q : ℝ ↦ 1 + (q : ℂ) * Complex.I)
    (x := p) h1 h2.continuousAt

/-- `‖gam p‖ ≤ 2 (1 + π|p|) e^{-π|p|/2}`. -/
lemma norm_gam_le (p : ℝ) :
    ‖gam p‖ ≤ 2 * (1 + Real.pi * |p|) * Real.exp (-(Real.pi * |p| / 2)) := by
  have hx : 0 ≤ Real.pi * |p| := mul_nonneg Real.pi_pos.le (abs_nonneg p)
  have h1 := norm_gam_sq_le p
  have he : Real.exp (-(Real.pi * |p| / 2)) ^ 2 = Real.exp (-(Real.pi * |p|)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : ‖gam p‖ ^ 2 ≤
      (2 * (1 + Real.pi * |p|) * Real.exp (-(Real.pi * |p| / 2))) ^ 2 := by
    refine h1.trans ?_
    rw [mul_pow, mul_pow, he]
    have h3 : 1 + Real.pi * |p| ≤ (1 + Real.pi * |p|) ^ 2 := by nlinarith
    have h4 : 0 ≤ Real.exp (-(Real.pi * |p|)) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- `‖gam p‖ ≤ 2π (1 + |p|) e^{-(π/2)|p|}`. -/
lemma norm_gam_le_expWt (p : ℝ) : ‖gam p‖ ≤ 2 * Real.pi * expWt (Real.pi / 2) 1 p := by
  refine (norm_gam_le p).trans ?_
  unfold expWt
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : 1 + Real.pi * |p| ≤ Real.pi * (1 + |p|) := by nlinarith [abs_nonneg p]
  have e : Real.exp (-(Real.pi * |p| / 2)) = Real.exp (-(Real.pi / 2 * |p|)) := by
    congr 1
    ring
  rw [e, pow_one]
  calc 2 * (1 + Real.pi * |p|) * Real.exp (-(Real.pi / 2 * |p|))
      ≤ 2 * (Real.pi * (1 + |p|)) * Real.exp (-(Real.pi / 2 * |p|)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (Real.exp_pos _).le
    _ = 2 * Real.pi * ((1 + |p|) * Real.exp (-(Real.pi / 2 * |p|))) := by ring

/-! ## The kernels are continuous in the exponent -/

lemma continuous_mk_left (t : ℝ) : Continuous (fun p : ℝ ↦ mk p t) := by
  by_cases ht : 0 < t
  · have h : (fun p : ℝ ↦ mk p t) =
        fun p : ℝ ↦ (t : ℂ) ^ ((p : ℂ) * Complex.I) * Complex.exp (-(t : ℂ)) / gam p :=
      funext fun p ↦ mk_of_pos p ht
    rw [h]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h1 : Continuous fun p : ℝ ↦ (t : ℂ) ^ ((p : ℂ) * Complex.I) :=
      Continuous.const_cpow (by fun_prop) (Or.inl ht0)
    exact (h1.mul continuous_const).div continuous_gam fun p ↦ gam_ne_zero p
  · have h : (fun p : ℝ ↦ mk p t) = fun _ ↦ (0 : ℂ) :=
      funext fun p ↦ mk_of_nonpos p (not_lt.mp ht)
    rw [h]
    exact continuous_const

lemma norm_mk_eq_mul (p t : ℝ) : ‖mk p t‖ = ‖gam p‖⁻¹ * ‖mk 0 t‖ := by
  by_cases ht : 0 < t
  · rw [norm_mk_of_pos p ht, norm_mk_of_pos 0 ht, gam_zero, norm_one, inv_one, mul_one, mul_comm]
  · rw [mk_of_nonpos p (not_lt.mp ht), mk_of_nonpos 0 (not_lt.mp ht), norm_zero, mul_zero]

lemma norm_kerN_eq_mul (r : ℕ) (p t : Fin r → ℝ) :
    ‖kerN r p t‖ = (∏ j, ‖gam (p j)‖⁻¹) * ‖kerN r 0 t‖ := by
  rw [norm_kerN, norm_kerN, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ norm_mk_eq_mul (p j) (t j)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The Mellin operator on a vector is continuous in the exponent. -/
lemma continuous_mel {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (v : K) :
    Continuous (fun p : ℝ ↦ mel T p v) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (Real.pi * (|p₀| + 1) / 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (Real.exp_pos _).le
  show ContinuousAt (fun p : ℝ ↦ ∫ t : ℝ, mk p t • T t v) p₀
  refine continuousAt_of_dominated (bound := fun t ↦ M * ‖mk 0 t‖ * ‖v‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p ↦ (integrable_mel T hT p v).aestronglyMeasurable
  · have hopen : IsOpen {p : ℝ | |p| < |p₀| + 1} := isOpen_lt continuous_abs continuous_const
    have hmem : p₀ ∈ {p : ℝ | |p| < |p₀| + 1} := by
      show |p₀| < |p₀| + 1
      linarith
    filter_upwards [hopen.mem_nhds hmem] with p hp
    refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : 0 < t
    · rw [norm_smul, norm_mk_eq_mul]
      have h1 : ‖gam p‖⁻¹ ≤ M := by
        refine (inv_norm_gam_le p).trans ?_
        rw [hM]
        refine Real.exp_le_exp.mpr ?_
        have hp' : |p| ≤ |p₀| + 1 := le_of_lt hp
        linarith [mul_le_mul_of_nonneg_left hp' Real.pi_pos.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (hT.norm_le ht v)
        (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    · rw [mk_of_nonpos p (not_lt.mp ht), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 (norm_nonneg _)) (norm_nonneg _)
  · exact ((integrable_norm_mk 0).const_mul M).mul_const ‖v‖
  · exact Eventually.of_forall fun t ↦
      ((continuous_mk_left t).smul continuous_const).continuousAt

/-- The kernel in every gap against a bounded continuous function is continuous in the
exponents. -/
lemma continuous_integral_kerN_smul {r : ℕ} {g : (Fin r → ℝ) → K}
    (hc : ContinuousOn g (orthant r)) {C : ℝ} (hb : ∀ t ∈ orthant r, ‖g t‖ ≤ C) :
    Continuous (fun p : Fin r → ℝ ↦ ∫ t : Fin r → ℝ, kerN r p t • g t) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (Real.pi * ((∑ j, |p₀ j|) + 1) / 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (Real.exp_pos _).le
  refine continuousAt_of_dominated (bound := fun t ↦ M * ‖kerN r 0 t‖ * |C|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p ↦ (integrable_kerN_smul p hc hb).aestronglyMeasurable
  · have hopen : IsOpen {p : Fin r → ℝ | ∑ j, |p j| < (∑ j, |p₀ j|) + 1} :=
      isOpen_lt (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).abs) continuous_const
    have hmem : p₀ ∈ {p : Fin r → ℝ | ∑ j, |p j| < (∑ j, |p₀ j|) + 1} := by
      show ∑ j, |p₀ j| < (∑ j, |p₀ j|) + 1
      linarith
    filter_upwards [hopen.mem_nhds hmem] with p hp
    refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ orthant r
    · rw [norm_smul, norm_kerN_eq_mul]
      have h1 : ∏ j, ‖gam (p j)‖⁻¹ ≤ M := by
        refine (prod_inv_norm_gam_le p).trans ?_
        rw [hM]
        refine Real.exp_le_exp.mpr ?_
        have hp' : ∑ j, |p j| ≤ (∑ j, |p₀ j|) + 1 := le_of_lt hp
        linarith [mul_le_mul_of_nonneg_left hp' Real.pi_pos.le]
      have h2 : ‖g t‖ ≤ |C| := (hb t ht).trans (le_abs_self C)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
        (mul_nonneg hM0 (norm_nonneg _))
    · rw [kerN_eq_zero p ht, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 (norm_nonneg _)) (abs_nonneg _)
  · exact ((integrable_norm_kerN r 0).const_mul M).mul_const |C|
  · refine Eventually.of_forall fun t ↦ ?_
    have h1 : Continuous fun p : Fin r → ℝ ↦ kerN r p t := by
      show Continuous fun p : Fin r → ℝ ↦ ∏ j, mk (p j) (t j)
      exact continuous_finsetProd _ fun j _ ↦
        (continuous_mk_left (t j)).comp (continuous_apply j)
    exact (h1.smul continuous_const).continuousAt

/-! ## The Mellin operator as a continuous linear map -/

lemma mel_add {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (p : ℝ) (v w : K) :
    mel T p (v + w) = mel T p v + mel T p w := by
  unfold mel
  rw [← integral_add (integrable_mel T hT p v) (integrable_mel T hT p w)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  show mk p t • T t (v + w) = mk p t • T t v + mk p t • T t w
  rw [(T t).map_add, smul_add]

lemma mel_smul (T : ℝ → K →L[ℂ] K) (p : ℝ) (c : ℂ) (v : K) :
    mel T p (c • v) = c • mel T p v := by
  unfold mel
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  show mk p t • T t (c • v) = c • (mk p t • T t v)
  rw [(T t).map_smul, smul_comm]

/-- The Mellin operator, as a continuous linear map. -/
def melL (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (p : ℝ) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := mel T p
      map_add' := mel_add hT p
      map_smul' := fun c v ↦ mel_smul T p c v }
    (‖gam p‖⁻¹) (norm_mel_le_apriori T hT p)

lemma melL_apply (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (p : ℝ) (v : K) :
    melL T hT p v = mel T p v := rfl

/-! ## The inverse kernel -/

/-- The kernel of the inverse transform in one gap: `(2π)⁻¹ Γ(1 + iq) z^{-1-iq}`. -/
def invKer (q : ℝ) (z : ℂ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * gam q * z ^ (-1 - (q : ℂ) * Complex.I)

lemma continuous_invKer_left {z : ℂ} (hz : z ≠ 0) : Continuous (fun q : ℝ ↦ invKer q z) := by
  show Continuous fun q : ℝ ↦
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * gam q * z ^ (-1 - (q : ℂ) * Complex.I)
  have h1 : Continuous fun q : ℝ ↦ z ^ (-1 - (q : ℂ) * Complex.I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hz)
  exact (continuous_const.mul continuous_gam).mul h1

/-- `|arg z| ≤ π/2 − Re z / |z|` on the right half-plane. -/
lemma abs_arg_le {z : ℂ} (hz : 0 < z.re) : |z.arg| ≤ Real.pi / 2 - z.re / ‖z‖ := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have h1 : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have h2 : Real.cos (z.arg) = z.re / ‖z‖ := Complex.cos_arg hz0
  have h3 : Real.sin (Real.pi / 2 - |z.arg|) = Real.cos |z.arg| := Real.sin_pi_div_two_sub _
  have h4 : Real.sin (Real.pi / 2 - |z.arg|) ≤ Real.pi / 2 - |z.arg| :=
    Real.sin_le (by linarith)
  have h5 : Real.cos |z.arg| = Real.cos (z.arg) := by rw [Real.cos_abs]
  linarith

/-- The norm of the power in the inverse kernel. -/
lemma norm_cpow_le {z : ℂ} (hz : 0 < z.re) (q : ℝ) :
    ‖z ^ (-1 - (q : ℂ) * Complex.I)‖ ≤ ‖z‖⁻¹ * Real.exp (|q| * |z.arg|) := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  rw [Complex.norm_cpow_of_ne_zero hz0]
  have hre : (-1 - (q : ℂ) * Complex.I).re = -1 := by simp
  have him : (-1 - (q : ℂ) * Complex.I).im = -q := by simp
  rw [hre, him, Real.rpow_neg_one, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (norm_nonneg _))
  have h : -(z.arg * -q) = q * z.arg := by ring
  rw [h]
  calc q * z.arg ≤ |q * z.arg| := le_abs_self _
    _ = |q| * |z.arg| := abs_mul _ _

/-- The inverse kernel is at most `|z|⁻¹ (1 + |q|) e^{-(Re z/|z|)|q|}`. -/
lemma norm_invKer_le (q : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ‖invKer q z‖ ≤ ‖z‖⁻¹ * expWt (z.re / ‖z‖) 1 q := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := norm_gam_le_expWt q
  have h2 := norm_cpow_le hz q
  have h3 := abs_arg_le hz
  have hwt := expWt_nonneg (Real.pi / 2) 1 q
  have hw : expWt (Real.pi / 2) 1 q * Real.exp (|q| * |z.arg|) ≤ expWt (z.re / ‖z‖) 1 q := by
    unfold expWt
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg q)]
  have hn : ‖invKer q z‖ =
      (2 * Real.pi)⁻¹ * ‖gam q‖ * ‖z ^ (-1 - (q : ℂ) * Complex.I)‖ := by
    unfold invKer
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpi)]
  rw [hn]
  calc (2 * Real.pi)⁻¹ * ‖gam q‖ * ‖z ^ (-1 - (q : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * expWt (Real.pi / 2) 1 q) *
          (‖z‖⁻¹ * Real.exp (|q| * |z.arg|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hpi).le) h2 (norm_nonneg _)
          (mul_nonneg (inv_pos.mpr hpi).le (mul_nonneg hpi.le hwt))
    _ = ‖z‖⁻¹ * (expWt (Real.pi / 2) 1 q * Real.exp (|q| * |z.arg|)) := by
        rw [← mul_assoc ((2 * Real.pi)⁻¹), inv_mul_cancel₀ hpi.ne', one_mul]
        ring
    _ ≤ ‖z‖⁻¹ * expWt (z.re / ‖z‖) 1 q :=
        mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (norm_nonneg _))

/-! ## G2. The inversion in one gap -/

lemma integrable_invKer_smul_mel {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T)
    (v : K) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun p : ℝ ↦ invKer p z • mel T p v) := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hδ : 0 < z.re / ‖z‖ := div_pos hz (norm_pos_iff.mpr hz0)
  have hb : Integrable (fun p : ℝ ↦ ‖z‖⁻¹ * expWt (z.re / ‖z‖) 1 p * ‖v‖) :=
    ((integrable_expWt hδ 1).const_mul _).mul_const _
  refine hb.mono' ((continuous_invKer_left hz0).smul (continuous_mel hT v)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul (norm_invKer_le p hz) (norm_mel_le hT hS p v) (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (expWt_nonneg _ _ _))

/-- **G2, THE INVERSION IN ONE GAP**: for `t > 0`,
`e^{-t} T t v = ∫ (2π)⁻¹ Γ(1 + ip) t^{-1-ip} • mel T p v dp`. -/
theorem mel_inversion {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T) (v : K)
    {t : ℝ} (ht : 0 < t) :
    ((Real.exp (-t) : ℝ) : ℂ) • T t v = ∫ p : ℝ, invKer p (t : ℂ) • mel T p v := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → K, f = fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) • T s v :=
    ⟨_, rfl⟩
  have hfs : ∀ s : ℝ, f s = ((Real.exp (-s) : ℝ) : ℂ) • T s v := fun s ↦ by rw [hf]
  have hce : Continuous fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have hfc : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
    rw [hf]
    exact ContinuousOn.smul hce.continuousOn (hT.cont v)
  -- the transform on the line
  have hmellin : ∀ p : ℝ,
      mellin f (((1 : ℝ) : ℂ) + (p : ℂ) * Complex.I) = gam p • mel T p v := by
    intro p
    rw [mel_eq_setIntegral, ← integral_smul]
    show ∫ s : ℝ in Set.Ioi 0,
        (s : ℂ) ^ (((1 : ℝ) : ℂ) + (p : ℂ) * Complex.I - 1) • f s =
      ∫ s : ℝ in Set.Ioi 0, gam p • (mk p s • T s v)
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    show (s : ℂ) ^ (((1 : ℝ) : ℂ) + (p : ℂ) * Complex.I - 1) • f s = gam p • (mk p s • T s v)
    have e1 : ((1 : ℝ) : ℂ) + (p : ℂ) * Complex.I - 1 = (p : ℂ) * Complex.I := by
      rw [Complex.ofReal_one]
      ring
    have e2 : gam p * ((s : ℂ) ^ ((p : ℂ) * Complex.I) * Complex.exp (-(s : ℂ)) / gam p) =
        (s : ℂ) ^ ((p : ℂ) * Complex.I) * ((Real.exp (-s) : ℝ) : ℂ) := by
      rw [mul_comm (gam p), div_mul_cancel₀ _ (gam_ne_zero p), Complex.ofReal_exp,
        Complex.ofReal_neg]
    rw [e1, hfs s, mk_of_pos p hs0, smul_smul, smul_smul, e2]
  -- the three hypotheses of the inversion
  have hfint : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hb : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * ‖v‖) (Set.Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).mul_const _
    refine Integrable.mono' hb (hfc.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs ↦ ?_)
    rw [hfs s, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hT.norm_le hs v) (Real.exp_pos _).le
  have hconv : MellinConvergent f ((1 : ℝ) : ℂ) := by
    show IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • f s) (Set.Ioi 0)
    refine hfint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    show f s = (s : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • f s
    rw [Complex.ofReal_one, sub_self, Complex.cpow_zero, one_smul]
  have hvert : Complex.VerticalIntegrable (mellin f) 1 := by
    show Integrable (fun y : ℝ ↦ mellin f (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    have e : (fun y : ℝ ↦ mellin f (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ gam y • mel T y v := funext hmellin
    rw [e]
    have hwt : ∀ y : ℝ, 0 ≤ expWt (Real.pi / 2) 1 y := fun y ↦ expWt_nonneg _ _ _
    have hb : Integrable (fun y : ℝ ↦ 2 * Real.pi * expWt (Real.pi / 2) 1 y * ‖v‖) :=
      ((integrable_expWt (by positivity) 1).const_mul _).mul_const _
    refine hb.mono' (continuous_gam.smul (continuous_mel hT v)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul (norm_gam_le_expWt y) (norm_mel_le hT hS y v) (norm_nonneg _)
      (mul_nonneg (by positivity) (hwt y))
  have hcont : ContinuousAt f t := hfc.continuousAt (Ioi_mem_nhds ht)
  have h5 := mellinInv_mellin_eq 1 f ht hconv hvert hcont
  have h6 : ((1 / (2 * Real.pi) : ℝ) : ℂ) • ∫ y : ℝ,
      (t : ℂ) ^ (-(((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) •
        mellin f (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = f t := by
    rw [Complex.coe_smul]
    exact h5
  rw [← hfs t, ← h6, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  show ((1 / (2 * Real.pi) : ℝ) : ℂ) • ((t : ℂ) ^ (-(((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) •
      mellin f (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = invKer y (t : ℂ) • mel T y v
  have e3 : -(((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = -1 - (y : ℂ) * Complex.I := by
    rw [Complex.ofReal_one]
    ring
  have e4 : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (t : ℂ) ^ (-1 - (y : ℂ) * Complex.I) * gam y =
      invKer y (t : ℂ) := by
    unfold invKer
    push_cast
    ring
  rw [hmellin y, e3, smul_smul, smul_smul, e4]

/-- G2, tested against a vector. -/
theorem mel_inversion_inner {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) (hS : IsSymm T)
    (w v : K) {t : ℝ} (ht : 0 < t) :
    ((Real.exp (-t) : ℝ) : ℂ) * inner ℂ w (T t v) =
      ∫ p : ℝ, invKer p (t : ℂ) * inner ℂ w (mel T p v) := by
  have h := mel_inversion hT hS v ht
  have hre : 0 < ((t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact ht
  have hint := integrable_invKer_smul_mel hT hS v hre
  have h1 : inner ℂ w (((Real.exp (-t) : ℝ) : ℂ) • T t v) =
      ((Real.exp (-t) : ℝ) : ℂ) * inner ℂ w (T t v) := by
    rw [inner_smul_right]
  rw [← h1, h, ← integral_inner (𝕜 := ℂ) hint]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  show inner ℂ w (invKer p (t : ℂ) • mel T p v) = invKer p (t : ℂ) * inner ℂ w (mel T p v)
  rw [inner_smul_right]

/-! ## The inverse kernel in every gap -/

/-- The inverse kernel in every gap. -/
def invKerN (r : ℕ) (p : Fin r → ℝ) (ζ : Fin r → ℂ) : ℂ := ∏ j, invKer (p j) (ζ j)

lemma invKerN_cons (r : ℕ) (x : ℝ) (y : Fin r → ℝ) (ζ : Fin (r + 1) → ℂ) :
    invKerN (r + 1) (Fin.cons x y) ζ = invKer x (ζ 0) * invKerN r y (Fin.tail ζ) := by
  unfold invKerN
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

lemma continuous_invKerN {r : ℕ} {ζ : Fin r → ℂ} (hζ : ∀ j, ζ j ≠ 0) :
    Continuous (fun p : Fin r → ℝ ↦ invKerN r p ζ) := by
  show Continuous fun p : Fin r → ℝ ↦ ∏ j, invKer (p j) (ζ j)
  exact continuous_finsetProd _ fun j _ ↦
    (continuous_invKer_left (hζ j)).comp (continuous_apply j)

lemma norm_invKerN_le {r : ℕ} (p : Fin r → ℝ) {ζ : Fin r → ℂ} (hζ : ∀ j, 0 < (ζ j).re) :
    ‖invKerN r p ζ‖ ≤ ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) 1 (p j)) := by
  unfold invKerN
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ norm_invKer_le (p j) (hζ j))

/-- `1 + Σ x_j ≤ ∏ (1 + x_j)` for `x_j ≥ 0`. -/
lemma one_add_sum_le_prod :
    ∀ (r : ℕ) (x : Fin r → ℝ), (∀ j, 0 ≤ x j) → 1 + ∑ j, x j ≤ ∏ j, (1 + x j)
  | 0, x, _ => by simp
  | r + 1, x, hx => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have ih := one_add_sum_le_prod r (fun j ↦ x j.succ) (fun j ↦ hx j.succ)
    have h0 := hx 0
    have hs : 0 ≤ ∑ j : Fin r, x j.succ := Finset.sum_nonneg fun j _ ↦ hx j.succ
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + x 0), mul_nonneg h0 hs]

/-- An integral over `Fin 0 → ℝ` is the value at the one point. -/
lemma integral_fin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : (Fin 0 → ℝ) → E) : ∫ p, F p = F default := by
  have h1 : ∫ _ : Fin 0 → ℝ, (1 : ℝ) = 1 := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin 0 ↦ ℝ)
      (fun (_ : Fin 0) (_ : ℝ) ↦ (1 : ℝ)) (μ := fun _ ↦ volume)
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h
    exact h
  have h2 : ∀ p : Fin 0 → ℝ, F p = (1 : ℝ) • F default := by
    intro p
    rw [one_smul, Subsingleton.elim p default]
  have h3 : ∫ p, F p = ∫ _ : Fin 0 → ℝ, (1 : ℝ) • F default :=
    integral_congr_ae (Eventually.of_forall h2)
  rw [h3, integral_smul_const, h1, one_smul]

end

end Aperanton.MellinGap

namespace Aperanton.MellinGap

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

namespace WordSystem

/-- The transform of a word is continuous in the exponents. -/
lemma continuous_phi (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (r : ℕ)
    (a : Fin (r + 1) → ι) : Continuous (fun p : Fin r → ℝ ↦ S.Phi r a p) := by
  obtain ⟨C, hC⟩ := hB r a
  exact continuous_integral_kerN_smul (hL.cont r a) hC

/-- The transform of a word with no gap is its vector. -/
lemma phi_zero (S : WordSystem K Gen ι) (a : Fin (0 + 1) → ι) (p : Fin 0 → ℝ) :
    S.Phi 0 a p = S.vec (S.pre (a 0) S.base) := by
  have h1 : S.Phi 0 a p = kerN 0 p default • S.vec (S.wg 0 a default) :=
    integral_fin_zero (fun t : Fin 0 → ℝ ↦ kerN 0 p t • S.vec (S.wg 0 a t))
  have hk : kerN 0 p default = 1 := Fin.prod_univ_zero _
  have h3 : kerN 0 p default • S.vec (S.wg 0 a default) = S.vec (S.pre (a 0) S.base) := by
    rw [hk]
    exact one_smul ℂ _
  exact h1.trans h3

/-- The identity of the adjoint, read from the right. -/
lemma AdjInner.symm' {S : WordSystem K Gen ι} (hA : S.AdjInner) (b : ι) (Q Y : Gen) :
    inner ℂ (S.vec Q) (S.vec (S.pre b Y)) =
      inner ℂ (S.vec (S.pre (S.adj b) Q)) (S.vec Y) := by
  have h : inner ℂ (S.vec (S.pre b Y)) (S.vec Q) =
      inner ℂ (S.vec Y) (S.vec (S.pre (S.adj b) Q)) := hA b Y Q
  rw [← inner_conj_symm (𝕜 := ℂ) (S.vec Q) (S.vec (S.pre b Y)), h, inner_conj_symm]

/-- The pairing of the Mellin operator of the transform of a tail with a vector `vec (pre (adj
b) Q)` is the pairing of the transform of the whole word with `vec Q`. -/
lemma inner_mel_phi (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (hA : S.AdjInner)
    (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι) (p : Fin (r + 1) → ℝ) (Q : Gen) :
    inner ℂ (S.vec (S.pre (S.adj b) Q)) (mel S.T (p 0) (S.Phi r a' (Fin.tail p))) =
      inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') p) := by
  rw [← S.integral_tail hL hB r a' p]
  have hF1 := S.integrable_tail hL hB r a' p
  have hFb := S.integrable_phi hL hB (r + 1) (Fin.cons b a') p
  show inner ℂ (S.vec (S.pre (S.adj b) Q))
      (∫ t : Fin (r + 1) → ℝ, kerN (r + 1) p t • S.T (t 0) (S.vec (S.wg r a' (Fin.tail t)))) =
    inner ℂ (S.vec Q)
      (∫ t : Fin (r + 1) → ℝ, kerN (r + 1) p t • S.vec (S.wg (r + 1) (Fin.cons b a') t))
  rw [← integral_inner (𝕜 := ℂ) hF1, ← integral_inner (𝕜 := ℂ) hFb]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  show inner ℂ (S.vec (S.pre (S.adj b) Q))
      (kerN (r + 1) p t • S.T (t 0) (S.vec (S.wg r a' (Fin.tail t)))) =
    inner ℂ (S.vec Q) (kerN (r + 1) p t • S.vec (S.wg (r + 1) (Fin.cons b a') t))
  by_cases ht : 0 < t 0
  · rw [inner_smul_right, inner_smul_right, S.wg_cons, ← hL.vec_shift ht, hA.symm']
  · have hk : kerN (r + 1) p t = 0 := kerN_eq_zero p fun h ↦ ht (h 0)
    rw [hk]
    simp

/-- The bound of G4 as a product over the gaps. -/
lemma norm_phi_le_prod (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) (p : Fin r → ℝ) :
    ‖S.Phi r a p‖ ≤ mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) 0 *
      ∏ j, (1 + |p j|) ^ (β * (∑ j, ord (a j)) * r) := by
  refine (S.mellin_bound hL hA hsym hG r a p).trans ?_
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = β * (∑ j, ord (a j)) * r := ⟨_, rfl⟩
  rw [← hκ]
  unfold mellinBd
  rw [← hκ]
  have hs : 1 + ∑ j, |p j| ≤ ∏ j, (1 + |p j|) :=
    one_add_sum_le_prod r (fun j ↦ |p j|) (fun j ↦ abs_nonneg _)
  have hs0 : 0 ≤ 1 + ∑ j, |p j| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have hpow : (1 + ∑ j, |p j|) ^ κ ≤ ∏ j, (1 + |p j|) ^ κ := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ hs0 hs _
  have hc0 : 0 ≤ c := by linarith [hG.one_le]
  have hν : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun j _ ↦ hG.nu_nonneg _
  have e : (4 * ((∑ j, ord (a j) : ℕ) : ℝ) * (1 + ∑ j, |p j|)) ^ κ =
      (4 * ((∑ j, ord (a j) : ℕ) : ℝ) * (1 + 0)) ^ κ * (1 + ∑ j, |p j|) ^ κ := by
    rw [add_zero, mul_one, mul_pow]
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The integrand of the inverse transform, bounded by a product over the gaps. -/
lemma norm_invKerN_smul_phi_le (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) (p : Fin r → ℝ) {ζ : Fin r → ℂ} (hζ : ∀ j, 0 < (ζ j).re) :
    ‖invKerN r p ζ • S.Phi r a p‖ ≤
      mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) 0 *
        ∏ j, (‖ζ j‖⁻¹ *
          expWt ((ζ j).re / ‖ζ j‖) (1 + β * (∑ j, ord (a j)) * r) (p j)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = β * (∑ j, ord (a j)) * r := ⟨_, rfl⟩
  have h1 := norm_invKerN_le p hζ
  have h2 := S.norm_phi_le_prod hL hA hsym hG r a p
  rw [← hκ] at h2 ⊢
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) 0 :=
    ⟨_, rfl⟩
  rw [← hB₀] at h2 ⊢
  have hB0 : 0 ≤ B₀ := by
    rw [hB₀]
    unfold mellinBd
    have hc0 : 0 ≤ c := by linarith [hG.one_le]
    have hν : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun j _ ↦ hG.nu_nonneg _
    positivity
  have hprod0 : 0 ≤ ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) 1 (p j)) :=
    Finset.prod_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (expWt_nonneg _ _ _)
  have e : (∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) 1 (p j))) *
      (B₀ * ∏ j, (1 + |p j|) ^ κ) =
      B₀ * ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j)) := by
    have e1 : ∀ j : Fin r, ‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j) =
        ‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) 1 (p j) * (1 + |p j|) ^ κ := by
      intro j
      rw [← expWt_mul_pow, mul_assoc]
    have e2 : ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + κ) (p j)) =
        (∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) 1 (p j))) * ∏ j, (1 + |p j|) ^ κ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ e1 j
    rw [e2]
    ring
  rw [norm_smul, ← e]
  exact mul_le_mul h1 h2 (norm_nonneg _) hprod0

/-- The integrand of the inverse transform is integrable in the exponents, for every `ζ` in
the product of right half-planes. -/
lemma integrable_invKerN_smul_phi (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ∀ j, 0 < (ζ j).re) :
    Integrable (fun p : Fin r → ℝ ↦ invKerN r p ζ • S.Phi r a p) := by
  have hζ0 : ∀ j, ζ j ≠ 0 := fun j ↦ Complex.ne_zero_of_re_pos (hζ j)
  have hδ : ∀ j, 0 < (ζ j).re / ‖ζ j‖ := fun j ↦ div_pos (hζ j) (norm_pos_iff.mpr (hζ0 j))
  have hprod : Integrable (fun p : Fin r → ℝ ↦
      ∏ j, (‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + β * (∑ j, ord (a j)) * r) (p j))) :=
    Integrable.fintype_prod
      (f := fun (j : Fin r) (q : ℝ) ↦
        ‖ζ j‖⁻¹ * expWt ((ζ j).re / ‖ζ j‖) (1 + β * (∑ j, ord (a j)) * r) q)
      (μ := fun _ ↦ volume) (fun j ↦ (integrable_expWt (hδ j) _).const_mul _)
  have hb := hprod.const_mul (mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) 0)
  refine hb.mono'
    ((continuous_invKerN hζ0).smul (S.continuous_phi hL hG.bdd r a)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  exact S.norm_invKerN_smul_phi_le hL hA hsym hG r a p hζ

/-! ### G6. The inversion at every order -/

/-- **G6, THE INVERSION AT EVERY ORDER**: if the span of the vectors `vec P` is dense, then at
gaps `t_j > 0`, `e^{-Σ t_j} vec (wg r a t) = ∫ (∏ invKer (p j) (t j)) • Phi r a p dp`. -/
theorem inversion (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner) (hsym : IsSymm S.T)
    {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} (hG : S.Growth ord nu c β)
    (hD : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (t : Fin r → ℝ), t ∈ orthant r →
      ((Real.exp (-(∑ j, t j)) : ℝ) : ℂ) • S.vec (S.wg r a t) =
        ∫ p : Fin r → ℝ, invKerN r p (fun j ↦ ((t j : ℝ) : ℂ)) • S.Phi r a p := by
  intro r
  induction r with
  | zero =>
    intro a t _
    have h0 : ∫ p : Fin 0 → ℝ, invKerN 0 p (fun j ↦ ((t j : ℝ) : ℂ)) • S.Phi 0 a p =
        invKerN 0 default (fun j ↦ ((t j : ℝ) : ℂ)) • S.Phi 0 a default :=
      integral_fin_zero _
    have h1 : invKerN 0 default (fun j : Fin 0 ↦ ((t j : ℝ) : ℂ)) = 1 := Fin.prod_univ_zero _
    have h2 : ((Real.exp (-(∑ j : Fin 0, t j)) : ℝ) : ℂ) = 1 := by
      rw [Fin.sum_univ_zero, neg_zero, Real.exp_zero, Complex.ofReal_one]
    have h3 : S.vec (S.wg 0 a t) = S.vec (S.pre (a 0) S.base) := rfl
    rw [h0, h1, h2, one_smul, one_smul, S.phi_zero, h3]
  | succ r ih =>
    intro a t ht
    obtain ⟨b, a', rfl⟩ : ∃ (b : ι) (a' : Fin (r + 1) → ι), a = Fin.cons b a' :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    have ht0 : 0 < t 0 := ht 0
    have ht' : Fin.tail t ∈ orthant r := tail_mem_orthant ht
    have hζ : ∀ j, 0 < (((t j : ℝ) : ℂ)).re := fun j ↦ by
      rw [Complex.ofReal_re]
      exact ht j
    have hζ' : ∀ j : Fin r, 0 < (((Fin.tail t j : ℝ) : ℂ)).re := fun j ↦ by
      rw [Complex.ofReal_re]
      exact ht' j
    have hI := S.integrable_invKerN_smul_phi hL hA hsym hG (r + 1) (Fin.cons b a')
      (ζ := fun j ↦ ((t j : ℝ) : ℂ)) hζ
    have hI' := S.integrable_invKerN_smul_phi hL hA hsym hG r a'
      (ζ := fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) hζ'
    have hih := ih a' (Fin.tail t) ht'
    refine hD.eq_of_inner_right (𝕜 := ℂ)
      fun u (hu : u ∈ Submodule.span ℂ (Set.range S.vec)) ↦ ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨Q, rfl⟩ := hu
      have hsum : ∑ j, t j = t 0 + ∑ j : Fin r, Fin.tail t j := Fin.sum_univ_succ t
      -- (1) the left side
      have hW : S.vec (S.wg (r + 1) (Fin.cons b a') t) =
          S.vec (S.pre b (S.shift (t 0) (S.wg r a' (Fin.tail t)))) := by rw [S.wg_cons]
      have h1 : inner ℂ (S.vec Q)
          (((Real.exp (-(∑ j, t j)) : ℝ) : ℂ) • S.vec (S.wg (r + 1) (Fin.cons b a') t)) =
          ((Real.exp (-(t 0)) : ℝ) : ℂ) * inner ℂ (S.vec (S.pre (S.adj b) Q))
            (S.T (t 0) (((Real.exp (-(∑ j : Fin r, Fin.tail t j)) : ℝ) : ℂ) •
              S.vec (S.wg r a' (Fin.tail t)))) := by
        rw [hW, hsum, neg_add, Real.exp_add, inner_smul_right, hA.symm',
          hL.vec_shift ht0, (S.T (t 0)).map_smul, inner_smul_right]
        push_cast
        ring
      -- (2) the inversion in the first gap
      have h2 := mel_inversion_inner hL.semi hsym (S.vec (S.pre (S.adj b) Q))
        (((Real.exp (-(∑ j : Fin r, Fin.tail t j)) : ℝ) : ℂ) • S.vec (S.wg r a' (Fin.tail t)))
        ht0
      -- (3) the induction, inside the Mellin operator
      have hih' : ((Real.exp (-(∑ j : Fin r, Fin.tail t j)) : ℝ) : ℂ) •
          S.vec (S.wg r a' (Fin.tail t)) =
          ∫ p' : Fin r → ℝ, invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) • S.Phi r a' p' :=
        hih
      have h3 : ∀ p₀ : ℝ, inner ℂ (S.vec (S.pre (S.adj b) Q))
          (mel S.T p₀ (((Real.exp (-(∑ j : Fin r, Fin.tail t j)) : ℝ) : ℂ) •
            S.vec (S.wg r a' (Fin.tail t)))) =
          ∫ p' : Fin r → ℝ, invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) *
            inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p')) := by
        intro p₀
        rw [hih', ← melL_apply S.T hL.semi p₀,
          ← ContinuousLinearMap.integral_comp_comm (melL S.T hL.semi p₀) hI',
          ← integral_inner (𝕜 := ℂ) ((melL S.T hL.semi p₀).integrable_comp hI')]
        refine integral_congr_ae (Eventually.of_forall fun p' ↦ ?_)
        show inner ℂ (S.vec (S.pre (S.adj b) Q))
            (melL S.T hL.semi p₀
              (invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) • S.Phi r a' p')) =
          invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) *
            inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p'))
        have hp := S.inner_mel_phi hL hG.bdd hA r b a' (Fin.cons p₀ p') Q
        rw [Fin.cons_zero, Fin.tail_cons] at hp
        rw [(melL S.T hL.semi p₀).map_smul, inner_smul_right, melL_apply, hp]
      -- (4) the right side
      have h4 : inner ℂ (S.vec Q)
          (∫ p : Fin (r + 1) → ℝ, invKerN (r + 1) p (fun j ↦ ((t j : ℝ) : ℂ)) •
            S.Phi (r + 1) (Fin.cons b a') p) =
          ∫ p₀ : ℝ, invKer p₀ ((t 0 : ℝ) : ℂ) *
            ∫ p' : Fin r → ℝ, invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) *
              inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p')) := by
        rw [← integral_inner (𝕜 := ℂ) hI,
          integral_fin_succ r (hI.const_inner (𝕜 := ℂ) (S.vec Q))]
        refine integral_congr_ae (Eventually.of_forall fun p₀ ↦ ?_)
        show ∫ p' : Fin r → ℝ, inner ℂ (S.vec Q)
            (invKerN (r + 1) (Fin.cons p₀ p') (fun j ↦ ((t j : ℝ) : ℂ)) •
              S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p')) =
          invKer p₀ ((t 0 : ℝ) : ℂ) *
            ∫ p' : Fin r → ℝ, invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) *
              inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p'))
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p' ↦ ?_)
        show inner ℂ (S.vec Q)
            (invKerN (r + 1) (Fin.cons p₀ p') (fun j ↦ ((t j : ℝ) : ℂ)) •
              S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p')) =
          invKer p₀ ((t 0 : ℝ) : ℂ) *
            (invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) *
              inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p')))
        have hc : invKerN (r + 1) (Fin.cons p₀ p') (fun j ↦ ((t j : ℝ) : ℂ)) =
            invKer p₀ ((t 0 : ℝ) : ℂ) *
              invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) :=
          invKerN_cons r p₀ p' (fun j ↦ ((t j : ℝ) : ℂ))
        rw [inner_smul_right, hc, mul_assoc]
      -- the assembly
      rw [h1, h2, h4]
      refine integral_congr_ae (Eventually.of_forall fun p₀ ↦ ?_)
      show invKer p₀ ((t 0 : ℝ) : ℂ) * inner ℂ (S.vec (S.pre (S.adj b) Q))
          (mel S.T p₀ (((Real.exp (-(∑ j : Fin r, Fin.tail t j)) : ℝ) : ℂ) •
            S.vec (S.wg r a' (Fin.tail t)))) =
        invKer p₀ ((t 0 : ℝ) : ℂ) *
          ∫ p' : Fin r → ℝ, invKerN r p' (fun j ↦ ((Fin.tail t j : ℝ) : ℂ)) *
            inner ℂ (S.vec Q) (S.Phi (r + 1) (Fin.cons b a') (Fin.cons p₀ p'))
      rw [h3 p₀]
    | zero => rw [inner_zero_left, inner_zero_left]
    | add u w _ _ hu hw => rw [inner_add_left, inner_add_left, hu, hw]
    | smul z u _ hu => rw [inner_smul_left, inner_smul_left, hu]

end WordSystem

end

end Aperanton.MellinGap

#print axioms Aperanton.MellinGap.integral_expWt_le
#print axioms Aperanton.MellinGap.norm_gam_le_expWt
#print axioms Aperanton.MellinGap.norm_invKer_le
#print axioms Aperanton.MellinGap.mel_inversion
#print axioms Aperanton.MellinGap.mel_inversion_inner
#print axioms Aperanton.MellinGap.WordSystem.continuous_phi
#print axioms Aperanton.MellinGap.WordSystem.inner_mel_phi
#print axioms Aperanton.MellinGap.WordSystem.norm_invKerN_smul_phi_le
#print axioms Aperanton.MellinGap.WordSystem.integrable_invKerN_smul_phi
#print axioms Aperanton.MellinGap.WordSystem.inversion
