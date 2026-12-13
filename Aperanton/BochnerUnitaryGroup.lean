/-
  Aperanton/BochnerUnitaryGroup.lean -- BOCHNER'S THEOREM FOR A UNITARY GROUP OF `ℝⁿ`, BUILT ON
  MATHLIB'S FOURIER INVERSION, LÉVY'S THEOREM AND PROKHOROV'S.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 44
  (staked alone, `cdf149f3e3`, before any line of this file), rows G1 to G4.

  Classical (Bochner 1932; Stone, Naimark, Ambrose, Godement for a group of operators; Lévy;
  Prokhorov).  The vendored Mathlib holds the inversion formula, Lévy's theorem, Prokhorov's and
  the uniqueness of a measure with a given characteristic function; it holds no theorem from a
  function of positive type to a measure.  The claim here is the build.

  `V` is a real inner product space of finite dimension with its Borel sets, `K` a complex
  Hilbert space.  No object of a datum is named in this file.

  What is proved.
   G1  `fourier_gauss_matrixElement`: for a norm-preserving, additive, strongly continuous
       `U : V → (K →L[ℂ] K)`, the Fourier transform at `ξ` of `u ↦ e^{-δ‖u‖²}⟪v, U u v⟫` is
       `‖∫ e^{-2δ‖x‖²} e^{-2πi⟨x,ξ⟩} U x v dx‖² / ∫ e^{-4δ‖y‖²} dy`.
       Its core is `gauss_square`.
   G2  `GaussPos.exists_measure`: a continuous `φ` with `‖φ x‖ ≤ Re φ 0` whose Gaussian dampings
       have Fourier transforms that are real and `≥ 0` is the characteristic function of a finite
       measure.
   G3  `GaussPos.existsUnique_measure`: that measure is unique.
   G4  `unitaryGroup_existsUnique_measure`, `unitaryGroup_measure_real_univ`: for `U`, `v` of G1
       with `U 0 = 1`, exactly one finite measure with `⟪v, U x v⟫ = charFun μ x`; its mass is
       `‖v‖²`.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagPoincareSub4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped FourierTransform ComplexConjugate ENNReal NNReal

namespace Aperanton.BochnerUnitary

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## The Gaussians -/

/-- The integral of a Gaussian is positive. -/
lemma integral_gau_pos {b : ℝ} (hb : 0 < b) : 0 < ∫ y : V, Real.exp (-b * ‖y‖ ^ 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

/-- A Gaussian is integrable. -/
lemma integrable_gau {b : ℝ} (hb : 0 < b) : Integrable (fun y : V ↦ Real.exp (-b * ‖y‖ ^ 2)) := by
  by_contra h
  have h0 := integral_undef h
  exact (integral_gau_pos (V := V) hb).ne' h0

lemma continuous_gau (b : ℝ) : Continuous (fun y : V ↦ Real.exp (-b * ‖y‖ ^ 2)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))

/-- Completing the square: `‖y‖² + ‖u + y‖² = ‖u‖²/2 + 2‖y + u/2‖²`. -/
lemma norm_sq_add_shift (u y : V) :
    ‖y‖ ^ 2 + ‖u + y‖ ^ 2 = ‖u‖ ^ 2 / 2 + 2 * ‖y + (1 / 2 : ℝ) • u‖ ^ 2 := by
  have h1 : ‖u + y‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u y + ‖y‖ ^ 2 := norm_add_sq_real u y
  have h2 : ‖y + (1 / 2 : ℝ) • u‖ ^ 2 =
      ‖y‖ ^ 2 + 2 * inner ℝ y ((1 / 2 : ℝ) • u) + ‖(1 / 2 : ℝ) • u‖ ^ 2 :=
    norm_add_sq_real y _
  have h3 : inner ℝ y ((1 / 2 : ℝ) • u) = (1 / 2 : ℝ) * inner ℝ u y := by
    rw [real_inner_smul_right, real_inner_comm]
  have h4 : ‖(1 / 2 : ℝ) • u‖ ^ 2 = ‖u‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- The convolution of a Gaussian with itself, in the form the square needs. -/
lemma integral_gau_mul_shift {δ : ℝ} (hδ : 0 < δ) (u : V) :
    ∫ y : V, Real.exp (-δ * ‖y‖ ^ 2) * Real.exp (-δ * ‖u + y‖ ^ 2) =
      Real.exp (-(δ / 2) * ‖u‖ ^ 2) * ∫ y : V, Real.exp (-(2 * δ) * ‖y‖ ^ 2) := by
  have hpt : ∀ y : V, Real.exp (-δ * ‖y‖ ^ 2) * Real.exp (-δ * ‖u + y‖ ^ 2) =
      Real.exp (-(δ / 2) * ‖u‖ ^ 2) * Real.exp (-(2 * δ) * ‖y + (1 / 2 : ℝ) • u‖ ^ 2) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have h := norm_sq_add_shift u y
    have h' : -δ * ‖y‖ ^ 2 + -δ * ‖u + y‖ ^ 2 = -δ * (‖y‖ ^ 2 + ‖u + y‖ ^ 2) := by ring
    rw [h', h]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun y : V ↦ Real.exp (-(2 * δ) * ‖y‖ ^ 2)) ((1 / 2 : ℝ) • u)

/-! ## G1. The square -/

section Square

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **THE GAUSSIAN SQUARE.** For a bounded continuous field of vectors `A` whose Gram kernel is a
function of the difference, `⟪A y, A x⟫ = φ₁ (x - y)`:
`(∫ e^{-2δ‖y‖²} dy)·∫ e^{-(δ/2)‖u‖²} φ₁ u du = ‖∫ e^{-δ‖x‖²} A x dx‖²`. -/
theorem gauss_square (A : V → K) (hA : Continuous A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)
    (φ₁ : V → ℂ) (hφ : ∀ x y, inner ℂ (A y) (A x) = φ₁ (x - y)) {δ : ℝ} (hδ : 0 < δ) :
    ((∫ y : V, Real.exp (-(2 * δ) * ‖y‖ ^ 2) : ℝ) : ℂ) *
        ∫ u : V, ((Real.exp (-(δ / 2) * ‖u‖ ^ 2) : ℝ) : ℂ) * φ₁ u =
      ((‖∫ x : V, ((Real.exp (-δ * ‖x‖ ^ 2) : ℝ) : ℂ) • A x‖ ^ 2 : ℝ) : ℂ) := by
  have hC0 : 0 ≤ C := (norm_nonneg (A 0)).trans (hC 0)
  have hφeq : ∀ u, φ₁ u = inner ℂ (A 0) (A u) := by
    intro u
    rw [hφ u 0, sub_zero]
  have hφc : Continuous φ₁ := by
    have h : φ₁ = fun u ↦ inner ℂ (A 0) (A u) := funext hφeq
    rw [h]
    exact continuous_const.inner hA
  have hφb : ∀ u, ‖φ₁ u‖ ≤ C * C := by
    intro u
    rw [hφeq u]
    exact (norm_inner_le_norm (𝕜 := ℂ) (A 0) (A u)).trans
      (mul_le_mul (hC 0) (hC u) (norm_nonneg _) hC0)
  have hga := integrable_gau (V := V) hδ
  have hgc := continuous_gau (V := V) δ
  -- the vector
  have hI : Integrable (fun x : V ↦ ((Real.exp (-δ * ‖x‖ ^ 2) : ℝ) : ℂ) • A x) := by
    refine Integrable.mono' (hga.const_mul C)
      ((Complex.continuous_ofReal.comp hgc).smul hA).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-δ * ‖x‖ ^ 2) * ‖A x‖ ≤ Real.exp (-δ * ‖x‖ ^ 2) * C :=
          mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le
      _ = C * Real.exp (-δ * ‖x‖ ^ 2) := mul_comm _ _
  obtain ⟨w, hw⟩ : ∃ w : K, w = ∫ x : V, ((Real.exp (-δ * ‖x‖ ^ 2) : ℝ) : ℂ) • A x := ⟨_, rfl⟩
  rw [← hw]
  -- `⟪w, w⟫` as an integral over `y`
  have h1 : inner ℂ w w =
      ∫ y : V, inner ℂ (((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) • A y) w := by
    calc inner ℂ w w = conj (inner ℂ w w) := (inner_conj_symm w w).symm
      _ = conj (∫ y : V, inner ℂ w (((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) • A y)) := by
          rw [integral_inner hI w, ← hw]
      _ = ∫ y : V, conj (inner ℂ w (((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) • A y)) :=
          integral_conj.symm
      _ = ∫ y : V, inner ℂ (((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) • A y) w := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          exact inner_conj_symm _ _
  -- the inner integral, translated
  have h2 : ∀ y : V, inner ℂ (((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) • A y) w =
      ∫ u : V, ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
        (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u) := by
    intro y
    calc inner ℂ (((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) • A y) w
        = ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) * inner ℂ (A y) w := by
          rw [inner_smul_left, Complex.conj_ofReal]
      _ = ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
            ∫ x : V, inner ℂ (A y) (((Real.exp (-δ * ‖x‖ ^ 2) : ℝ) : ℂ) • A x) := by
          rw [hw, integral_inner hI (A y)]
      _ = ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
            ∫ u : V, inner ℂ (A y) (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) • A (u + y)) := by
          congr 1
          exact (integral_add_right_eq_self (μ := (volume : Measure V))
            (fun x : V ↦ inner ℂ (A y) (((Real.exp (-δ * ‖x‖ ^ 2) : ℝ) : ℂ) • A x)) y).symm
      _ = ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
            ∫ u : V, ((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          show inner ℂ (A y) (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) • A (u + y)) = _
          rw [inner_smul_right, hφ (u + y) y, add_sub_cancel_right]
      _ = ∫ u : V, ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
            (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u) :=
          (integral_const_mul _ _).symm
  -- Fubini
  have hk : Integrable (Function.uncurry fun (y u : V) ↦
      ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
        (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u))
      ((volume : Measure V).prod (volume : Measure V)) := by
    have hprod : Integrable (fun z : V × V ↦
        Real.exp (-δ * ‖z.1‖ ^ 2) * Real.exp (-δ * ‖z.2‖ ^ 2))
        ((volume : Measure V).prod (volume : Measure V)) := hga.mul_prod hga
    have hshear := measurePreserving_prod_add (volume : Measure V) (volume : Measure V)
    have hcomp : Integrable ((fun z : V × V ↦
        Real.exp (-δ * ‖z.1‖ ^ 2) * Real.exp (-δ * ‖z.2‖ ^ 2)) ∘
          fun z : V × V ↦ (z.1, z.1 + z.2))
        ((volume : Measure V).prod (volume : Measure V)) :=
      (hshear.integrable_comp hprod.aestronglyMeasurable).mpr hprod
    have hcont : Continuous (Function.uncurry fun (y u : V) ↦
        ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
          (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u)) := by
      have c1 : Continuous fun z : V × V ↦ ((Real.exp (-δ * ‖z.1‖ ^ 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (hgc.comp continuous_fst)
      have c2 : Continuous fun z : V × V ↦ ((Real.exp (-δ * ‖z.2 + z.1‖ ^ 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (hgc.comp (continuous_snd.add continuous_fst))
      have c3 : Continuous fun z : V × V ↦ φ₁ z.2 := hφc.comp continuous_snd
      exact c1.mul (c2.mul c3)
    refine Integrable.mono' (hcomp.const_mul (C * C)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    show ‖((Real.exp (-δ * ‖z.1‖ ^ 2) : ℝ) : ℂ) *
        (((Real.exp (-δ * ‖z.2 + z.1‖ ^ 2) : ℝ) : ℂ) * φ₁ z.2)‖ ≤
      C * C * (Real.exp (-δ * ‖z.1‖ ^ 2) * Real.exp (-δ * ‖z.1 + z.2‖ ^ 2))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      add_comm z.2 z.1]
    have hb := hφb z.2
    have he1 := (Real.exp_pos (-δ * ‖z.1‖ ^ 2)).le
    have he2 := (Real.exp_pos (-δ * ‖z.1 + z.2‖ ^ 2)).le
    calc Real.exp (-δ * ‖z.1‖ ^ 2) * (Real.exp (-δ * ‖z.1 + z.2‖ ^ 2) * ‖φ₁ z.2‖)
        ≤ Real.exp (-δ * ‖z.1‖ ^ 2) * (Real.exp (-δ * ‖z.1 + z.2‖ ^ 2) * (C * C)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb he2) he1
      _ = C * C * (Real.exp (-δ * ‖z.1‖ ^ 2) * Real.exp (-δ * ‖z.1 + z.2‖ ^ 2)) := by ring
  have h3 : inner ℂ w w = ∫ u : V, ∫ y : V, ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
      (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u) := by
    rw [h1, integral_congr_ae (Eventually.of_forall h2)]
    exact integral_integral_swap hk
  -- the inner integral over `y`
  have h4 : ∀ u : V, (∫ y : V, ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
      (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u)) =
      ((∫ y : V, Real.exp (-(2 * δ) * ‖y‖ ^ 2) : ℝ) : ℂ) *
        (((Real.exp (-(δ / 2) * ‖u‖ ^ 2) : ℝ) : ℂ) * φ₁ u) := by
    intro u
    have e1 : (fun y : V ↦ ((Real.exp (-δ * ‖y‖ ^ 2) : ℝ) : ℂ) *
        (((Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u)) =
        fun y : V ↦ ((Real.exp (-δ * ‖y‖ ^ 2) * Real.exp (-δ * ‖u + y‖ ^ 2) : ℝ) : ℂ) * φ₁ u := by
      funext y
      rw [Complex.ofReal_mul]
      ring
    rw [e1, integral_mul_const, integral_complex_ofReal, integral_gau_mul_shift hδ u,
      Complex.ofReal_mul]
    ring
  have hn : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w w := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
    · rw [Complex.ofReal_im]
      exact (inner_self_im (𝕜 := ℂ) w).symm
  rw [hn, h3, integral_congr_ae (Eventually.of_forall h4), integral_const_mul]

/-- The character of the Fourier transform at `ξ`. -/
def chi (ξ x : V) : ℂ := Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)

lemma norm_chi (ξ x : V) : ‖chi ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_chi (ξ : V) : Continuous (chi ξ) := by
  have h1 : Continuous fun x : V ↦ inner ℝ x ξ := continuous_id.inner continuous_const
  have h2 : Continuous fun x : V ↦ ((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul h1)
  exact Complex.continuous_exp.comp (h2.mul continuous_const)

/-- `conj (χ y)·χ x = χ (x - y)`. -/
lemma conj_chi_mul (ξ x y : V) : conj (chi ξ y) * chi ξ x = chi ξ (x - y) := by
  unfold chi
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_left]
  push_cast
  ring

/-- **G1: THE FOURIER TRANSFORM OF A GAUSSIAN DAMPING OF A MATRIX ELEMENT IS A NORM SQUARED
DIVIDED BY A GAUSSIAN INTEGRAL.** -/
theorem fourier_gauss_matrixElement (U : V → (K →L[ℂ] K))
    (hadd : ∀ x y : V, U (x + y) = (U x).comp (U y))
    (hnorm : ∀ (x : V) (w : K), ‖U x w‖ = ‖w‖)
    (hcont : ∀ w : K, Continuous fun x : V ↦ U x w) (v : K) {δ : ℝ} (hδ : 0 < δ) (ξ : V) :
    𝓕 (fun u : V ↦ ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * inner ℂ v (U u v)) ξ =
      ((‖∫ x : V, ((Real.exp (-(2 * δ) * ‖x‖ ^ 2) : ℝ) : ℂ) • (chi ξ x • U x v)‖ ^ 2 /
        ∫ y : V, Real.exp (-(4 * δ) * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  have hinner : ∀ x y : V, inner ℂ (U y v) (U x v) = inner ℂ v (U (x - y) v) := by
    intro x y
    have hx : U x v = U y (U (x - y) v) := by
      have h := hadd y (x - y)
      rw [add_sub_cancel] at h
      rw [h]
      rfl
    rw [hx]
    exact (LinearMap.norm_map_iff_inner_map_map (U y)).mp (fun z ↦ hnorm y z) v (U (x - y) v)
  have hG : (0 : ℝ) < ∫ y : V, Real.exp (-(4 * δ) * ‖y‖ ^ 2) := integral_gau_pos (by positivity)
  have h22 : (2 * (2 * δ) : ℝ) = 4 * δ := by ring
  have h2d : (2 * δ / 2 : ℝ) = δ := by ring
  have hsq : ((∫ y : V, Real.exp (-(4 * δ) * ‖y‖ ^ 2) : ℝ) : ℂ) *
        ∫ u : V, ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * (chi ξ u * inner ℂ v (U u v)) =
      ((‖∫ x : V, ((Real.exp (-(2 * δ) * ‖x‖ ^ 2) : ℝ) : ℂ) • (chi ξ x • U x v)‖ ^ 2 : ℝ) : ℂ) := by
    have h := gauss_square (V := V) (fun x : V ↦ chi ξ x • U x v)
      ((continuous_chi ξ).smul (hcont v)) ‖v‖
      (fun x ↦ le_of_eq (by rw [norm_smul, norm_chi, one_mul, hnorm]))
      (fun u : V ↦ chi ξ u * inner ℂ v (U u v))
      (fun x y ↦ by
        rw [inner_smul_left, inner_smul_right, hinner x y, ← mul_assoc, conj_chi_mul])
      (δ := 2 * δ) (by positivity)
    rw [h22, h2d] at h
    exact h
  have hF : 𝓕 (fun u : V ↦ ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * inner ℂ v (U u v)) ξ =
      ∫ u : V, ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * (chi ξ u * inner ℂ v (U u v)) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    show Complex.exp (((-2 * Real.pi * inner ℝ u ξ : ℝ) : ℂ) * Complex.I) •
        (((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * inner ℂ v (U u v)) = _
    unfold chi
    rw [smul_eq_mul]
    ring
  have hG' : ((∫ y : V, Real.exp (-(4 * δ) * ‖y‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hG.ne'
  rw [hF, Complex.ofReal_div, ← hsq]
  exact (mul_div_cancel_left₀ _ hG').symm

end Square

/-! ## G2. From the positivity to a measure -/

/-- The Gaussian damping of a function. -/
def damp (φ : V → ℂ) (δ : ℝ) (u : V) : ℂ := ((Real.exp (-δ * ‖u‖ ^ 2) : ℝ) : ℂ) * φ u

/-- **THE HYPOTHESIS OF BOCHNER'S THEOREM IN THE FORM A UNITARY GROUP SUPPLIES.** A continuous
function, bounded by its value at `0`, whose Gaussian dampings have Fourier transforms that are
real and `≥ 0` at every point. -/
structure GaussPos (φ : V → ℂ) : Prop where
  cont : Continuous φ
  bdd : ∀ x, ‖φ x‖ ≤ (φ 0).re
  pos : ∀ δ : ℝ, 0 < δ → ∀ ξ : V, ∃ r : ℝ, 0 ≤ r ∧ 𝓕 (damp φ δ) ξ = (r : ℂ)

/-- A complex Gaussian is the cast of the real one. -/
lemma cexp_gau (b : ℝ) (x : V) :
    Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) = ((Real.exp (-b * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The scales `1/(n+1)`. -/
def dseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma dseq_pos (n : ℕ) : 0 < dseq n := by
  unfold dseq
  positivity

namespace GaussPos

variable {φ : V → ℂ}

lemma mass_nonneg (h : GaussPos φ) : 0 ≤ (φ 0).re := (norm_nonneg _).trans (h.bdd 0)

lemma apply_zero (h : GaussPos φ) : φ 0 = (((φ 0).re : ℝ) : ℂ) := by
  have h1 := h.bdd 0
  have h2 : ‖φ 0‖ ^ 2 = (φ 0).re ^ 2 + (φ 0).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h6 : ‖φ 0‖ ^ 2 ≤ (φ 0).re ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 : (φ 0).im ^ 2 ≤ 0 := by linarith
  have h5 : (φ 0).im = 0 := by
    have h7 : (φ 0).im ^ 2 = 0 := le_antisymm h4 (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).mp h7
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, h5]

lemma continuous_damp (h : GaussPos φ) (δ : ℝ) : Continuous (damp φ δ) :=
  (Complex.continuous_ofReal.comp (continuous_gau (V := V) δ)).mul h.cont

lemma damp_zero (φ : V → ℂ) (δ : ℝ) : damp φ δ 0 = φ 0 := by
  unfold damp
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]

lemma norm_damp_le (h : GaussPos φ) (δ : ℝ) (u : V) :
    ‖damp φ δ u‖ ≤ (φ 0).re * Real.exp (-δ * ‖u‖ ^ 2) := by
  unfold damp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-δ * ‖u‖ ^ 2) * ‖φ u‖ ≤ Real.exp (-δ * ‖u‖ ^ 2) * (φ 0).re :=
        mul_le_mul_of_nonneg_left (h.bdd u) (Real.exp_pos _).le
    _ = (φ 0).re * Real.exp (-δ * ‖u‖ ^ 2) := mul_comm _ _

lemma integrable_damp (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) : Integrable (damp φ δ) :=
  Integrable.mono' ((integrable_gau (V := V) hδ).const_mul (φ 0).re)
    (h.continuous_damp δ).aestronglyMeasurable (Eventually.of_forall fun u ↦ h.norm_damp_le δ u)

lemma continuous_fourier_damp (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (𝓕 (damp φ δ)) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ V) Real.continuous_fourierChar
    continuous_inner (h.integrable_damp hδ)

lemma fourier_damp_eq (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) (ξ : V) :
    𝓕 (damp φ δ) ξ = (((𝓕 (damp φ δ) ξ).re : ℝ) : ℂ) := by
  obtain ⟨r, -, hr⟩ := h.pos δ hδ ξ
  rw [hr, Complex.ofReal_re]

lemma fourier_damp_nonneg (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) (ξ : V) :
    0 ≤ (𝓕 (damp φ δ) ξ).re := by
  obtain ⟨r, hr0, hr⟩ := h.pos δ hδ ξ
  rw [hr, Complex.ofReal_re]
  exact hr0

/-- The transform passed to the Gaussian: the left side is the Gaussian mean of `𝓕 (damp φ δ)`,
the right side an approximate identity applied to `damp φ δ` at `0`. -/
lemma gauss_pairing (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    ∫ w : V, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) • 𝓕 (damp φ δ) w =
      ∫ w : V, (((Real.pi : ℂ) * (c : ℂ)) ^ ((Module.finrank ℝ V : ℂ) / 2) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖(0 : V) - w‖ : ℂ) ^ 2)) • damp φ δ w := by
  have hcre : 0 < ((c : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr hc
  have J : Integrable (fun w : V ↦ Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2)) := by
    have hJ := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) hcre 0 0
    refine hJ.congr (Eventually.of_forall fun w ↦ ?_)
    show Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : V) w : ℝ) : ℂ)) = _
    rw [zero_mul, add_zero]
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner J (h.integrable_damp hδ)
  rw [flip_innerₗ] at hflip
  have hflip' : ∫ ξ : V, 𝓕 (fun w : V ↦ Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2)) ξ •
        damp φ δ ξ =
      ∫ x : V, Complex.exp (-(c : ℂ)⁻¹ * (‖x‖ : ℂ) ^ 2) • 𝓕 (damp φ δ) x := hflip
  rw [← hflip']
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  show 𝓕 (fun w : V ↦ Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2)) w • damp φ δ w =
    (((Real.pi : ℂ) * (c : ℂ)) ^ ((Module.finrank ℝ V : ℂ) / 2) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖(0 : V) - w‖ : ℂ) ^ 2)) • damp φ δ w
  rw [fourier_gaussian_innerProductSpace hcre, zero_sub, norm_neg, div_inv_eq_mul,
    div_inv_eq_mul]
  have e : -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 * (c : ℂ) =
      -(Real.pi : ℂ) ^ 2 * (c : ℂ) * (‖w‖ : ℂ) ^ 2 := by ring
  rw [e]

/-- The Gaussian means of `𝓕 (damp φ δ)` tend to `φ 0`. -/
lemma tendsto_gauss_mean (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun c : ℝ ↦ ∫ w : V, Complex.exp (-(c : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) • 𝓕 (damp φ δ) w)
      atTop (𝓝 (φ 0)) := by
  have ht := Real.tendsto_integral_gaussian_smul' (h.integrable_damp hδ)
    (h.continuous_damp δ).continuousAt (v := (0 : V))
  rw [damp_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  exact (h.gauss_pairing hδ hc).symm

/-- **THE FOURIER TRANSFORM OF A DAMPING IS INTEGRABLE, WITH THE INTEGRAL `Re φ 0`.** Monotone
convergence of its Gaussian means. -/
theorem integrable_re_fourier_damp (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : V ↦ (𝓕 (damp φ δ) ξ).re) ∧
      ∫ ξ : V, (𝓕 (damp φ δ) ξ).re = (φ 0).re := by
  have hr0 : ∀ ξ : V, 0 ≤ (𝓕 (damp φ δ) ξ).re := h.fourier_damp_nonneg hδ
  have hrc : Continuous fun ξ : V ↦ (𝓕 (damp φ δ) ξ).re :=
    Complex.continuous_re.comp (h.continuous_fourier_damp hδ)
  have hrB : ∀ ξ : V, (𝓕 (damp φ δ) ξ).re ≤ ∫ u : V, ‖damp φ δ u‖ := fun ξ ↦
    (Complex.re_le_norm _).trans (Real.norm_fourier_le_integral_norm (damp φ δ) ξ)
  have hcpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  -- the Gaussian means, as real integrals
  have hInt : ∀ n : ℕ, Integrable (fun ξ : V ↦
      Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re) := by
    intro n
    refine Integrable.mono' ((integrable_gau (V := V) (inv_pos.mpr (hcpos n))).mul_const
        (∫ u : V, ‖damp φ δ u‖))
      ((continuous_gau (V := V) _).mul hrc).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hr0 ξ)]
    exact mul_le_mul_of_nonneg_left (hrB ξ) (Real.exp_pos _).le
  have hval : ∀ n : ℕ, ((∫ ξ : V, Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) *
      (𝓕 (damp φ δ) ξ).re : ℝ) : ℂ) =
      ∫ w : V, Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2) • 𝓕 (damp φ δ) w := by
    intro n
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    show ((Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re : ℝ) : ℂ) =
      Complex.exp (-(((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ * (‖ξ‖ : ℂ) ^ 2) • 𝓕 (damp φ δ) ξ
    rw [← Complex.ofReal_inv, cexp_gau, smul_eq_mul, Complex.ofReal_mul,
      ← h.fourier_damp_eq hδ ξ]
  have hcn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlimC : Tendsto (fun n : ℕ ↦ ((∫ ξ : V, Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) *
      (𝓕 (damp φ δ) ξ).re : ℝ) : ℂ)) atTop (𝓝 (φ 0)) := by
    have hcomp := (h.tendsto_gauss_mean hδ).comp hcn
    refine hcomp.congr fun n ↦ ?_
    exact (hval n).symm
  have hlimR : Tendsto (fun n : ℕ ↦ ∫ ξ : V, Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) *
      (𝓕 (damp φ δ) ξ).re) atTop (𝓝 (φ 0).re) := by
    have hre := (Complex.continuous_re.tendsto (φ 0)).comp hlimC
    refine hre.congr fun n ↦ ?_
    exact Complex.ofReal_re _
  -- monotone convergence
  have hmono : ∀ ξ : V, Monotone fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re) := by
    intro ξ m n hmn
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hr0 ξ))
    refine Real.exp_le_exp.mpr ?_
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (hcpos m) hle
    exact mul_le_mul_of_nonneg_right (neg_le_neg hinv) (sq_nonneg _)
  have htend : ∀ ξ : V, Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re)) atTop
      (𝓝 (ENNReal.ofReal ((𝓕 (damp φ δ) ξ).re))) := by
    intro ξ
    have hz : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) atTop (𝓝 0) := by
      have h' := ((tendsto_inv_atTop_zero.comp hcn).neg).mul_const (‖ξ‖ ^ 2)
      rw [neg_zero, zero_mul] at h'
      exact h'
    have he : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2)) atTop (𝓝 1) := by
      have h' := (Real.continuous_exp.tendsto 0).comp hz
      rw [Real.exp_zero] at h'
      exact h'
    have hm := he.mul_const ((𝓕 (damp φ δ) ξ).re)
    rw [one_mul] at hm
    exact (ENNReal.continuous_ofReal.tendsto _).comp hm
  have hL := lintegral_tendsto_of_tendsto_of_monotone
    (μ := (volume : Measure V))
    (f := fun (n : ℕ) (ξ : V) ↦
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re))
    (F := fun ξ : V ↦ ENNReal.ofReal ((𝓕 (damp φ δ) ξ).re))
    (fun n ↦ (hInt n).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall hmono) (Eventually.of_forall htend)
  have hL' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ ξ : V,
      Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re)) atTop
      (𝓝 (∫⁻ ξ : V, ENNReal.ofReal ((𝓕 (damp φ δ) ξ).re))) := by
    refine hL.congr fun n ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hInt n) (Eventually.of_forall fun ξ ↦
      mul_nonneg (Real.exp_pos _).le (hr0 ξ))).symm
  have hL'' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ ξ : V,
      Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * (𝓕 (damp φ δ) ξ).re)) atTop
      (𝓝 (ENNReal.ofReal (φ 0).re)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hlimR
  have heq : ∫⁻ ξ : V, ENNReal.ofReal ((𝓕 (damp φ δ) ξ).re) = ENNReal.ofReal (φ 0).re :=
    tendsto_nhds_unique hL' hL''
  have hfi : HasFiniteIntegral (fun ξ : V ↦ (𝓕 (damp φ δ) ξ).re) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hr0), heq]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hrc.aestronglyMeasurable, hfi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hr0) hrc.aestronglyMeasurable,
    heq, ENNReal.toReal_ofReal h.mass_nonneg]

lemma integrable_fourier_damp (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (𝓕 (damp φ δ)) := by
  have hr := (h.integrable_re_fourier_damp hδ).1
  have hc : Integrable (fun ξ : V ↦ (((𝓕 (damp φ δ) ξ).re : ℝ) : ℂ)) := hr.ofReal
  refine hc.congr (Eventually.of_forall fun ξ ↦ ?_)
  exact (h.fourier_damp_eq hδ ξ).symm

/-- The measure with the density `Re 𝓕 (damp φ δ)`, carried by `ξ ↦ 2πξ`. -/
def dampMeasure (φ : V → ℂ) (δ : ℝ) : Measure V :=
  ((volume : Measure V).withDensity fun ξ ↦
    ((Real.toNNReal ((𝓕 (damp φ δ) ξ).re) : ℝ≥0) : ℝ≥0∞)).map fun ξ ↦ (2 * Real.pi) • ξ

lemma isFiniteMeasure_dampMeasure (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    IsFiniteMeasure (dampMeasure φ δ) := by
  have hfin : IsFiniteMeasure ((volume : Measure V).withDensity fun ξ ↦
      ((Real.toNNReal ((𝓕 (damp φ δ) ξ).re) : ℝ≥0) : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal (h.integrable_re_fourier_damp hδ).1.2
  unfold dampMeasure
  exact Measure.isFiniteMeasure_map _ _

/-- **THE DAMPING IS A CHARACTERISTIC FUNCTION.** Fourier inversion. -/
theorem charFun_dampMeasure (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) (x : V) :
    charFun (dampMeasure φ δ) x = damp φ δ x := by
  have hmeas : Measurable fun ξ : V ↦ Real.toNNReal ((𝓕 (damp φ δ) ξ).re) :=
    (Complex.continuous_re.comp (h.continuous_fourier_damp hδ)).measurable.real_toNNReal
  have hinv := congrFun (Continuous.fourierInv_fourier_eq (h.continuous_damp δ)
    (h.integrable_damp hδ) (h.integrable_fourier_damp hδ)) x
  rw [Real.fourierInv_eq'] at hinv
  unfold dampMeasure
  rw [charFun_map_smul, charFun_apply, integral_withDensity_eq_integral_smul hmeas, ← hinv]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  show Real.toNNReal ((𝓕 (damp φ δ) ξ).re) •
      Complex.exp (((inner ℝ ξ ((2 * Real.pi) • x) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) • 𝓕 (damp φ δ) ξ
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h.fourier_damp_nonneg hδ ξ), Complex.real_smul,
    real_inner_smul_right, smul_eq_mul, ← h.fourier_damp_eq hδ ξ, mul_comm]

lemma dampMeasure_real_univ (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    (dampMeasure φ δ).real Set.univ = (φ 0).re := by
  have h0 := h.charFun_dampMeasure hδ 0
  rw [charFun_zero, damp_zero, h.apply_zero] at h0
  exact Complex.ofReal_injective h0

lemma dampMeasure_univ (h : GaussPos φ) {δ : ℝ} (hδ : 0 < δ) :
    dampMeasure φ δ Set.univ = ENNReal.ofReal (φ 0).re := by
  have hfin := h.isFiniteMeasure_dampMeasure hδ
  rw [← h.dampMeasure_real_univ hδ]
  exact (ofReal_measureReal (measure_ne_top _ _)).symm

/-- **G2: BOCHNER'S THEOREM FROM THE POSITIVITY.** -/
theorem exists_measure (h : GaussPos φ) :
    ∃ μ : Measure V, IsFiniteMeasure μ ∧ ∀ x, charFun μ x = φ x := by
  rcases h.mass_nonneg.eq_or_lt with hM | hM
  · refine ⟨0, inferInstance, fun x ↦ ?_⟩
    rw [charFun_zero_measure]
    have hb := h.bdd x
    rw [← hM] at hb
    exact (norm_le_zero_iff.mp hb).symm
  · have hMne : ENNReal.ofReal (φ 0).re ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
    have hfin : ∀ n : ℕ, IsFiniteMeasure (dampMeasure φ (dseq n)) := fun n ↦
      h.isFiniteMeasure_dampMeasure (dseq_pos n)
    have hP : ∀ n : ℕ, IsProbabilityMeasure
        ((ENNReal.ofReal (φ 0).re)⁻¹ • dampMeasure φ (dseq n)) := fun n ↦ ⟨by
      rw [Measure.smul_apply, smul_eq_mul, h.dampMeasure_univ (dseq_pos n)]
      exact ENNReal.inv_mul_cancel hMne ENNReal.ofReal_ne_top⟩
    have hchar : ∀ (n : ℕ) (x : V),
        charFun ((ENNReal.ofReal (φ 0).re)⁻¹ • dampMeasure φ (dseq n)) x =
          (((φ 0).re : ℝ) : ℂ)⁻¹ * damp φ (dseq n) x := by
      intro n x
      rw [charFun_apply, integral_smul_measure, ← charFun_apply,
        h.charFun_dampMeasure (dseq_pos n), ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le,
        Complex.real_smul, Complex.ofReal_inv]
    have hf0 : ContinuousAt (fun x : V ↦ (((φ 0).re : ℝ) : ℂ)⁻¹ * φ x) 0 :=
      (continuous_const.mul h.cont).continuousAt
    have hlim : ∀ t : V, Tendsto (fun n : ℕ ↦
        charFun ((ENNReal.ofReal (φ 0).re)⁻¹ • dampMeasure φ (dseq n)) t) atTop
        (𝓝 ((((φ 0).re : ℝ) : ℂ)⁻¹ * φ t)) := by
      intro t
      have hz : Tendsto (fun n : ℕ ↦ -(dseq n) * ‖t‖ ^ 2) atTop (𝓝 0) := by
        have h' := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg).mul_const (‖t‖ ^ 2)
        rw [neg_zero, zero_mul] at h'
        exact h'
      have he : Tendsto (fun n : ℕ ↦ Real.exp (-(dseq n) * ‖t‖ ^ 2)) atTop (𝓝 1) := by
        have h' := (Real.continuous_exp.tendsto 0).comp hz
        rw [Real.exp_zero] at h'
        exact h'
      have hd : Tendsto (fun n : ℕ ↦ damp φ (dseq n) t) atTop (𝓝 (φ t)) := by
        have h' := ((Complex.continuous_ofReal.tendsto 1).comp he).mul_const (φ t)
        rw [Complex.ofReal_one, one_mul] at h'
        exact h'
      have hm := hd.const_mul ((((φ 0).re : ℝ) : ℂ)⁻¹)
      refine hm.congr fun n ↦ ?_
      exact (hchar n t).symm
    have htight := isTightMeasureSet_of_tendsto_charFun
      (μ := fun n : ℕ ↦ (ENNReal.ofReal (φ 0).re)⁻¹ • dampMeasure φ (dseq n)) hf0 hlim
    obtain ⟨P', hP'⟩ : ∃ P' : ℕ → ProbabilityMeasure V, ∀ n,
        ((P' n : ProbabilityMeasure V) : Measure V) =
          (ENNReal.ofReal (φ 0).re)⁻¹ • dampMeasure φ (dseq n) :=
      ⟨fun n ↦ ⟨_, hP n⟩, fun n ↦ rfl⟩
    have htight' : IsTightMeasureSet
        {x : Measure V | ∃ μ ∈ Set.range P', ((μ : ProbabilityMeasure V) : Measure V) = x} := by
      refine htight.subset ?_
      rintro m ⟨μ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hP' n).symm⟩
    have hcomp := isCompact_closure_of_isTightMeasureSet htight'
    obtain ⟨a, -, ν, hν, ha⟩ := hcomp.tendsto_subseq (x := P')
      (fun n ↦ subset_closure ⟨n, rfl⟩)
    have hchar_a : ∀ t : V, charFun ((a : ProbabilityMeasure V) : Measure V) t =
        (((φ 0).re : ℝ) : ℂ)⁻¹ * φ t := by
      intro t
      have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp ha) t
      have h2 := (hlim t).comp hν.tendsto_atTop
      refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
      show charFun ((ENNReal.ofReal (φ 0).re)⁻¹ • dampMeasure φ (dseq (ν n))) t = _
      rw [← hP' (ν n)]
      rfl
    refine ⟨ENNReal.ofReal (φ 0).re • ((a : ProbabilityMeasure V) : Measure V),
      Measure.smul_finite _ ENNReal.ofReal_ne_top, fun x ↦ ?_⟩
    rw [charFun_apply, integral_smul_measure, ← charFun_apply, hchar_a x,
      ENNReal.toReal_ofReal hM.le, Complex.real_smul, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM.ne'), one_mul]

/-- **G3: THE MEASURE IS UNIQUE.** -/
theorem existsUnique_measure (h : GaussPos φ) :
    ∃! μ : Measure V, IsFiniteMeasure μ ∧ ∀ x, charFun μ x = φ x := by
  obtain ⟨μ, hμ, hc⟩ := h.exists_measure
  refine ⟨μ, ⟨hμ, hc⟩, fun ν hν ↦ ?_⟩
  have hν1 : IsFiniteMeasure ν := hν.1
  exact Measure.ext_of_charFun (funext fun x ↦ (hν.2 x).trans (hc x).symm)

end GaussPos

/-! ## G4. The group -/

section Group

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A matrix element of a norm-preserving, additive, strongly continuous family of operators with
`U 0 = 1` has the positivity of G2. -/
theorem gaussPos_matrixElement (U : V → (K →L[ℂ] K)) (h0 : U 0 = 1)
    (hadd : ∀ x y : V, U (x + y) = (U x).comp (U y))
    (hnorm : ∀ (x : V) (w : K), ‖U x w‖ = ‖w‖)
    (hcont : ∀ w : K, Continuous fun x : V ↦ U x w) (v : K) :
    GaussPos (fun x : V ↦ inner ℂ v (U x v)) := by
  have hzero : (inner ℂ v (U 0 v)).re = ‖v‖ ^ 2 := by
    rw [h0]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  refine ⟨continuous_const.inner (hcont v), fun x ↦ ?_, fun δ hδ ξ ↦ ?_⟩
  · show ‖inner ℂ v (U x v)‖ ≤ (inner ℂ v (U 0 v)).re
    rw [hzero]
    calc ‖inner ℂ v (U x v)‖ ≤ ‖v‖ * ‖U x v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ ^ 2 := by rw [hnorm]; ring
  · exact ⟨_, div_nonneg (sq_nonneg _) (integral_gau_pos (V := V) (b := 4 * δ) (by positivity)).le,
      fourier_gauss_matrixElement U hadd hnorm hcont v hδ ξ⟩

/-- **G4: THE MEASURE OF A VECTOR FOR A UNITARY GROUP OF `V`.** Exactly one finite measure whose
characteristic function is the matrix element `x ↦ ⟪v, U x v⟫`. -/
theorem unitaryGroup_existsUnique_measure (U : V → (K →L[ℂ] K)) (h0 : U 0 = 1)
    (hadd : ∀ x y : V, U (x + y) = (U x).comp (U y))
    (hnorm : ∀ (x : V) (w : K), ‖U x w‖ = ‖w‖)
    (hcont : ∀ w : K, Continuous fun x : V ↦ U x w) (v : K) :
    ∃! μ : Measure V, IsFiniteMeasure μ ∧ ∀ x, charFun μ x = inner ℂ v (U x v) :=
  (gaussPos_matrixElement U h0 hadd hnorm hcont v).existsUnique_measure

/-- The mass of the measure of a vector is the square of its norm. -/
theorem unitaryGroup_measure_real_univ (U : V → (K →L[ℂ] K)) (h0 : U 0 = 1) (v : K)
    {μ : Measure V} (hμ : ∀ x, charFun μ x = inner ℂ v (U x v)) :
    μ.real Set.univ = ‖v‖ ^ 2 := by
  have h := hμ 0
  rw [charFun_zero, h0] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

end Group

end

end Aperanton.BochnerUnitary

#print axioms Aperanton.BochnerUnitary.gauss_square
#print axioms Aperanton.BochnerUnitary.fourier_gauss_matrixElement
#print axioms Aperanton.BochnerUnitary.GaussPos.integrable_re_fourier_damp
#print axioms Aperanton.BochnerUnitary.GaussPos.charFun_dampMeasure
#print axioms Aperanton.BochnerUnitary.GaussPos.exists_measure
#print axioms Aperanton.BochnerUnitary.GaussPos.existsUnique_measure
#print axioms Aperanton.BochnerUnitary.gaussPos_matrixElement
#print axioms Aperanton.BochnerUnitary.unitaryGroup_existsUnique_measure
#print axioms Aperanton.BochnerUnitary.unitaryGroup_measure_real_univ
