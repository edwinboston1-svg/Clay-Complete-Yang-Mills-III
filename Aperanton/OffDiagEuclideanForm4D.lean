/-
  Aperanton/OffDiagEuclideanForm4D.lean -- THE EUCLIDEAN FORM OF THE MEASURE OF A VECTOR: THE
  MATRIX ELEMENT OF `e^{-zH}` TIMES A TRANSLATION IS A LAPLACE TRANSFORM IN THE ENERGY AND A FOURIER
  TRANSFORM IN SPACETIME OF ONE MEASURE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file), row L1.

  `U(x) = stOp U x`, `m(q, x) = minkowskiInner4 q x`, `μ_v = momentumMeasure hL v`,
  `A^z = hpow (osGen D) z` (at a real `τ > 0` it is `Cx.map (osSemigroup D τ)`).

  What is proved, for a datum with the laws of the translations whose energy measures have no mass
  at `λ = 0`.
   L1  `inner_hpow_stOp_eq_integral`: for `Re z > 0`, every complex `v`, every `x`:
       `⟪v, A^z U(x) v⟫ = ∫ e^{-z q₀} e^{i·m(q,x)} dμ_v(q)`.
       `inner_semigroup_stOp_eq_integral`: the same at a real `τ > 0`, in the words of the page.
   Its steps: `inner_hpow_eq_momentum` (`⟪v, A^z v⟫ = ∫ e^{-z q₀} dμ_v`); `momentumMeasure_tilt`
   (for `‖c‖ = 1` the measure of `v + c·U(x)v` is `(2 + 2 Re(c e^{i·m(q,x)}))·μ_v`);
   `momentumMeasure_stOp` (the measure of `U(x)v` is `μ_v`).

  Nothing here uses a rotation, a reflection positivity beyond the datum's, or a family.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagMomentumMeasure4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary

noncomputable section

/-! ## The phase and the damping -/

lemma minkowskiInner4_add_right (q x y : Spacetime4) :
    minkowskiInner4 q (x + y) = minkowskiInner4 q x + minkowskiInner4 q y := by
  unfold minkowskiInner4
  simp only [Pi.add_apply]
  ring

lemma minkowskiInner4_sub_right (q x y : Spacetime4) :
    minkowskiInner4 q (x - y) = minkowskiInner4 q x - minkowskiInner4 q y := by
  unfold minkowskiInner4
  simp only [Pi.sub_apply]
  ring

/-- The phase `e^{i·m(q,x)}`. -/
def mPhase (x q : Spacetime4) : ℂ := Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))

lemma norm_mPhase (x q : Spacetime4) : ‖mPhase x q‖ = 1 := by
  unfold mPhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma mPhase_add (x y q : Spacetime4) : mPhase (x + y) q = mPhase x q * mPhase y q := by
  unfold mPhase
  rw [minkowskiInner4_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma mPhase_sub (x y q : Spacetime4) : mPhase (x - y) q = mPhase x q * conj (mPhase y q) := by
  unfold mPhase
  rw [← Complex.exp_conj, ← Complex.exp_add, minkowskiInner4_sub_right]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma continuous_mPhase (x : Spacetime4) : Continuous (mPhase x) := by
  have c : Continuous fun q : Spacetime4 ↦ minkowskiInner4 q x :=
    continuous_minkowski.comp (continuous_const.prodMk continuous_id)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp c))

/-- The damping `e^{-z q₀}`. -/
def eDamp (z : ℂ) (q : Spacetime4) : ℂ := Complex.exp (-(z * ((q 0 : ℝ) : ℂ)))

lemma norm_eDamp (z : ℂ) (q : Spacetime4) : ‖eDamp z q‖ = Real.exp (-(z.re * q 0)) := by
  unfold eDamp
  rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

lemma continuous_eDamp (z : ℂ) : Continuous (eDamp z) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))).neg

/-! ## The density of a vector plus a translate of itself -/

/-- The density `|1 + c·e^{i·m(q,x)}|² = 2 + 2 Re(c·e^{i·m(q,x)})` at `‖c‖ = 1`. -/
def tiltDens (c : ℂ) (x q : Spacetime4) : ℝ := 2 + 2 * (c * mPhase x q).re

lemma continuous_tiltDens (c : ℂ) (x : Spacetime4) : Continuous (tiltDens c x) :=
  continuous_const.add (continuous_const.mul
    (Complex.continuous_re.comp (continuous_const.mul (continuous_mPhase x))))

lemma tiltDens_nonneg {c : ℂ} (hc : ‖c‖ = 1) (x q : Spacetime4) : 0 ≤ tiltDens c x q := by
  unfold tiltDens
  have h1 : |(c * mPhase x q).re| ≤ ‖c * mPhase x q‖ := Complex.abs_re_le_norm _
  rw [norm_mul, hc, norm_mPhase, mul_one] at h1
  have h2 := (abs_le.mp h1).1
  linarith

lemma tiltDens_le {c : ℂ} (hc : ‖c‖ = 1) (x q : Spacetime4) : tiltDens c x q ≤ 4 := by
  unfold tiltDens
  have h1 : |(c * mPhase x q).re| ≤ ‖c * mPhase x q‖ := Complex.abs_re_le_norm _
  rw [norm_mul, hc, norm_mPhase, mul_one] at h1
  have h2 := (abs_le.mp h1).2
  linarith

/-- The four densities of the polarisation add up to four times the phase. -/
lemma tiltDens_combo (x q : Spacetime4) :
    ((tiltDens 1 x q : ℝ) : ℂ) - ((tiltDens (-1) x q : ℝ) : ℂ)
      - Complex.I * ((tiltDens Complex.I x q : ℝ) : ℂ)
      + Complex.I * ((tiltDens (-Complex.I) x q : ℝ) : ℂ) = 4 * mPhase x q := by
  have h1 : tiltDens 1 x q = 2 + 2 * (mPhase x q).re := by
    unfold tiltDens
    rw [one_mul]
  have h2 : tiltDens (-1) x q = 2 - 2 * (mPhase x q).re := by
    unfold tiltDens
    rw [neg_one_mul, Complex.neg_re]
    ring
  have h3 : tiltDens Complex.I x q = 2 - 2 * (mPhase x q).im := by
    unfold tiltDens
    rw [Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have h4 : tiltDens (-Complex.I) x q = 2 + 2 * (mPhase x q).im := by
    unfold tiltDens
    rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [h1, h2, h3, h4]
  conv_rhs => rw [← Complex.re_add_im (mPhase x q)]
  push_cast
  ring

/-- The measure `(2 + 2 Re(c·e^{i·m(q,x)}))·μ`. -/
def tiltMeasure (μ : Measure Spacetime4) (c : ℂ) (x : Spacetime4) : Measure Spacetime4 :=
  μ.withDensity fun q ↦ ENNReal.ofReal (tiltDens c x q)

lemma isFiniteMeasure_tiltMeasure (μ : Measure Spacetime4) [IsFiniteMeasure μ] {c : ℂ}
    (hc : ‖c‖ = 1) (x : Spacetime4) : IsFiniteMeasure (tiltMeasure μ c x) := by
  have hi : Integrable (tiltDens c x) μ :=
    Integrable.of_bound (continuous_tiltDens c x).aestronglyMeasurable 4
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tiltDens_nonneg hc x q)]
        exact tiltDens_le hc x q)
  exact isFiniteMeasure_withDensity_ofReal hi.2

lemma integral_tiltMeasure (μ : Measure Spacetime4) {c : ℂ} (hc : ‖c‖ = 1) (x : Spacetime4)
    (g : Spacetime4 → ℂ) :
    ∫ q : Spacetime4, g q ∂(tiltMeasure μ c x) =
      ∫ q : Spacetime4, ((tiltDens c x q : ℝ) : ℂ) * g q ∂μ := by
  unfold tiltMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_tiltDens c x).measurable.ennreal_ofReal
    (Eventually.of_forall fun q ↦ ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show (ENNReal.ofReal (tiltDens c x q)).toReal • g q = ((tiltDens c x q : ℝ) : ℂ) * g q
  rw [ENNReal.toReal_ofReal (tiltDens_nonneg hc x q), Complex.real_smul]

/-- The integral of a sum of four integrable functions. -/
lemma integral_add_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C F : α → ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hF : Integrable F μ) :
    ∫ x, (A x + B x + C x + F x) ∂μ =
      ∫ x, A x ∂μ + ∫ x, B x ∂μ + ∫ x, C x ∂μ + ∫ x, F x ∂μ := by
  have h1 : ∫ x, (A x + B x + C x + F x) ∂μ = ∫ x, (A x + B x + C x) ∂μ + ∫ x, F x ∂μ :=
    integral_add ((hA.add hB).add hC) hF
  have h2 : ∫ x, (A x + B x + C x) ∂μ = ∫ x, (A x + B x) ∂μ + ∫ x, C x ∂μ :=
    integral_add (hA.add hB) hC
  have h3 : ∫ x, (A x + B x) ∂μ = ∫ x, A x ∂μ + ∫ x, B x ∂μ := integral_add hA hB
  rw [h1, h2, h3]

section Laws

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

lemma stOp_apply_add (hL : OSSpaceTimeLaws D U) (x y : Spacetime4) (w : OSHilbertC D) :
    stOp U (x + y) w = stOp U x (stOp U y w) := by
  rw [stOp_add hL]
  rfl

/-- The translations commute. -/
lemma stOp_comm (hL : OSSpaceTimeLaws D U) (x y : Spacetime4) (w : OSHilbertC D) :
    stOp U y (stOp U x w) = stOp U x (stOp U y w) := by
  rw [← stOp_apply_add hL y x w, ← stOp_apply_add hL x y w, add_comm]

/-- **THE MEASURE OF A TRANSLATED VECTOR IS THE MEASURE OF THE VECTOR.** -/
theorem momentumMeasure_stOp (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) (x : Spacetime4) :
    momentumMeasure hL (stOp U x v) = momentumMeasure hL v := by
  refine momentumMeasure_unique hL (stOp U x v) fun y ↦ ?_
  rw [stOp_comm hL x y v, inner_stOp hL x v (stOp U y v)]
  exact momentumMeasure_spec hL v y

/-- **THE MEASURE OF A VECTOR PLUS A UNIT MULTIPLE OF A TRANSLATE OF ITSELF**: for `‖c‖ = 1`,
`μ_{v + c·U(x)v} = (2 + 2 Re(c·e^{i·m(q,x)}))·μ_v`. -/
theorem momentumMeasure_tilt (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) (x : Spacetime4)
    {c : ℂ} (hc : ‖c‖ = 1) :
    momentumMeasure hL (v + c • stOp U x v) = tiltMeasure (momentumMeasure hL v) c x := by
  have : IsFiniteMeasure (tiltMeasure (momentumMeasure hL v) c x) :=
    isFiniteMeasure_tiltMeasure (momentumMeasure hL v) hc x
  refine momentumMeasure_unique hL (v + c • stOp U x v) fun y ↦ ?_
  show inner ℂ (v + c • stOp U x v) (stOp U y (v + c • stOp U x v)) =
    ∫ q : Spacetime4, mPhase y q ∂(tiltMeasure (momentumMeasure hL v) c x)
  have hvv : ∀ a : Spacetime4, inner ℂ v (stOp U a v) =
      ∫ q : Spacetime4, mPhase a q ∂(momentumMeasure hL v) := fun a ↦ momentumMeasure_spec hL v a
  have hint : ∀ g : Spacetime4 → ℂ, Continuous g → (∀ q, ‖g q‖ ≤ 1) →
      Integrable g (momentumMeasure hL v) := fun g hg hb ↦
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)
  -- the three matrix elements beside `⟪v, U(y) v⟫`
  have e1 : inner ℂ v (stOp U y (stOp U x v)) =
      ∫ q : Spacetime4, mPhase y q * mPhase x q ∂(momentumMeasure hL v) := by
    rw [← stOp_apply_add hL y x v, hvv]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ mPhase_add y x q)
  have e2 : inner ℂ (stOp U x v) (stOp U y v) =
      ∫ q : Spacetime4, mPhase y q * conj (mPhase x q) ∂(momentumMeasure hL v) := by
    have hxy : x + (y - x) = y := by abel
    have h : stOp U y v = stOp U x (stOp U (y - x) v) := by
      rw [← stOp_apply_add hL x (y - x) v, hxy]
    rw [h, inner_stOp hL x v (stOp U (y - x) v), hvv]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ mPhase_sub y x q)
  have e3 : inner ℂ (stOp U x v) (stOp U y (stOp U x v)) =
      ∫ q : Spacetime4, mPhase y q ∂(momentumMeasure hL v) := by
    rw [stOp_comm hL x y v, inner_stOp hL x v (stOp U y v)]
    exact hvv y
  have hexp : inner ℂ (v + c • stOp U x v) (stOp U y (v + c • stOp U x v)) =
      inner ℂ v (stOp U y v) + c * inner ℂ v (stOp U y (stOp U x v))
        + conj c * inner ℂ (stOp U x v) (stOp U y v)
        + inner ℂ (stOp U x v) (stOp U y (stOp U x v)) := by
    have hcc : conj c * c = 1 := by
      rw [Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    linear_combination (inner ℂ (stOp U x v) (stOp U y (stOp U x v))) * hcc
  have h1 : Integrable (fun q : Spacetime4 ↦ mPhase y q) (momentumMeasure hL v) :=
    hint _ (continuous_mPhase y) fun q ↦ (norm_mPhase y q).le
  have h2 : Integrable (fun q : Spacetime4 ↦ c * (mPhase y q * mPhase x q))
      (momentumMeasure hL v) := by
    refine hint _ (continuous_const.mul ((continuous_mPhase y).mul (continuous_mPhase x)))
      fun q ↦ ?_
    rw [norm_mul, norm_mul, hc, norm_mPhase, norm_mPhase]
    norm_num
  have h3 : Integrable (fun q : Spacetime4 ↦ conj c * (mPhase y q * conj (mPhase x q)))
      (momentumMeasure hL v) := by
    refine hint _ (continuous_const.mul ((continuous_mPhase y).mul
      (Complex.continuous_conj.comp (continuous_mPhase x)))) fun q ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hc, norm_mPhase, norm_mPhase]
    norm_num
  have hsum : inner ℂ (v + c • stOp U x v) (stOp U y (v + c • stOp U x v)) =
      ∫ q : Spacetime4, (mPhase y q + c * (mPhase y q * mPhase x q)
        + conj c * (mPhase y q * conj (mPhase x q)) + mPhase y q) ∂(momentumMeasure hL v) := by
    rw [integral_add_four h1 h2 h3 h1, integral_const_mul, integral_const_mul, hexp, hvv y, e1,
      e2, e3]
  rw [hsum, integral_tiltMeasure _ hc x]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show mPhase y q + c * (mPhase y q * mPhase x q)
      + conj c * (mPhase y q * conj (mPhase x q)) + mPhase y q =
    ((tiltDens c x q : ℝ) : ℂ) * mPhase y q
  have ht : ((tiltDens c x q : ℝ) : ℂ) = 2 + (c * mPhase x q + conj (c * mPhase x q)) := by
    unfold tiltDens
    rw [Complex.add_conj]
    push_cast
    ring
  rw [ht, map_mul]
  ring

/-! ## The Laplace transform in the energy -/

/-- Almost everywhere for the measure of a vector the damping is at most `1`: the measure has no
mass at a negative energy. -/
lemma ae_norm_eDamp_le (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) {z : ℂ} (hz : 0 < z.re) :
    ∀ᵐ q ∂(momentumMeasure hL v), ‖eDamp z q‖ ≤ 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) (momentumMeasure_nonneg hL v h0)
  show q 0 < 0
  by_contra hge
  refine hq ?_
  show ‖eDamp z q‖ ≤ 1
  rw [norm_eDamp, Real.exp_le_one_iff]
  have hprod : 0 ≤ z.re * q 0 := mul_nonneg hz.le (not_lt.mp hge)
  linarith

/-- **THE EXPECTATION OF `A^z` IN A VECTOR IS THE LAPLACE TRANSFORM, IN THE ENERGY, OF ITS
MEASURE**: `⟪v, A^z v⟫ = ∫ e^{-z q₀} dμ_v`, for `Re z > 0`. -/
theorem inner_hpow_eq_momentum (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) {z : ℂ} (hz : 0 < z.re) :
    inner ℂ v (hpow (osGen D) z v) = ∫ q : Spacetime4, eDamp z q ∂(momentumMeasure hL v) := by
  have hc : Continuous fun e : ℝ ↦ Complex.exp (-(z * (e : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg
  have hmap1 : ∫ e : ℝ, Complex.exp (-(z * (e : ℂ)))
        ∂((momentumMeasure hL v).map fun q : Spacetime4 ↦ q 0) =
      ∫ q : Spacetime4, Complex.exp (-(z * ((q 0 : ℝ) : ℂ))) ∂(momentumMeasure hL v) :=
    integral_map (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable
  have hmap2 : ∫ e : ℝ, Complex.exp (-(z * (e : ℂ))) ∂((energyMeasure D v).map energyOf) =
      ∫ x : Set.Icc (0 : ℝ) 1, Complex.exp (-(z * ((energyOf x : ℝ) : ℂ)))
        ∂(energyMeasure D v) :=
    integral_map measurable_energyOf.aemeasurable hc.aestronglyMeasurable
  have hE : ∫ q : Spacetime4, eDamp z q ∂(momentumMeasure hL v) =
      ∫ x : Set.Icc (0 : ℝ) 1, Complex.exp (-(z * ((energyOf x : ℝ) : ℂ)))
        ∂(energyMeasure D v) := by
    show ∫ q : Spacetime4, Complex.exp (-(z * ((q 0 : ℝ) : ℂ))) ∂(momentumMeasure hL v) = _
    rw [← hmap1, momentumMeasure_map_energy hL v h0, hmap2]
  rw [inner_hpow_eq_integral D v hz, hE]
  refine integral_congr_ae ?_
  have hsub : {x : Set.Icc (0 : ℝ) 1 | ¬ ((x : ℝ) : ℂ) ^ z =
      Complex.exp (-(z * ((energyOf x : ℝ) : ℂ)))} ⊆
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} := by
    intro x hx
    by_contra hne
    refine hx ?_
    have hpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hne)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le]
    congr 1
    show ((Real.log (x : ℝ) : ℝ) : ℂ) * z = -(z * ((-Real.log (x : ℝ) : ℝ) : ℂ))
    push_cast
    ring
  exact measure_mono_null hsub h0

lemma integrable_tilt_eDamp (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) {z : ℂ} (hz : 0 < z.re)
    {c : ℂ} (hc : ‖c‖ = 1) (x : Spacetime4) :
    Integrable (fun q : Spacetime4 ↦ ((tiltDens c x q : ℝ) : ℂ) * eDamp z q)
      (momentumMeasure hL v) := by
  refine Integrable.of_bound
    ((Complex.continuous_ofReal.comp (continuous_tiltDens c x)).mul
      (continuous_eDamp z)).aestronglyMeasurable 4 ?_
  filter_upwards [ae_norm_eDamp_le hL v h0 hz] with q hq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tiltDens_nonneg hc x q)]
  calc tiltDens c x q * ‖eDamp z q‖ ≤ 4 * 1 :=
        mul_le_mul (tiltDens_le hc x q) hq (norm_nonneg _) (by norm_num)
    _ = 4 := mul_one 4

/-! ## L1. The Euclidean form -/

/-- **L1: THE EUCLIDEAN FORM.**  For a datum with the laws of the translations whose energy
measures have no mass at `λ = 0`, every complex `v`, every `z` with `Re z > 0` and every `x`:
`⟪v, A^z U(x) v⟫ = ∫ e^{-z q₀} e^{i·m(q,x)} dμ_v(q)`. -/
theorem inner_hpow_stOp_eq_integral (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) {z : ℂ} (hz : 0 < z.re) (x : Spacetime4) :
    inner ℂ v (hpow (osGen D) z (stOp U x v)) =
      ∫ q : Spacetime4, eDamp z q * mPhase x q ∂(momentumMeasure hL v) := by
  have hD : ∀ c : ℂ, ‖c‖ = 1 →
      inner ℂ (v + c • stOp U x v) (hpow (osGen D) z (v + c • stOp U x v)) =
        ∫ q : Spacetime4, ((tiltDens c x q : ℝ) : ℂ) * eDamp z q ∂(momentumMeasure hL v) := by
    intro c hc
    rw [inner_hpow_eq_momentum hL (v + c • stOp U x v) (h0 _) hz, momentumMeasure_tilt hL v x hc,
      integral_tiltMeasure _ hc x]
  have hI : ∀ c : ℂ, ‖c‖ = 1 →
      Integrable (fun q : Spacetime4 ↦ ((tiltDens c x q : ℝ) : ℂ) * eDamp z q)
        (momentumMeasure hL v) := fun c hc ↦ integrable_tilt_eDamp hL v (h0 v) hz hc x
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have n3 : ‖Complex.I‖ = 1 := Complex.norm_I
  have n4 : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hpol : inner ℂ v (hpow (osGen D) z (stOp U x v)) = (1 / 4 : ℂ) *
      (inner ℂ (v + (1 : ℂ) • stOp U x v) (hpow (osGen D) z (v + (1 : ℂ) • stOp U x v))
        - inner ℂ (v + (-1 : ℂ) • stOp U x v) (hpow (osGen D) z (v + (-1 : ℂ) • stOp U x v))
        - Complex.I * inner ℂ (v + Complex.I • stOp U x v)
            (hpow (osGen D) z (v + Complex.I • stOp U x v))
        + Complex.I * inner ℂ (v + (-Complex.I) • stOp U x v)
            (hpow (osGen D) z (v + (-Complex.I) • stOp U x v))) := by
    rw [inner_polarization (hpow (osGen D) z) v (stOp U x v), one_smul, neg_one_smul, neg_smul,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hC : Integrable (fun q : Spacetime4 ↦
      Complex.I * (((tiltDens Complex.I x q : ℝ) : ℂ) * eDamp z q)) (momentumMeasure hL v) :=
    (hI Complex.I n3).const_mul Complex.I
  have hF : Integrable (fun q : Spacetime4 ↦
      Complex.I * (((tiltDens (-Complex.I) x q : ℝ) : ℂ) * eDamp z q)) (momentumMeasure hL v) :=
    (hI (-Complex.I) n4).const_mul Complex.I
  have hsum : ∫ q : Spacetime4, (1 / 4 : ℂ) *
        (((tiltDens 1 x q : ℝ) : ℂ) * eDamp z q - ((tiltDens (-1) x q : ℝ) : ℂ) * eDamp z q
          - Complex.I * (((tiltDens Complex.I x q : ℝ) : ℂ) * eDamp z q)
          + Complex.I * (((tiltDens (-Complex.I) x q : ℝ) : ℂ) * eDamp z q))
          ∂(momentumMeasure hL v) =
      (1 / 4 : ℂ) *
        (∫ q : Spacetime4, ((tiltDens 1 x q : ℝ) : ℂ) * eDamp z q ∂(momentumMeasure hL v)
          - ∫ q : Spacetime4, ((tiltDens (-1) x q : ℝ) : ℂ) * eDamp z q ∂(momentumMeasure hL v)
          - Complex.I * ∫ q : Spacetime4, ((tiltDens Complex.I x q : ℝ) : ℂ) * eDamp z q
              ∂(momentumMeasure hL v)
          + Complex.I * ∫ q : Spacetime4, ((tiltDens (-Complex.I) x q : ℝ) : ℂ) * eDamp z q
              ∂(momentumMeasure hL v)) := by
    rw [integral_const_mul, integral_four (hI 1 n1) (hI (-1) n2) hC hF, integral_const_mul,
      integral_const_mul]
  rw [hpol, hD 1 n1, hD (-1) n2, hD Complex.I n3, hD (-Complex.I) n4, ← hsum]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show (1 / 4 : ℂ) *
      (((tiltDens 1 x q : ℝ) : ℂ) * eDamp z q - ((tiltDens (-1) x q : ℝ) : ℂ) * eDamp z q
        - Complex.I * (((tiltDens Complex.I x q : ℝ) : ℂ) * eDamp z q)
        + Complex.I * (((tiltDens (-Complex.I) x q : ℝ) : ℂ) * eDamp z q)) =
    eDamp z q * mPhase x q
  linear_combination (eDamp z q / 4) * tiltDens_combo x q

/-- **L1, AT A REAL EUCLIDEAN TIME, IN THE WORDS OF THE PAGE**: for `τ > 0`,
`⟪v, e^{-τH} U(x) v⟫ = ∫ e^{-τ q₀} e^{i·m(q,x)} dμ_v(q)`. -/
theorem inner_semigroup_stOp_eq_integral (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) {τ : ℝ} (hτ : 0 < τ) (x : Spacetime4) :
    inner ℂ v (Cx.map (osSemigroup D τ) (stOp U x v)) =
      ∫ q : Spacetime4, ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂(momentumMeasure hL v) := by
  have hz : 0 < ((τ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hτ
  rw [← hpow_osGen_ofReal D hτ, inner_hpow_stOp_eq_integral hL h0 v hz x]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show Complex.exp (-(((τ : ℝ) : ℂ) * ((q 0 : ℝ) : ℂ))) * mPhase x q =
    ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  rfl

end Laws

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_stOp
#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_tilt
#print axioms Aperanton.OffDiagOSDatum.inner_hpow_eq_momentum
#print axioms Aperanton.OffDiagOSDatum.inner_hpow_stOp_eq_integral
#print axioms Aperanton.OffDiagOSDatum.inner_semigroup_stOp_eq_integral
