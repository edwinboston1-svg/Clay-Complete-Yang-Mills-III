/-
  Aperanton/RotationSupport4D.lean -- A FINITE MEASURE ON THE MOMENTA WHOSE LAPLACE-FOURIER
  TRANSFORM IS A FUNCTION OF `√((τ + 2t₁)² + ‖y‖²)` IS CARRIED BY THE CLOSED FORWARD CONE, AND BY
  THE MASS SHELL WHEN IT HAS NO MASS AT AN ENERGY BELOW `Δ`.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file): the part of rows C1 and C2 that
  names no datum.  A measure and its transform; no operator, no family.

  `spDot y q = y·q⃗`, `spNormSq y = ‖y‖²`.  `RotProp μ t₁`: for every `τ > 0` and `y`,
  `∫ e^{-τ q₀} e^{-i y·q⃗} dμ = ∫ e^{-(√((τ + 2t₁)² + ‖y‖²) - 2t₁) q₀} dμ`.

  What is proved, for a finite `μ` with `RotProp μ t₁`, `t₁ > 0`, and no mass at `q₀ < Δ`, `Δ ≥ 0`.
   `rot_exp_bound`: for `‖β‖ < 1`, `λ > 0`:
       `∫ e^{-λ(q₀ - β·q⃗ - √(1 - ‖β‖²)Δ)} dμ ≤ e^{2t₁Δ} μ(univ)` (from the strip lemma S1).
   `rot_null_halfspace`: `μ{q₀ - β·q⃗ < √(1 - ‖β‖²)Δ} = 0`.
   `rot_null_exists`: the union of those sets over all `‖β‖ < 1` has measure `0`.
   `rot_cone`: `μ` gives no mass to the complement of `ClosedForwardCone4D`.
   `rot_shell`: with `Δ > 0`, `μ` gives no mass to the complement of `PositiveMassShell4D Δ`.
  Two known answers, not rows of the stake: `rotProp_dirac_zero` (the unit mass at the origin has
  the property), `not_rotProp_dirac` (a unit mass of non-negative energy outside the cone has not).

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagRadialBump4D
import Aperanton.StripExpMoment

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
open Aperanton.StripMoment

noncomputable section

/-! ## The product with the three momenta -/

/-- The product of a vector of the space with the three momenta. -/
def spDot (y : Fin 3 → ℝ) (q : Spacetime4) : ℝ := ∑ k : Fin 3, y k * q k.succ

lemma spDot_zero (q : Spacetime4) : spDot 0 q = 0 := by
  unfold spDot
  simp

lemma spDot_right_zero (y : Fin 3 → ℝ) : spDot y 0 = 0 := by
  unfold spDot
  simp

lemma spDot_smul (s : ℝ) (y : Fin 3 → ℝ) (q : Spacetime4) : spDot (s • y) q = s * spDot y q := by
  unfold spDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma spNormSq_smul (s : ℝ) (y : Fin 3 → ℝ) : spNormSq (s • y) = s ^ 2 * spNormSq y := by
  unfold spNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]

lemma continuous_spDot (y : Fin 3 → ℝ) : Continuous (spDot y) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k.succ)

lemma continuous_spDot_left (q : Spacetime4) : Continuous fun y : Fin 3 → ℝ ↦ spDot y q :=
  continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul continuous_const

lemma continuous_spNormSq : Continuous spNormSq :=
  continuous_finsetSum _ fun k _ ↦ (continuous_apply k).pow 2

lemma spDot_spacePart (q : Spacetime4) : spDot (spacePart q) q = spNormSq (spacePart q) := by
  unfold spDot spNormSq
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  show q k.succ * q k.succ = (q k.succ) ^ 2
  rw [pow_two]

lemma minkowskiSq4_eq_sub (q : Spacetime4) :
    minkowskiSq4 q = q 0 ^ 2 - spNormSq (spacePart q) := by
  unfold minkowskiSq4 spNormSq
  rw [Fin.sum_univ_three]
  show q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2 = q 0 ^ 2 - (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)
  ring

/-- **THE ROTATION PROPERTY** of a measure on the momenta at the time `t₁`: its Laplace transform
in the energy and Fourier transform in the three momenta is a function of
`√((τ + 2t₁)² + ‖y‖²)`. -/
def RotProp (μ : Measure Spacetime4) (t₁ : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ y : Fin 3 → ℝ,
    ∫ q : Spacetime4, ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((spDot y q : ℝ) : ℂ))) ∂μ =
      ∫ q : Spacetime4,
        ((Real.exp (-((Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) * q 0)) : ℝ) : ℂ) ∂μ

/-! ## The Laplace transform in the energy -/

section Laplace

variable (μ : Measure Spacetime4) [IsFiniteMeasure μ]

/-- The Laplace transform in the energy, `w ↦ ∫ e^{w q₀} dμ`. -/
def lapE (w : ℂ) : ℂ := ProbabilityTheory.complexMGF (fun q : Spacetime4 ↦ q 0) μ w

lemma lapE_apply (w : ℂ) :
    lapE μ w = ∫ q : Spacetime4, Complex.exp (w * ((q 0 : ℝ) : ℂ)) ∂μ := rfl

omit [IsFiniteMeasure μ] in
lemma ae_le_time {Δ : ℝ} (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) : ∀ᵐ q ∂μ, Δ ≤ q 0 := by
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) hsupp
  exact not_le.mp hq

lemma lapE_differentiableAt (h0 : μ {q : Spacetime4 | q 0 < 0} = 0) {w : ℂ} (hw : w.re < 0) :
    DifferentiableAt ℂ (lapE μ) w := by
  have hsub : Set.Iic (0 : ℝ) ⊆
      ProbabilityTheory.integrableExpSet (fun q : Spacetime4 ↦ q 0) μ := by
    intro t ht
    show Integrable (fun q : Spacetime4 ↦ Real.exp (t * q 0)) μ
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable
      1 ?_
    filter_upwards [ae_le_time μ h0] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have ht' : t ≤ 0 := ht
    nlinarith [mul_nonneg (neg_nonneg.mpr ht') hq]
  have hint : Set.Iio (0 : ℝ) ⊆
      interior (ProbabilityTheory.integrableExpSet (fun q : Spacetime4 ↦ q 0) μ) := by
    rw [← interior_Iic]
    exact interior_mono hsub
  have hopen : IsOpen {z : ℂ | z.re ∈
      interior (ProbabilityTheory.integrableExpSet (fun q : Spacetime4 ↦ q 0) μ)} :=
    isOpen_interior.preimage Complex.continuous_re
  exact ProbabilityTheory.differentiableOn_complexMGF.differentiableAt
    (hopen.mem_nhds (hint hw))

lemma norm_lapE_le {Δ : ℝ} (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) {w : ℂ} (hw : w.re ≤ 0) :
    ‖lapE μ w‖ ≤ Real.exp (w.re * Δ) * μ.real Set.univ := by
  rw [lapE_apply]
  calc ‖∫ q : Spacetime4, Complex.exp (w * ((q 0 : ℝ) : ℂ)) ∂μ‖
      ≤ ∫ q : Spacetime4, ‖Complex.exp (w * ((q 0 : ℝ) : ℂ))‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Spacetime4, Real.exp (w.re * Δ) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun q ↦ norm_nonneg _)
          (integrable_const _) ?_
        filter_upwards [ae_le_time μ hsupp] with q hq
        rw [Complex.norm_exp, Complex.re_mul_ofReal]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_nonneg (neg_nonneg.mpr hw) (sub_nonneg.mpr hq)]
    _ = Real.exp (w.re * Δ) * μ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

/-! ## The function of the strip -/

/-- The function of the strip: the Laplace transform at `-(√(A² + B z²) - 2t₁)`. -/
def stripFn (A B t₁ : ℝ) (z : ℂ) : ℂ :=
  lapE μ (-(Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2) - ((2 * t₁ : ℝ) : ℂ)))

omit [IsFiniteMeasure μ] in
lemma zeta_re (A B : ℝ) (z : ℂ) :
    (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2).re = A ^ 2 + B * (z.re ^ 2 - z.im ^ 2) := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, sq_re]

omit [IsFiniteMeasure μ] in
lemma zeta_re_ge {A B lam : ℝ} (hB0 : 0 ≤ B) {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ lam) :
    A ^ 2 - B * lam ^ 2 ≤ (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2).re := by
  rw [zeta_re]
  have h2 : z.im ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [mul_nonneg hB0 (sq_nonneg z.re), mul_nonneg hB0 (sub_nonneg.mpr h2)]

omit [IsFiniteMeasure μ] in
lemma sqrt_re_ge (ζ : ℂ) : Real.sqrt ζ.re ≤ (Complex.sqrt ζ).re := by
  unfold Complex.sqrt
  rw [Complex.cpow_inv_two_re]
  refine Real.sqrt_le_sqrt ?_
  have h := Complex.re_le_norm ζ
  linarith

omit [IsFiniteMeasure μ] in
lemma sqrt_base_le {A B lam : ℝ} (hB0 : 0 ≤ B) {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ lam) :
    Real.sqrt (A ^ 2 - B * lam ^ 2) ≤
      (Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2)).re :=
  (Real.sqrt_le_sqrt (zeta_re_ge hB0 h0 h1)).trans (sqrt_re_ge _)

omit [IsFiniteMeasure μ] in
lemma two_t_lt_sqrt {A B lam t₁ : ℝ} (ht₁ : 0 < t₁)
    (hbase : 4 * t₁ ^ 2 < A ^ 2 - B * lam ^ 2) : 2 * t₁ < Real.sqrt (A ^ 2 - B * lam ^ 2) := by
  rw [Real.lt_sqrt (by positivity)]
  nlinarith

lemma stripFn_differentiableAt (h0μ : μ {q : Spacetime4 | q 0 < 0} = 0) {A B lam t₁ : ℝ}
    (ht₁ : 0 < t₁) (hB0 : 0 ≤ B) (hbase : 4 * t₁ ^ 2 < A ^ 2 - B * lam ^ 2) {z : ℂ}
    (h0 : 0 ≤ z.im) (h1 : z.im ≤ lam) : DifferentiableAt ℂ (stripFn μ A B t₁) z := by
  have hge := zeta_re_ge (A := A) hB0 h0 h1
  have hre : 0 < (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2).re := by
    nlinarith [sq_nonneg t₁]
  have hslit : ((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ ((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2) z :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
  have hd2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2)) z :=
    DifferentiableAt.comp z (g := Complex.sqrt) (Complex.differentiableAt_sqrt hslit) hd1
  have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦
      -(Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2) - ((2 * t₁ : ℝ) : ℂ))) z :=
    (hd2.sub (differentiableAt_const _)).neg
  have hwre : (-(Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2)
      - ((2 * t₁ : ℝ) : ℂ))).re < 0 := by
    rw [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
    have hs := sqrt_base_le (A := A) hB0 h0 h1
    have h2 := two_t_lt_sqrt ht₁ hbase
    linarith
  show DifferentiableAt ℂ (fun z : ℂ ↦ lapE μ
    (-(Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2) - ((2 * t₁ : ℝ) : ℂ)))) z
  exact DifferentiableAt.comp z (g := lapE μ) (lapE_differentiableAt μ h0μ hwre) hd3

lemma norm_stripFn_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0)
    {A B lam t₁ : ℝ} (ht₁ : 0 < t₁) (hB0 : 0 ≤ B) (hbase : 4 * t₁ ^ 2 < A ^ 2 - B * lam ^ 2)
    {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ lam) :
    ‖stripFn μ A B t₁ z‖ ≤
      Real.exp (-((Real.sqrt (A ^ 2 - B * lam ^ 2) - 2 * t₁) * Δ)) * μ.real Set.univ := by
  have hs := sqrt_base_le (A := A) hB0 h0 h1
  have h2 := two_t_lt_sqrt ht₁ hbase
  have hwre : (-(Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2)
      - ((2 * t₁ : ℝ) : ℂ))).re =
      -((Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2)).re - 2 * t₁) := by
    rw [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
  have hwle : (-(Complex.sqrt (((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * z ^ 2)
      - ((2 * t₁ : ℝ) : ℂ))).re ≤ 0 := by
    rw [hwre]
    linarith
  unfold stripFn
  refine (norm_lapE_le μ hsupp hwle).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg
  rw [hwre]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hΔ]

lemma stripFn_ofReal {A B t₁ : ℝ} (hB0 : 0 ≤ B) (s : ℝ) :
    stripFn μ A B t₁ (s : ℂ) = ∫ q : Spacetime4,
      ((Real.exp (-((Real.sqrt (A ^ 2 + B * s ^ 2) - 2 * t₁) * q 0)) : ℝ) : ℂ) ∂μ := by
  have hnn : 0 ≤ A ^ 2 + B * s ^ 2 := by positivity
  have hz : ((A ^ 2 : ℝ) : ℂ) + (B : ℂ) * (s : ℂ) ^ 2 = ((A ^ 2 + B * s ^ 2 : ℝ) : ℂ) := by
    norm_cast
  have hsq : Complex.sqrt ((A ^ 2 + B * s ^ 2 : ℝ) : ℂ) =
      ((Real.sqrt (A ^ 2 + B * s ^ 2) : ℝ) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hnn), Complex.ofReal_re]
  unfold stripFn
  rw [hz, hsq, lapE_apply]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  show Complex.exp (-(((Real.sqrt (A ^ 2 + B * s ^ 2) : ℝ) : ℂ) - ((2 * t₁ : ℝ) : ℂ)) *
      ((q 0 : ℝ) : ℂ)) =
    ((Real.exp (-((Real.sqrt (A ^ 2 + B * s ^ 2) - 2 * t₁) * q 0)) : ℝ) : ℂ)
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-! ## The exponential bound -/

/-- The strip lemma on the damped measure: the raw bound. -/
theorem rot_exp_bound_raw {t₁ Δ : ℝ} (ht₁ : 0 < t₁) (hΔ : 0 ≤ Δ)
    (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) (hrot : RotProp μ t₁) {β : Fin 3 → ℝ}
    (hβ : spNormSq β < 1) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun q : Spacetime4 ↦ Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q)) μ ∧
      ∫ q : Spacetime4, Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q) ∂μ ≤
        Real.exp (-((Real.sqrt ((lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2) - 2 * t₁) * Δ)) *
          μ.real Set.univ := by
  have hB0 := spNormSq_nonneg β
  have hbase : 4 * t₁ ^ 2 < (lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2 := by
    nlinarith [mul_pos hlam ht₁, mul_nonneg (sub_nonneg.mpr hβ.le) (sq_nonneg lam)]
  have h0 : μ {q : Spacetime4 | q 0 < 0} = 0 :=
    measure_mono_null (fun q hq ↦ lt_of_lt_of_le hq hΔ) hsupp
  have hae0 : ∀ᵐ q ∂μ, 0 ≤ q 0 := ae_le_time μ h0
  have hdc : Continuous fun q : Spacetime4 ↦ Real.exp (-(lam * q 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)).neg
  have hdi : Integrable (fun q : Spacetime4 ↦ Real.exp (-(lam * q 0))) μ := by
    refine Integrable.of_bound hdc.aestronglyMeasurable 1 ?_
    filter_upwards [hae0] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg hlam.le hq]
  have hdm : Measurable fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(lam * q 0))) :=
    hdc.measurable.ennreal_ofReal
  have hfin : IsFiniteMeasure
      (μ.withDensity fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(lam * q 0)))) :=
    isFiniteMeasure_withDensity_ofReal hdi.2
  have hlt : ∀ᵐ q ∂μ, ENNReal.ofReal (Real.exp (-(lam * q 0))) < ⊤ :=
    Eventually.of_forall fun q ↦ ENNReal.ofReal_lt_top
  have htr : ∀ q : Spacetime4,
      (ENNReal.ofReal (Real.exp (-(lam * q 0)))).toReal = Real.exp (-(lam * q 0)) := fun q ↦
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hreal : ∀ s : ℝ, stripFn μ (lam + 2 * t₁) (spNormSq β) t₁ (s : ℂ) =
      ∫ q : Spacetime4, Complex.exp (-(Complex.I * ((spDot β q : ℝ) : ℂ) * (s : ℂ)))
        ∂(μ.withDensity fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(lam * q 0)))) := by
    intro s
    rw [integral_withDensity_eq_integral_toReal_smul hdm hlt, stripFn_ofReal μ hB0 s]
    have hr := hrot lam hlam (s • β)
    rw [spNormSq_smul] at hr
    have e1 : (lam + 2 * t₁) ^ 2 + spNormSq β * s ^ 2 =
        (lam + 2 * t₁) ^ 2 + s ^ 2 * spNormSq β := by ring
    rw [e1, ← hr]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show ((Real.exp (-(lam * q 0)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((spDot (s • β) q : ℝ) : ℂ))) =
      (ENNReal.ofReal (Real.exp (-(lam * q 0)))).toReal •
        Complex.exp (-(Complex.I * ((spDot β q : ℝ) : ℂ) * (s : ℂ)))
    rw [htr, Complex.real_smul, spDot_smul]
    congr 2
    push_cast
    ring
  have hg : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ lam →
      DifferentiableAt ℂ (stripFn μ (lam + 2 * t₁) (spNormSq β) t₁) z := fun z h0' h1' ↦
    stripFn_differentiableAt μ h0 ht₁ hB0 hbase h0' h1'
  have hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ lam →
      ‖stripFn μ (lam + 2 * t₁) (spNormSq β) t₁ z‖ ≤
        Real.exp (-((Real.sqrt ((lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2) - 2 * t₁) * Δ)) *
          μ.real Set.univ := fun z h0' h1' ↦
    norm_stripFn_le μ hΔ hsupp ht₁ hB0 hbase h0' h1'
  obtain ⟨hi, hle⟩ := strip_exp_moment_map
    (μ.withDensity fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(lam * q 0))))
    (continuous_spDot β).measurable hlam _ hg hC hreal
  have hi' := (integrable_withDensity_iff_integrable_smul' hdm hlt).mp hi
  have hconv : ∫ q : Spacetime4, Real.exp (lam * spDot β q)
        ∂(μ.withDensity fun q : Spacetime4 ↦ ENNReal.ofReal (Real.exp (-(lam * q 0)))) =
      ∫ q : Spacetime4, Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hdm hlt]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show (ENNReal.ofReal (Real.exp (-(lam * q 0)))).toReal • Real.exp (lam * spDot β q) =
      Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q)
    rw [htr, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine hi'.congr (Eventually.of_forall fun q ↦ ?_)
    show (ENNReal.ofReal (Real.exp (-(lam * q 0)))).toReal • Real.exp (lam * spDot β q) =
      Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q)
    rw [htr, smul_eq_mul]
  · rw [← hconv]
    exact hle

/-- **THE EXPONENTIAL BOUND**: for `‖β‖ < 1` and `λ > 0`,
`∫ e^{-λ(q₀ - β·q⃗ - √(1 - ‖β‖²)Δ)} dμ ≤ e^{2t₁Δ} μ(univ)`. -/
theorem rot_exp_bound {t₁ Δ : ℝ} (ht₁ : 0 < t₁) (hΔ : 0 ≤ Δ)
    (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) (hrot : RotProp μ t₁) {β : Fin 3 → ℝ}
    (hβ : spNormSq β < 1) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun q : Spacetime4 ↦
        Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ)))) μ ∧
      ∫ q : Spacetime4,
          Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ))) ∂μ ≤
        Real.exp (2 * t₁ * Δ) * μ.real Set.univ := by
  obtain ⟨hi, hle⟩ := rot_exp_bound_raw μ ht₁ hΔ hsupp hrot hβ hlam
  have hB0 := spNormSq_nonneg β
  have hfact : ∀ q : Spacetime4,
      Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ))) =
        Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q) *
          Real.exp (lam * (Real.sqrt (1 - spNormSq β) * Δ)) := by
    intro q
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hy : 0 ≤ (lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2 := by
    nlinarith [mul_pos hlam ht₁, mul_nonneg (sub_nonneg.mpr hβ.le) (sq_nonneg lam), sq_nonneg t₁]
  have hs : lam * Real.sqrt (1 - spNormSq β) ≤
      Real.sqrt ((lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2) := by
    rw [Real.le_sqrt (mul_nonneg hlam.le (Real.sqrt_nonneg _)) hy, mul_pow,
      Real.sq_sqrt (by linarith)]
    nlinarith [mul_pos hlam ht₁, sq_nonneg t₁]
  refine ⟨(hi.mul_const _).congr (Eventually.of_forall fun q ↦ (hfact q).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hfact), integral_mul_const]
  calc (∫ q : Spacetime4, Real.exp (-(lam * q 0)) * Real.exp (lam * spDot β q) ∂μ) *
        Real.exp (lam * (Real.sqrt (1 - spNormSq β) * Δ))
      ≤ (Real.exp (-((Real.sqrt ((lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2) - 2 * t₁) * Δ)) *
          μ.real Set.univ) * Real.exp (lam * (Real.sqrt (1 - spNormSq β) * Δ)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-((Real.sqrt ((lam + 2 * t₁) ^ 2 - spNormSq β * lam ^ 2) - 2 * t₁) * Δ)
          + lam * (Real.sqrt (1 - spNormSq β) * Δ)) * μ.real Set.univ := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (2 * t₁ * Δ) * μ.real Set.univ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) hΔ]

/-! ## The half-spaces -/

omit [IsFiniteMeasure μ] in
lemma eq_zero_of_forall_mul_le {m K : ℝ} (hm : 0 ≤ m) (h : ∀ lam : ℝ, 0 < lam → lam * m ≤ K) :
    m = 0 := by
  by_contra hne
  have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
  have h1 := h 1 one_pos
  rw [one_mul] at h1
  have hK : 0 < K := lt_of_lt_of_le hpos h1
  have h2 := h ((K + 1) / m) (div_pos (by linarith) hpos)
  rw [div_mul_cancel₀ _ hpos.ne'] at h2
  linarith

theorem rot_null_le {t₁ Δ : ℝ} (ht₁ : 0 < t₁) (hΔ : 0 ≤ Δ)
    (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) (hrot : RotProp μ t₁) {β : Fin 3 → ℝ}
    (hβ : spNormSq β < 1) {δ : ℝ} (hδ : 0 < δ) :
    μ {q : Spacetime4 | q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ} = 0 := by
  have hm : μ.real {q : Spacetime4 |
      q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ} = 0 := by
    refine eq_zero_of_forall_mul_le (K := Real.exp (2 * t₁ * Δ) * μ.real Set.univ / δ)
      measureReal_nonneg fun lam hlam ↦ ?_
    obtain ⟨hi, hle⟩ := rot_exp_bound μ ht₁ hΔ hsupp hrot hβ hlam
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall fun q : Spacetime4 ↦ (Real.exp_pos
        (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ)))).le) hi
      (Real.exp (lam * δ))
    have hsub : {q : Spacetime4 | q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ} ⊆
        {q : Spacetime4 | Real.exp (lam * δ) ≤
          Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ)))} := by
      intro q hq
      have hq' : q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ := hq
      show Real.exp (lam * δ) ≤
        Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ)))
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg hlam.le (sub_nonneg.mpr hq')]
    have hmono := measureReal_mono (μ := μ) hsub
    have h1 : lam * δ ≤ Real.exp (lam * δ) := by
      have := Real.add_one_le_exp (lam * δ)
      linarith
    rw [le_div_iff₀ hδ]
    calc lam * μ.real {q : Spacetime4 |
          q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ} * δ
        = (lam * δ) * μ.real {q : Spacetime4 |
          q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ} := by ring
      _ ≤ Real.exp (lam * δ) * μ.real {q : Spacetime4 |
          q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -δ} :=
          mul_le_mul_of_nonneg_right h1 measureReal_nonneg
      _ ≤ Real.exp (lam * δ) * μ.real {q : Spacetime4 | Real.exp (lam * δ) ≤
          Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ)))} :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ ≤ ∫ q : Spacetime4,
          Real.exp (-(lam * (q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ))) ∂μ := hmk
      _ ≤ Real.exp (2 * t₁ * Δ) * μ.real Set.univ := hle
  rw [measureReal_def] at hm
  exact ((ENNReal.toReal_eq_zero_iff _).mp hm).resolve_right (measure_ne_top μ _)

/-- **A HALF-SPACE HAS NO MASS**: for `‖β‖ < 1`, `μ{q₀ - β·q⃗ < √(1 - ‖β‖²)·Δ} = 0`. -/
theorem rot_null_halfspace {t₁ Δ : ℝ} (ht₁ : 0 < t₁) (hΔ : 0 ≤ Δ)
    (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) (hrot : RotProp μ t₁) {β : Fin 3 → ℝ}
    (hβ : spNormSq β < 1) :
    μ {q : Spacetime4 | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} = 0 := by
  have hsub : {q : Spacetime4 | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} ⊆
      ⋃ n : ℕ, {q : Spacetime4 |
        q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -(1 / ((n : ℝ) + 1))} := by
    intro q hq
    have hq' : q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ := hq
    have hpos : 0 < Real.sqrt (1 - spNormSq β) * Δ - (q 0 - spDot β q) := sub_pos.mpr hq'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    show q 0 - spDot β q - Real.sqrt (1 - spNormSq β) * Δ ≤ -(1 / ((n : ℝ) + 1))
    linarith
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦
    rot_null_le μ ht₁ hΔ hsupp hrot hβ (by positivity))

/-- The union of the half-spaces over all `‖β‖ < 1` has no mass. -/
theorem rot_null_exists {t₁ Δ : ℝ} (ht₁ : 0 < t₁) (hΔ : 0 ≤ Δ)
    (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) (hrot : RotProp μ t₁) :
    μ {q : Spacetime4 | ∃ β : Fin 3 → ℝ, spNormSq β < 1 ∧
      q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} = 0 := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Fin 3 → ℝ)
  have hcount : (s ∩ {β : Fin 3 → ℝ | spNormSq β < 1}).Countable :=
    hsc.mono Set.inter_subset_left
  have hsub : {q : Spacetime4 | ∃ β : Fin 3 → ℝ, spNormSq β < 1 ∧
      q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} ⊆
      ⋃ β ∈ s ∩ {β : Fin 3 → ℝ | spNormSq β < 1},
        {q : Spacetime4 | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} := by
    intro q hq
    obtain ⟨β₀, hβ₀, hq₀⟩ := hq
    have hopen : IsOpen ({β : Fin 3 → ℝ | spNormSq β < 1} ∩
        {β : Fin 3 → ℝ | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ}) :=
      (isOpen_lt continuous_spNormSq continuous_const).inter
        (isOpen_lt (continuous_const.sub (continuous_spDot_left q))
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_spNormSq)).mul
            continuous_const))
    obtain ⟨β, hβV, hβs⟩ := hsd.inter_open_nonempty _ hopen ⟨β₀, hβ₀, hq₀⟩
    exact Set.mem_biUnion (⟨hβs, hβV.1⟩ : β ∈ s ∩ {β : Fin 3 → ℝ | spNormSq β < 1}) hβV.2
  refine measure_mono_null hsub ((measure_biUnion_null_iff hcount).mpr fun β hβ ↦ ?_)
  exact rot_null_halfspace μ ht₁ hΔ hsupp hrot hβ.2

end Laplace

/-! ## The geometry: the half-spaces cut out the cone and the shell -/

lemma mem_closedCone_of_forall {q : Spacetime4}
    (h : ∀ β : Fin 3 → ℝ, spNormSq β < 1 → spDot β q ≤ q 0) : q ∈ ClosedForwardCone4D := by
  have hq0 : 0 ≤ q 0 := by
    have h1 := h 0 (by rw [spNormSq_zero]; exact one_pos)
    rwa [spDot_zero] at h1
  refine ⟨hq0, ?_⟩
  rw [minkowskiSq4_eq_sub]
  by_contra hneg
  rw [not_le, sub_neg] at hneg
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = spNormSq (spacePart q) := ⟨_, rfl⟩
  rw [← hs] at hneg
  have hspos : 0 < s := lt_of_le_of_lt (sq_nonneg _) hneg
  have hs0 : s ≠ 0 := hspos.ne'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt s := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρ]
    exact Real.sqrt_pos.mpr hspos
  have hρ2 : ρ ^ 2 = s := by
    rw [hρ]
    exact Real.sq_sqrt hspos.le
  have hqρ : q 0 < ρ := by
    rw [hρ]
    exact (Real.lt_sqrt hq0).mpr hneg
  have hlt : spNormSq (((q 0 + ρ) / (2 * s)) • spacePart q) < 1 := by
    rw [spNormSq_smul, ← hs]
    have e : ((q 0 + ρ) / (2 * s)) ^ 2 * s = (q 0 + ρ) ^ 2 / (4 * s) := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [e, div_lt_one (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hqρ) (by linarith : (0 : ℝ) < 3 * ρ + q 0)]
  have ht := h (((q 0 + ρ) / (2 * s)) • spacePart q) hlt
  rw [spDot_smul, spDot_spacePart, ← hs, div_mul_eq_mul_div, mul_div_mul_right _ _ hs0] at ht
  linarith

lemma mem_shell_of_forall {Δ : ℝ} (hΔ : 0 < Δ) {q : Spacetime4}
    (h : ∀ β : Fin 3 → ℝ, spNormSq β < 1 →
      Real.sqrt (1 - spNormSq β) * Δ ≤ q 0 - spDot β q) : q ∈ PositiveMassShell4D Δ := by
  have hq0 : Δ ≤ q 0 := by
    have h1 := h 0 (by rw [spNormSq_zero]; exact one_pos)
    rw [spNormSq_zero, sub_zero, Real.sqrt_one, one_mul, spDot_zero, sub_zero] at h1
    exact h1
  refine ⟨lt_of_lt_of_le hΔ hq0, ?_⟩
  rw [minkowskiSq4_eq_sub]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = spNormSq (spacePart q) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact spNormSq_nonneg _
  rw [← hs]
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = Real.sqrt (s + Δ ^ 2) := ⟨_, rfl⟩
  have hsum : 0 < s + Δ ^ 2 := by positivity
  have hωpos : 0 < ω := by
    rw [hω]
    exact Real.sqrt_pos.mpr hsum
  have hω2 : ω ^ 2 = s + Δ ^ 2 := by
    rw [hω]
    exact Real.sq_sqrt hsum.le
  have hnorm : spNormSq ((1 / ω) • spacePart q) = s / ω ^ 2 := by
    rw [spNormSq_smul, ← hs, div_pow, one_pow, one_div_mul_eq_div]
  have hlt : spNormSq ((1 / ω) • spacePart q) < 1 := by
    rw [hnorm, div_lt_one (by positivity), hω2]
    linarith [pow_pos hΔ 2]
  have h1 := h ((1 / ω) • spacePart q) hlt
  have hroot : Real.sqrt (1 - spNormSq ((1 / ω) • spacePart q)) = Δ / ω := by
    have e : 1 - spNormSq ((1 / ω) • spacePart q) = (Δ / ω) ^ 2 := by
      rw [hnorm, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
        div_mul_cancel₀ _ (by positivity), hω2]
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  rw [hroot, spDot_smul, spDot_spacePart, ← hs] at h1
  have e2 : Δ / ω * Δ + 1 / ω * s = ω := by
    rw [div_mul_eq_mul_div, one_div_mul_eq_div, ← add_div, div_eq_iff hωpos.ne']
    linear_combination (-1 : ℝ) * hω2
  have hge : ω ≤ q 0 := by linarith
  have h2 := pow_le_pow_left₀ hωpos.le hge 2
  linarith

/-! ## The cone and the shell -/

section Support

variable (μ : Measure Spacetime4) [IsFiniteMeasure μ]

/-- **THE CONE.**  A finite measure with the rotation property and no mass at a negative energy
gives no mass to the complement of the closed forward cone. -/
theorem rot_cone {t₁ : ℝ} (ht₁ : 0 < t₁) (hsupp : μ {q : Spacetime4 | q 0 < 0} = 0)
    (hrot : RotProp μ t₁) : μ (ClosedForwardCone4D)ᶜ = 0 := by
  refine measure_mono_null (fun q hq ↦ ?_) (rot_null_exists μ ht₁ le_rfl hsupp hrot)
  by_contra hno
  refine hq (mem_closedCone_of_forall fun β hβ ↦ ?_)
  by_contra hlt
  refine hno ⟨β, hβ, ?_⟩
  rw [mul_zero]
  linarith [not_le.mp hlt]

/-- **THE SHELL.**  A finite measure with the rotation property and no mass at an energy below
`Δ > 0` gives no mass to the complement of the positive mass shell at `Δ`. -/
theorem rot_shell {t₁ Δ : ℝ} (ht₁ : 0 < t₁) (hΔ : 0 < Δ)
    (hsupp : μ {q : Spacetime4 | q 0 < Δ} = 0) (hrot : RotProp μ t₁) :
    μ (PositiveMassShell4D Δ)ᶜ = 0 := by
  refine measure_mono_null (fun q hq ↦ ?_) (rot_null_exists μ ht₁ hΔ.le hsupp hrot)
  by_contra hno
  refine hq (mem_shell_of_forall hΔ fun β hβ ↦ ?_)
  by_contra hlt
  exact hno ⟨β, hβ, not_le.mp hlt⟩

end Support

/-! ## Two known answers (not rows of the stake) -/

/-- **A KNOWN ANSWER, THE DEAD SIDE**: the unit mass at the origin has the rotation property at
every `t₁`.  The hypothesis of `rot_cone` is not empty. -/
theorem rotProp_dirac_zero (t₁ : ℝ) : RotProp (Measure.dirac (0 : Spacetime4)) t₁ := by
  intro τ hτ y
  rw [integral_dirac, integral_dirac]
  have h0 : (0 : Spacetime4) 0 = 0 := rfl
  rw [h0, spDot_right_zero, mul_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_zero,
    mul_zero, neg_zero, Complex.exp_zero, mul_one]

/-- **A KNOWN ANSWER, THE LIVE SIDE**: a unit mass at a point of non-negative energy outside the
closed forward cone does not have the rotation property, at any `t₁ > 0`. -/
theorem not_rotProp_dirac {p : Spacetime4} (hp0 : 0 ≤ p 0) (hp : p ∉ ClosedForwardCone4D)
    {t₁ : ℝ} (ht₁ : 0 < t₁) : ¬ RotProp (Measure.dirac p) t₁ := by
  intro h
  have hsupp : (Measure.dirac p) {q : Spacetime4 | q 0 < 0} = 0 := by
    have hmem : p ∉ {q : Spacetime4 | q 0 < 0} := fun hlt ↦ not_le.mpr hlt hp0
    rw [Measure.dirac_apply, Set.indicator_of_notMem hmem]
  have hcone := rot_cone (Measure.dirac p) ht₁ hsupp h
  rw [Measure.dirac_apply_of_mem (show p ∈ (ClosedForwardCone4D)ᶜ from hp)] at hcone
  exact one_ne_zero hcone

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.rot_exp_bound
#print axioms Aperanton.OffDiagOSDatum.rot_null_halfspace
#print axioms Aperanton.OffDiagOSDatum.rot_null_exists
#print axioms Aperanton.OffDiagOSDatum.rot_cone
#print axioms Aperanton.OffDiagOSDatum.rot_shell
#print axioms Aperanton.OffDiagOSDatum.rotProp_dirac_zero
#print axioms Aperanton.OffDiagOSDatum.not_rotProp_dirac
