/-
  Aperanton/OSEnergyRealTime4D.lean -- THE ENERGY MEASURE OF A DATUM IN COMPLEX TIME AND IN REAL
  TIME: ITEM (a) OF THE PAGE'S 41.2.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 44
  (staked alone, `cdf149f3e3`, before any line of this file), row E1.

  Section 41 built the measure `energyMeasure D v` on `λ ∈ [0, 1]` from the functional calculus
  of `A = e^{-H}` at the REAL continuous functions.  Here the calculus is carried to the complex
  powers `λ^z`, `Re z > 0`, and then to the line `Re z = 0`, where lane A7's real time
  `osRealTime D t` is the strong limit of `A^{ε + it}` (`tendsto_bdryOp`).

  `D` is ANY datum; no hypothesis on it.

  What is proved.
   E1  `inner_hpow_eq_integral`: for `Re z > 0`, `⟪v, A^z v⟫ = ∫ λ^z dμ_v`.
       `inner_osRealTime_eq_integral`: `⟪v, osRealTime D t v⟫ = ∫ w_t dμ_v`, with `w_t 0 = 0` and
       `w_t λ = λ^{it}` for `λ > 0` (`bdryPow`).
       `inner_osRealTime_eq_charFun`: if `μ_v` has no mass at `λ = 0`, then
       `⟪v, osRealTime D t v⟫` is the characteristic function at `-t` of the image of `μ_v` under
       `E = -log λ` (`energyOf`): `∫ e^{-itE} dμ_v`.

  Credited: lane A7's `tendsto_bdryOp`, `continuous_powFn`, `hpow`; section 41's `energyCalc`,
  `energyMeasure`, `integral_energyMeasure`.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.BochnerUnitaryGroup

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
open scoped Classical CompactlySupported ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OSRealTime

noncomputable section

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ## The calculus at a real function is selfadjoint, and its expectation is real -/

/-- The expectation of a selfadjoint operator is real. -/
lemma inner_selfAdjoint_im {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : K →L[ℂ] K} (hT : IsSelfAdjoint T) (v : K) :
    (inner ℂ v (T v)).im = 0 := by
  have hadj : ContinuousLinearMap.adjoint T = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hT
  have h : conj (inner ℂ v (T v)) = inner ℂ v (T v) := by
    calc conj (inner ℂ v (T v)) = inner ℂ (T v) v := inner_conj_symm (T v) v
      _ = inner ℂ (ContinuousLinearMap.adjoint T v) v := by rw [hadj]
      _ = inner ℂ v (T v) := ContinuousLinearMap.adjoint_inner_left T v v
  exact Complex.conj_eq_iff_im.mp h

/-- The functional calculus of `e^{-H}` at a real function is selfadjoint. -/
lemma energyCalc_isSelfAdjoint (D : OSData E) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsSelfAdjoint (energyCalc D g) :=
  (IsSelfAdjoint.all g).map (energyCalc D)

/-- The expectation of the calculus at a real function, as a complex number, is the integral
against the energy measure. -/
lemma inner_energyCalc (D : OSData E) (v : OSHilbertC D) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    inner ℂ v (energyCalc D g v) = ((∫ x, g x ∂(energyMeasure D v) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, integral_energyMeasure]
  · rw [Complex.ofReal_im]
    exact inner_selfAdjoint_im (energyCalc_isSelfAdjoint D g) v

/-! ## E1. The complex powers -/

/-- The real part of `λ ↦ λ^z` on `[0, 1]`, for `Re z > 0`. -/
def cpowRe (z : ℂ) (hz : 0 < z.re) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (((x : ℝ) : ℂ) ^ z).re,
    Complex.continuous_re.comp
      ((Complex.continuous_ofReal_cpow_const hz).comp continuous_subtype_val)⟩

/-- The imaginary part of `λ ↦ λ^z` on `[0, 1]`, for `Re z > 0`. -/
def cpowIm (z : ℂ) (hz : 0 < z.re) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (((x : ℝ) : ℂ) ^ z).im,
    Complex.continuous_im.comp
      ((Complex.continuous_ofReal_cpow_const hz).comp continuous_subtype_val)⟩

lemma energyCalc_cpowRe (D : OSData E) {z : ℂ} (hz : 0 < z.re) :
    energyCalc D (cpowRe z hz) =
      cfc (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).re : ℝ) : ℂ)) (osGen D) := by
  have ha := osGen_isSelfAdjoint D
  have hf : ContinuousOn (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).re) (spectrum ℝ (osGen D)) :=
    (Complex.continuous_re.comp (Complex.continuous_ofReal_cpow_const hz)).continuousOn
  have h1 : energyCalc D (cpowRe z hz) =
      cfc (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).re) (osGen D) := by
    rw [cfc_apply (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).re) (osGen D) ha hf]
    exact congrArg (cfcHom ha) (ContinuousMap.ext fun x ↦ rfl)
  rw [h1, cfc_real_eq_complex (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).re) ha]

lemma energyCalc_cpowIm (D : OSData E) {z : ℂ} (hz : 0 < z.re) :
    energyCalc D (cpowIm z hz) =
      cfc (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) (osGen D) := by
  have ha := osGen_isSelfAdjoint D
  have hf : ContinuousOn (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).im) (spectrum ℝ (osGen D)) :=
    (Complex.continuous_im.comp (Complex.continuous_ofReal_cpow_const hz)).continuousOn
  have h1 : energyCalc D (cpowIm z hz) =
      cfc (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).im) (osGen D) := by
    rw [cfc_apply (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).im) (osGen D) ha hf]
    exact congrArg (cfcHom ha) (ContinuousMap.ext fun x ↦ rfl)
  rw [h1, cfc_real_eq_complex (fun x : ℝ ↦ (((x : ℝ) : ℂ) ^ z).im) ha]

/-- **`A^z` IS THE CALCULUS AT THE REAL PART PLUS `i` TIMES THE CALCULUS AT THE IMAGINARY PART.** -/
theorem hpow_eq_energyCalc (D : OSData E) {z : ℂ} (hz : 0 < z.re) :
    hpow (osGen D) z =
      energyCalc D (cpowRe z hz) + Complex.I • energyCalc D (cpowIm z hz) := by
  have hcR : ContinuousOn (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).re : ℝ) : ℂ))
      (spectrum ℂ (osGen D)) :=
    (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (continuous_powFn hz))).continuousOn
  have hcI : ContinuousOn (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ))
      (spectrum ℂ (osGen D)) :=
    (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp (continuous_powFn hz))).continuousOn
  have h1 : cfc (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).re : ℝ) : ℂ) +
        Complex.I * (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) (osGen D) =
      cfc (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).re : ℝ) : ℂ)) (osGen D) +
        cfc (fun w : ℂ ↦ Complex.I * (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) (osGen D) :=
    cfc_add (osGen D) (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).re : ℝ) : ℂ))
      (fun w : ℂ ↦ Complex.I * (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) hcR
      (continuousOn_const.mul hcI)
  have h2 : cfc (fun w : ℂ ↦ Complex.I * (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) (osGen D) =
      Complex.I • cfc (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) (osGen D) :=
    cfc_const_mul Complex.I (fun w : ℂ ↦ (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)) (osGen D) hcI
  rw [energyCalc_cpowRe D hz, energyCalc_cpowIm D hz, ← h2, ← h1]
  unfold hpow
  refine cfc_congr fun w _ ↦ ?_
  show powFn z w = (((((w.re : ℝ) : ℂ) ^ z).re : ℝ) : ℂ) +
    Complex.I * (((((w.re : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)
  unfold powFn
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

/-- **E1, IN COMPLEX TIME**: for `Re z > 0`, the expectation of `A^z` in `v` is the integral of
`λ^z` against the energy measure of `v`. -/
theorem inner_hpow_eq_integral (D : OSData E) (v : OSHilbertC D) {z : ℂ} (hz : 0 < z.re) :
    inner ℂ v (hpow (osGen D) z v) =
      ∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) : ℂ) ^ z ∂(energyMeasure D v) := by
  have hR := inner_energyCalc D v (cpowRe z hz)
  have hI := inner_energyCalc D v (cpowIm z hz)
  have hsplit : inner ℂ v (hpow (osGen D) z v) =
      inner ℂ v (energyCalc D (cpowRe z hz) v) +
        Complex.I * inner ℂ v (energyCalc D (cpowIm z hz) v) := by
    rw [hpow_eq_energyCalc D hz]
    show inner ℂ v (energyCalc D (cpowRe z hz) v + Complex.I • energyCalc D (cpowIm z hz) v) = _
    rw [inner_add_right, inner_smul_right]
  have hcR : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ (((cpowRe z hz) x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cpowRe z hz).continuous
  have hcI : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦
      Complex.I * (((cpowIm z hz) x : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (cpowIm z hz).continuous)
  have hiR := hcR.integrable_of_hasCompactSupport (μ := energyMeasure D v)
    (HasCompactSupport.of_compactSpace _)
  have hiI := hcI.integrable_of_hasCompactSupport (μ := energyMeasure D v)
    (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) : ℂ) ^ z ∂(energyMeasure D v) =
      (∫ x : Set.Icc (0 : ℝ) 1, (((cpowRe z hz) x : ℝ) : ℂ) ∂(energyMeasure D v)) +
        ∫ x : Set.Icc (0 : ℝ) 1, Complex.I * (((cpowIm z hz) x : ℝ) : ℂ)
          ∂(energyMeasure D v) := by
    rw [← integral_add hiR hiI]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    show ((x : ℝ) : ℂ) ^ z = (((((x : ℝ) : ℂ) ^ z).re : ℝ) : ℂ) +
      Complex.I * (((((x : ℝ) : ℂ) ^ z).im : ℝ) : ℂ)
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  rw [hsplit, hR, hI, hsum, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]

/-! ## E1. The real time -/

/-- The boundary value of `λ ↦ λ^z` on the line `Re z = 0`: `0` at `λ = 0`, `λ^{it}` at
`λ > 0`. -/
def bdryPow (t : ℝ) (x : ℝ) : ℂ := if x = 0 then 0 else ((x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

lemma bdryPow_zero (t : ℝ) : bdryPow t 0 = 0 := by
  unfold bdryPow
  rw [ite_eq_left rfl]

lemma bdryPow_of_ne {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    bdryPow t x = ((x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  unfold bdryPow
  rw [ite_eq_right hx]

/-- **E1, IN REAL TIME: ITEM (a) OF 41.2.**  For every datum, every vector and every real `t`:
`⟪v, osRealTime D t v⟫ = ∫ w_t dμ_v`. -/
theorem inner_osRealTime_eq_integral (D : OSData E) (v : OSHilbertC D) (t : ℝ) :
    inner ℂ v (osRealTime D t v) =
      ∫ x : Set.Icc (0 : ℝ) 1, bdryPow t (x : ℝ) ∂(energyMeasure D v) := by
  have hA := osGen_nonneg D
  have hA1 := osGen_norm_le D
  have hne : ∀ ε : ℝ, 0 < ε → (⟨ε, t⟩ : ℂ) ≠ 0 := by
    intro ε hε h0
    have h1 : ε = 0 := congrArg Complex.re h0
    exact hε.ne' h1
  -- the left side as a limit
  have hci : Continuous fun y : OSHilbertC D ↦ inner ℂ v y := continuous_const.inner continuous_id
  have hL : Tendsto (fun ε : ℝ ↦ inner ℂ v (hpow (osGen D) ⟨ε, t⟩ v)) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℂ v (osRealTime D t v))) :=
    (hci.tendsto (bdryOp (osGen D) t v)).comp (tendsto_bdryOp hA hA1 t v)
  -- the right side as a limit: dominated convergence
  have hR : Tendsto (fun ε : ℝ ↦
      ∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) : ℂ) ^ (⟨ε, t⟩ : ℂ) ∂(energyMeasure D v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : Set.Icc (0 : ℝ) 1, bdryPow t (x : ℝ) ∂(energyMeasure D v))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((Complex.continuous_ofReal_cpow_const (y := (⟨ε, t⟩ : ℂ)) hε).comp
        continuous_subtype_val).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun x ↦ ?_
      have hre : (⟨ε, t⟩ : ℂ).re ≠ 0 := (show (0 : ℝ) < ε from hε).ne'
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg x.2.1 hre]
      exact Real.rpow_le_one x.2.1 x.2.2 (show (0 : ℝ) ≤ ε from (show (0 : ℝ) < ε from hε).le)
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : (x : ℝ) = 0
      · rw [hx, bdryPow_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [Complex.ofReal_zero, Complex.zero_cpow (hne ε hε)]
      · have hz : Tendsto (fun ε : ℝ ↦ (⟨ε, t⟩ : ℂ)) (𝓝[>] (0 : ℝ))
            (𝓝 ((t : ℂ) * Complex.I)) := by
          have hc : Continuous fun ε : ℝ ↦ ((ε : ℂ) + (t : ℂ) * Complex.I) :=
            Complex.continuous_ofReal.add continuous_const
          have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rw [Complex.ofReal_zero, zero_add] at h0
          refine h0.congr fun ε ↦ ?_
          exact (Complex.mk_eq_add_mul_I ε t).symm
        have hnz : NeZero (((x : ℝ) : ℂ)) := ⟨Complex.ofReal_ne_zero.mpr hx⟩
        have hp := ((continuous_const_cpow ((x : ℝ) : ℂ)).tendsto ((t : ℂ) * Complex.I)).comp hz
        rw [bdryPow_of_ne hx]
        exact hp
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (inner_hpow_eq_integral D v (z := (⟨ε, t⟩ : ℂ)) hε).symm

/-! ## E1. In the energy `E = -log λ` -/

/-- The energy of a point of `[0, 1]`: `E = -log λ` (Lean's `Real.log 0` is `0`, so the point
`λ = 0` is sent to `E = 0`; the statements below ask for no mass there). -/
def energyOf (x : Set.Icc (0 : ℝ) 1) : ℝ := -Real.log (x : ℝ)

lemma measurable_energyOf : Measurable energyOf :=
  (Real.measurable_log.comp measurable_subtype_coe).neg

/-- At `λ > 0`: `λ^{it} = e^{-itE}`, `E = -log λ`. -/
lemma bdryPow_eq_exp {x : ℝ} (hx : 0 < x) (t : ℝ) :
    bdryPow t x = Complex.exp (((-t : ℝ) : ℂ) * ((-Real.log x : ℝ) : ℂ) * Complex.I) := by
  rw [bdryPow_of_ne hx.ne', Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  ring

/-- **E1, IN THE ENERGY.**  If the energy measure of `v` has no mass at `λ = 0`, the real-time
two-point function of `v` is the characteristic function, at `-t`, of the image of the energy
measure under `E = -log λ`: `⟪v, osRealTime D t v⟫ = ∫ e^{-itE} dμ_v`. -/
theorem inner_osRealTime_eq_charFun (D : OSData E) (v : OSHilbertC D)
    (h0 : energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) (t : ℝ) :
    inner ℂ v (osRealTime D t v) = charFun ((energyMeasure D v).map energyOf) (-t) := by
  have hcont : Continuous fun y : ℝ ↦
      Complex.exp (((-t : ℝ) : ℂ) * (y : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)
  have hmap : ∫ y : ℝ, Complex.exp (((-t : ℝ) : ℂ) * (y : ℂ) * Complex.I)
        ∂((energyMeasure D v).map energyOf) =
      ∫ x : Set.Icc (0 : ℝ) 1,
        Complex.exp (((-t : ℝ) : ℂ) * ((energyOf x : ℝ) : ℂ) * Complex.I)
          ∂(energyMeasure D v) :=
    integral_map measurable_energyOf.aemeasurable hcont.aestronglyMeasurable
  rw [inner_osRealTime_eq_integral, charFun_apply_real, hmap]
  refine integral_congr_ae ?_
  have hsub : {x : Set.Icc (0 : ℝ) 1 | ¬ bdryPow t (x : ℝ) =
      Complex.exp (((-t : ℝ) : ℂ) * ((energyOf x : ℝ) : ℂ) * Complex.I)} ⊆
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} := by
    intro x hx
    by_contra hne
    exact hx (bdryPow_eq_exp (lt_of_le_of_ne x.2.1 (Ne.symm hne)) t)
  exact measure_mono_null hsub h0

end General

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.inner_energyCalc
#print axioms Aperanton.OffDiagOSDatum.hpow_eq_energyCalc
#print axioms Aperanton.OffDiagOSDatum.inner_hpow_eq_integral
#print axioms Aperanton.OffDiagOSDatum.inner_osRealTime_eq_integral
#print axioms Aperanton.OffDiagOSDatum.inner_osRealTime_eq_charFun
