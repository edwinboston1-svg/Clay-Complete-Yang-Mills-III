/-
  Aperanton/OSRealTimeReconstruction.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7:
    the real-time theory derived from the Euclidean one, in the time variables, for every number
    of points.

  Serves: `DOCS/III-CHRONOSTROPHE-THE-TURNING-OF-TIME.md`.

  What is built, for every `OSData` (so for `𝔇.toOSData` of every `EuclideanDatum`), with no
  continuity in the time assumed:
    1. `Cx`: the complexification of a real Hilbert space, and of its bounded operators;
    2. `hpow A z`: the complex powers of a positive contraction by the continuous functional
       calculus, holomorphic in operator norm on `Re z > 0` (`hasDerivAt_hpow`);
    3. `IsSymContrSemigroup.eq_hpow`: a symmetric contraction semigroup is `t ↦ (T 1)^t`;
    4. `bdryOp A t`: the strong limit of `A^(ε + i t)` as `ε → 0+`, the real-time evolution,
       with its group law, its adjoint and its strong continuity; `evo A z` on the closed right
       half plane;
    5. `chain`: the multi-time functions, jointly holomorphic on the open tube and continuous on
       the closed tube, for every number of time variables;
    6. `osEvolve`, `osRealTime`, `osTube`, `osWightman`: the same for the OS Hilbert space of the
       tree, with the Euclidean points identified with `osSemigroup` and `osMultiStepChain`;
    7. `tzOp`: the bounded field operators of the bounded time-zero observables of a Euclidean
       datum (the multiple reflection bound), and the Feynman–Kac formula
       `schwinger_tz_eq_osTube` for every number of fields;
    8. `osRealTime_unitary`: unitarity under continuity at time zero of the two-point functions.

  Scope (Law 51). The mathematics is classical: Osterwalder–Schrader 1973/1975 for the Hilbert
  space, the semigroup and the continuation in the time variables; Glimm–Jaffe, Quantum Physics,
  section 6.1, for the bounded time-zero fields. It carries `W = 0`; the claim is the build.
  No Hamiltonian is defined as an operator. Nothing here concerns the space directions: the
  tempered distributions on `(ℝ^4)^n`, the Lorentz invariance and the locality of
  `ClayYangMillsDefs` are not derived in this module.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.MultiPointOSWightman

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.OSRealTime

noncomputable section


/-- The complexification `H ⊕ iH` of a real inner product space `H`. -/
@[ext]
structure Cx (H : Type*) where
  re : H
  im : H

namespace Cx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `Cx H` as the product `H × H`. -/
def equivProd : Cx H ≃ H × H where
  toFun u := (u.re, u.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Cx H) := equivProd.addCommGroup

@[simp] theorem add_re (u v : Cx H) : (u + v).re = u.re + v.re := rfl
@[simp] theorem add_im (u v : Cx H) : (u + v).im = u.im + v.im := rfl
@[simp] theorem zero_re : (0 : Cx H).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cx H).im = 0 := rfl
@[simp] theorem neg_re (u : Cx H) : (-u).re = -u.re := rfl
@[simp] theorem neg_im (u : Cx H) : (-u).im = -u.im := rfl
@[simp] theorem sub_re (u v : Cx H) : (u - v).re = u.re - v.re := rfl
@[simp] theorem sub_im (u v : Cx H) : (u - v).im = u.im - v.im := rfl

instance : SMul ℂ (Cx H) :=
  ⟨fun c u ↦ ⟨c.re • u.re - c.im • u.im, c.im • u.re + c.re • u.im⟩⟩

@[simp] theorem smul_re (c : ℂ) (u : Cx H) : (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] theorem smul_im (c : ℂ) (u : Cx H) : (c • u).im = c.im • u.re + c.re • u.im := rfl

theorem one_smul' (u : Cx H) : (1 : ℂ) • u = u := by
  ext <;> simp

theorem mul_smul' (a b : ℂ) (u : Cx H) : (a * b) • u = a • b • u := by
  ext
  · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im]
    module
  · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im]
    module

theorem smul_zero' (a : ℂ) : a • (0 : Cx H) = 0 := by
  ext <;> simp

theorem smul_add' (a : ℂ) (u v : Cx H) : a • (u + v) = a • u + a • v := by
  ext
  · simp only [smul_re, smul_im, add_re, add_im]
    module
  · simp only [smul_re, smul_im, add_re, add_im]
    module

theorem add_smul' (a b : ℂ) (u : Cx H) : (a + b) • u = a • u + b • u := by
  ext
  · simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im]
    module
  · simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im]
    module

theorem zero_smul' (u : Cx H) : (0 : ℂ) • u = 0 := by
  ext <;> simp

instance : Module ℂ (Cx H) where
  __ := (inferInstance : SMul ℂ (Cx H))
  one_smul := one_smul'
  mul_smul := mul_smul'
  smul_zero := smul_zero'
  smul_add := smul_add'
  add_smul := add_smul'
  zero_smul := zero_smul'

instance : Inner ℂ (Cx H) :=
  ⟨fun u v ↦ ⟨⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ, ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ⟩⟩

theorem inner_re' (u v : Cx H) :
    (inner ℂ u v).re = ⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ := rfl

theorem inner_im' (u v : Cx H) :
    (inner ℂ u v).im = ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ := rfl

/-- The inner product core of the complexification. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℂ (Cx H) where
  toInner := inferInstance
  conj_inner_symm u v := by
    have h1 := real_inner_comm u.re v.re
    have h2 := real_inner_comm u.im v.im
    have h3 := real_inner_comm u.im v.re
    have h4 := real_inner_comm u.re v.im
    apply Complex.ext
    · simp only [Complex.conj_re, inner_re']
      linarith
    · simp only [Complex.conj_im, inner_im']
      linarith
  re_inner_nonneg u := by
    show 0 ≤ (inner ℂ u u).re
    rw [inner_re']
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  add_left u v w := by
    apply Complex.ext
    · simp only [inner_re', Complex.add_re, add_re, add_im, inner_add_left]
      ring
    · simp only [inner_im', Complex.add_im, add_re, add_im, inner_add_left]
      ring
  smul_left u v r := by
    apply Complex.ext
    · simp only [inner_re', inner_im', smul_re, smul_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    · simp only [inner_re', inner_im', smul_re, smul_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
  definite u h := by
    have hre := congrArg Complex.re h
    rw [inner_re', Complex.zero_re] at hre
    have h1 : ⟪u.re, u.re⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := u.re), real_inner_self_nonneg (x := u.im)]
    have h2 : ⟪u.im, u.im⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := u.re), real_inner_self_nonneg (x := u.im)]
    ext
    · exact inner_self_eq_zero.mp h1
    · exact inner_self_eq_zero.mp h2

instance : NormedAddCommGroup (Cx H) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (Cx H) _ _ _ core

instance : InnerProductSpace ℂ (Cx H) :=
  InnerProductSpace.ofCore core.toCore

theorem inner_re (u v : Cx H) :
    (⟪u, v⟫_ℂ).re = ⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ := rfl

theorem inner_im (u v : Cx H) :
    (⟪u, v⟫_ℂ).im = ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ := rfl

theorem norm_sq (u : Cx H) : ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have h2 : RCLike.re (⟪u, u⟫_ℂ) = ⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ := rfl
  rw [h, h2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_re_le (u : Cx H) : ‖u.re‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq]
  nlinarith [sq_nonneg ‖u.im‖]

theorem norm_im_le (u : Cx H) : ‖u.im‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq]
  nlinarith [sq_nonneg ‖u.re‖]

theorem norm_le_re_add_im (u : Cx H) : ‖u‖ ≤ ‖u.re‖ + ‖u.im‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [norm_sq]
  nlinarith [mul_nonneg (norm_nonneg u.re) (norm_nonneg u.im)]

theorem lipschitz_re : LipschitzWith 1 (fun u : Cx H ↦ u.re) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_re_le (u - v)

theorem lipschitz_im : LipschitzWith 1 (fun u : Cx H ↦ u.im) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_im_le (u - v)

instance [CompleteSpace H] : CompleteSpace (Cx H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hre : CauchySeq (fun n ↦ (u n).re) := lipschitz_re.uniformContinuous.comp_cauchySeq hu
  have him : CauchySeq (fun n ↦ (u n).im) := lipschitz_im.uniformContinuous.comp_cauchySeq hu
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hre
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete him
  refine ⟨⟨a, b⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ha
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hb
  have hsum : Tendsto (fun n ↦ ‖(u n).re - a‖ + ‖(u n).im - b‖) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  exact norm_le_re_add_im (u n - ⟨a, b⟩)

/-- The complexification of a bounded real operator. -/
def map (T : H →L[ℝ] H) : Cx H →L[ℂ] Cx H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨T u.re, T u.im⟩
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun c u ↦ by ext <;> simp }
    ‖T‖
    (fun u ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [norm_sq, mul_pow, norm_sq]
      show ‖T u.re‖ ^ 2 + ‖T u.im‖ ^ 2 ≤ ‖T‖ ^ 2 * (‖u.re‖ ^ 2 + ‖u.im‖ ^ 2)
      have h1 : ‖T u.re‖ ^ 2 ≤ (‖T‖ * ‖u.re‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u.re) 2
      have h2 : ‖T u.im‖ ^ 2 ≤ (‖T‖ * ‖u.im‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u.im) 2
      rw [mul_pow] at h1 h2
      linarith)

@[simp] theorem map_apply_re (T : H →L[ℝ] H) (u : Cx H) : (map T u).re = T u.re := rfl
@[simp] theorem map_apply_im (T : H →L[ℝ] H) (u : Cx H) : (map T u).im = T u.im := rfl

theorem map_mul (S T : H →L[ℝ] H) : map (S * T) = map S * map T := by
  ext u <;> rfl

theorem map_one : map (1 : H →L[ℝ] H) = 1 := by
  ext u <;> rfl

theorem norm_map_le (T : H →L[ℝ] H) : ‖map T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem map_isSelfAdjoint [CompleteSpace H] {T : H →L[ℝ] H}
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) : IsSelfAdjoint (map T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  apply Complex.ext
  · show ⟪T u.re, v.re⟫_ℝ + ⟪T u.im, v.im⟫_ℝ = ⟪u.re, T v.re⟫_ℝ + ⟪u.im, T v.im⟫_ℝ
    rw [hT, hT]
  · show ⟪T u.re, v.im⟫_ℝ - ⟪T u.im, v.re⟫_ℝ = ⟪u.re, T v.im⟫_ℝ - ⟪u.im, T v.re⟫_ℝ
    rw [hT, hT]

/-- The real vectors inside the complexification. -/
def ofReal (x : H) : Cx H := ⟨x, 0⟩

@[simp] theorem ofReal_re (x : H) : (ofReal x).re = x := rfl
@[simp] theorem ofReal_im (x : H) : (ofReal x).im = 0 := rfl

theorem ofReal_add (x y : H) : ofReal (x + y) = ofReal x + ofReal y := by
  ext <;> simp

theorem ofReal_smul (r : ℝ) (x : H) : ofReal (r • x) = (r : ℂ) • ofReal x := by
  ext
  · simp only [smul_re, ofReal_re, ofReal_im, Complex.ofReal_re, Complex.ofReal_im, smul_zero,
      sub_zero]
  · simp only [smul_im, ofReal_re, ofReal_im, Complex.ofReal_re, Complex.ofReal_im, smul_zero,
      zero_smul, add_zero]

theorem map_ofReal (T : H →L[ℝ] H) (x : H) : map T (ofReal x) = ofReal (T x) := by
  ext <;> simp

theorem inner_ofReal (x y : H) : ⟪ofReal x, ofReal y⟫_ℂ = ((⟪x, y⟫_ℝ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [inner_re]
    simp
  · rw [inner_im]
    simp

theorem norm_ofReal (x : H) : ‖ofReal x‖ = ‖x‖ := by
  have h := norm_sq (ofReal x)
  rw [ofReal_re, ofReal_im, norm_zero] at h
  have h' : ‖ofReal x‖ ^ 2 = ‖x‖ ^ 2 := by simpa using h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

end Cx

section HoloPow

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl _ h

/-- `w ↦ (Re w)^z`. -/
def powFn (z : ℂ) (w : ℂ) : ℂ := ((w.re : ℝ) : ℂ) ^ z

theorem continuous_powFn {z : ℂ} (hz : 0 < z.re) : Continuous (powFn z) :=
  (Complex.continuous_ofReal_cpow_const hz).comp Complex.continuous_re

/-- The spectrum of a positive contraction lies in the real interval `[0, 1]`. -/
theorem spec_real {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {w : ℂ}
    (hw : w ∈ spectrum ℂ A) : w = ((w.re : ℝ) : ℂ) ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have h1 : w = ((w.re : ℝ) : ℂ) := hsa.mem_spectrum_eq_re hw
  have h2 : w.re ∈ spectrum ℝ A := by
    refine (spectrum.algebraMap_mem_iff ℂ).mp ?_
    show ((w.re : ℝ) : ℂ) ∈ spectrum ℂ A
    rw [← h1]
    exact hw
  have h3 : 0 ≤ w.re := spectrum_nonneg_of_nonneg hA h2
  have h4 : ‖w‖ ≤ 1 := by
    have h5 := spectrum.norm_le_norm_mul_of_mem hw
    have h6 : ‖(1 : K →L[ℂ] K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖w‖ ≤ ‖A‖ * ‖(1 : K →L[ℂ] K)‖ := h5
      _ ≤ 1 * 1 := mul_le_mul hA1 h6 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨h1, h3, (Complex.re_le_norm w).trans h4⟩

/-- The complex power `A^z` of a positive contraction, by the continuous functional calculus. -/
def hpow (A : K →L[ℂ] K) (z : ℂ) : K →L[ℂ] K := cfc (powFn z) A

theorem cpow_mul_cpow_of_nonneg {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ z * (x : ℂ) ^ w = (x : ℂ) ^ (z + w) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    have hzw : 0 < (z + w).re := by rw [Complex.add_re]; linarith
    rw [Complex.ofReal_zero, Complex.zero_cpow (ne_zero_of_re_pos hz),
      Complex.zero_cpow (ne_zero_of_re_pos hzw), zero_mul]
  · rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h.ne')]

theorem hpow_add {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z w : ℂ}
    (hz : 0 < z.re) (hw : 0 < w.re) : hpow A (z + w) = hpow A z * hpow A w := by
  unfold hpow
  rw [← cfc_mul (powFn z) (powFn w) A (continuous_powFn hz).continuousOn
    (continuous_powFn hw).continuousOn]
  refine cfc_congr fun v hv ↦ ?_
  obtain ⟨-, hv0, -⟩ := spec_real hA hA1 hv
  exact (cpow_mul_cpow_of_nonneg hz hw hv0).symm

theorem hpow_star {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (z : ℂ) :
    star (hpow A z) = hpow A (conj z) := by
  unfold hpow
  rw [← cfc_star]
  refine cfc_congr fun v hv ↦ ?_
  obtain ⟨-, hv0, -⟩ := spec_real hA hA1 hv
  show star (((v.re : ℝ) : ℂ) ^ z) = ((v.re : ℝ) : ℂ) ^ (conj z)
  have harg : (((v.re : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hv0]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj ((v.re : ℝ) : ℂ) z harg
  rw [Complex.conj_ofReal] at h
  exact h.symm

theorem norm_hpow_le {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    ‖hpow A z‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun v hv ↦ ?_
  obtain ⟨-, hv0, hv1⟩ := spec_real hA hA1 hv
  show ‖((v.re : ℝ) : ℂ) ^ z‖ ≤ 1
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hv0 hz.ne']
  exact Real.rpow_le_one hv0 hv1 hz.le

theorem hpow_one {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) : hpow A 1 = A := by
  have hn : IsStarNormal A := (IsSelfAdjoint.of_nonneg hA).isStarNormal
  have h : cfc (powFn 1) A = cfc (fun x : ℂ ↦ x) A := cfc_congr fun v hv ↦ by
    obtain ⟨hvr, -, -⟩ := spec_real hA hA1 hv
    show ((v.re : ℝ) : ℂ) ^ (1 : ℂ) = v
    rw [Complex.cpow_one]
    exact hvr.symm
  rw [hpow, h, cfc_id' ℂ A hn]

theorem hpow_real_isSelfAdjoint {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) :
    IsSelfAdjoint (hpow A (t : ℂ)) := by
  rw [IsSelfAdjoint, hpow_star hA hA1, Complex.conj_ofReal]

theorem hpow_real_nonneg {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    0 ≤ hpow A (t : ℂ) := by
  have h2 : (0 : ℝ) < (((t / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum : (t : ℂ) = ((t / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum, hpow_add hA hA1 h2 h2]
  have hs := hpow_real_isSelfAdjoint hA hA1 (t / 2)
  nth_rw 1 [← hs.star_eq]
  exact star_mul_self_nonneg _

/-- The `z`-derivative of `powFn z`, in a form whose continuity in `w` is plain:
`(Re w)^(z - σ/2) * (2/σ) (u log u)` with `σ = Re z`, `u = (Re w)^(σ/2)`. -/
def dpowFn (z : ℂ) (w : ℂ) : ℂ :=
  ((w.re : ℝ) : ℂ) ^ (z - ((z.re / 2 : ℝ) : ℂ)) *
    (((2 / z.re * (w.re ^ (z.re / 2) * Real.log (w.re ^ (z.re / 2))) : ℝ)) : ℂ)

theorem continuous_dpowFn {z : ℂ} (hz : 0 < z.re) : Continuous (dpowFn z) := by
  have h1 : 0 < (z - ((z.re / 2 : ℝ) : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; linarith
  have c1 : Continuous fun w : ℂ ↦ ((w.re : ℝ) : ℂ) ^ (z - ((z.re / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal_cpow_const h1).comp Complex.continuous_re
  have c2 : Continuous fun w : ℂ ↦ w.re ^ (z.re / 2) :=
    (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ z.re / 2)).comp Complex.continuous_re
  have c3 : Continuous fun w : ℂ ↦ w.re ^ (z.re / 2) * Real.log (w.re ^ (z.re / 2)) :=
    Real.continuous_mul_log.comp c2
  have c4 : Continuous fun w : ℂ ↦
      ((2 / z.re * (w.re ^ (z.re / 2) * Real.log (w.re ^ (z.re / 2))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul c3)
  exact c1.mul c4

theorem real_taylor_bound {σ ℓ t : ℝ} (hσ : 0 < σ) (hℓ : ℓ ≤ 0) (ht0 : 0 ≤ t) (ht : t ≤ σ / 2) :
    Real.exp (ℓ * σ) * ((-ℓ * t) ^ 2 * Real.exp (-ℓ * t)) ≤ 8 / σ ^ 2 * t ^ 2 := by
  have hE : 0 < Real.exp (-ℓ * σ / 2) := Real.exp_pos _
  have hE' : Real.exp (-ℓ * σ / 2) ≠ 0 := hE.ne'
  have hnℓ : 0 ≤ -ℓ := neg_nonneg.mpr hℓ
  have ha : Real.exp (ℓ * σ) = (Real.exp (-ℓ * σ / 2) * Real.exp (-ℓ * σ / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have hb : Real.exp (-ℓ * t) ≤ Real.exp (-ℓ * σ / 2) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left ht hnℓ
    linarith
  have hy0 : 0 ≤ -ℓ * σ / 2 := by
    have := mul_nonneg hnℓ hσ.le
    linarith
  have hc : ℓ ^ 2 * σ ^ 2 ≤ 8 * Real.exp (-ℓ * σ / 2) := by
    have hq := Real.quadratic_le_exp_of_nonneg hy0
    have hy : (-ℓ * σ / 2) ^ 2 = ℓ ^ 2 * σ ^ 2 / 4 := by ring
    rw [hy] at hq
    linarith
  calc Real.exp (ℓ * σ) * ((-ℓ * t) ^ 2 * Real.exp (-ℓ * t))
      ≤ Real.exp (ℓ * σ) * ((-ℓ * t) ^ 2 * Real.exp (-ℓ * σ / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (Real.exp_pos _).le
    _ = (-ℓ * t) ^ 2 * (Real.exp (-ℓ * σ / 2) *
          (Real.exp (-ℓ * σ / 2) * Real.exp (-ℓ * σ / 2))⁻¹) := by
        rw [ha]; ring
    _ = (-ℓ * t) ^ 2 * (Real.exp (-ℓ * σ / 2))⁻¹ := by
        have hEinv : Real.exp (-ℓ * σ / 2) *
            (Real.exp (-ℓ * σ / 2) * Real.exp (-ℓ * σ / 2))⁻¹ = (Real.exp (-ℓ * σ / 2))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hE', one_mul]
        rw [hEinv]
    _ = (-ℓ * t) ^ 2 / Real.exp (-ℓ * σ / 2) := (div_eq_mul_inv _ _).symm
    _ ≤ 8 / σ ^ 2 * t ^ 2 := by
        rw [div_le_iff₀ hE]
        have h8 : 8 / σ ^ 2 * t ^ 2 * Real.exp (-ℓ * σ / 2) =
            t ^ 2 * (8 * Real.exp (-ℓ * σ / 2)) / σ ^ 2 := by ring
        rw [h8, le_div_iff₀ (by positivity)]
        calc (-ℓ * t) ^ 2 * σ ^ 2 = t ^ 2 * (ℓ ^ 2 * σ ^ 2) := by ring
          _ ≤ t ^ 2 * (8 * Real.exp (-ℓ * σ / 2)) := mul_le_mul_of_nonneg_left hc (sq_nonneg t)

theorem powFn_taylor {z h : ℂ} (hz : 0 < z.re) (hh : ‖h‖ ≤ z.re / 2) {w : ℂ}
    (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1) :
    ‖powFn (z + h) w - powFn z w - h * dpowFn z w‖ ≤ 8 / z.re ^ 2 * ‖h‖ ^ 2 := by
  have hRHS : 0 ≤ 8 / z.re ^ 2 * ‖h‖ ^ 2 := by positivity
  have hzh : 0 < (z + h).re := by
    have h1 : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
    have h2 : -|h.re| ≤ h.re := neg_abs_le h.re
    rw [Complex.add_re]
    linarith
  have hzs : 0 < (z - ((z.re / 2 : ℝ) : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; linarith
  rcases hw0.eq_or_lt with hx | hx
  · have e1 : powFn (z + h) w = 0 := by
      unfold powFn
      rw [← hx, Complex.ofReal_zero, Complex.zero_cpow (ne_zero_of_re_pos hzh)]
    have e2 : powFn z w = 0 := by
      unfold powFn
      rw [← hx, Complex.ofReal_zero, Complex.zero_cpow (ne_zero_of_re_pos hz)]
    have e3 : dpowFn z w = 0 := by
      unfold dpowFn
      rw [← hx, Complex.ofReal_zero, Complex.zero_cpow (ne_zero_of_re_pos hzs), zero_mul]
    rw [e1, e2, e3, mul_zero, sub_zero, sub_zero, norm_zero]
    exact hRHS
  · have hℓ : Real.log w.re ≤ 0 := Real.log_nonpos hx.le hw1
    have hcp : ∀ ζ : ℂ, ((w.re : ℝ) : ℂ) ^ ζ =
        Complex.exp (((Real.log w.re : ℝ) : ℂ) * ζ) := by
      intro ζ
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.ofReal_log hx.le]
    have e1 : powFn (z + h) w =
        Complex.exp (((Real.log w.re : ℝ) : ℂ) * z) *
          Complex.exp (((Real.log w.re : ℝ) : ℂ) * h) := by
      show ((w.re : ℝ) : ℂ) ^ (z + h) = _
      rw [hcp, mul_add, Complex.exp_add]
    have e2 : powFn z w = Complex.exp (((Real.log w.re : ℝ) : ℂ) * z) := hcp z
    have e3 : dpowFn z w =
        Complex.exp (((Real.log w.re : ℝ) : ℂ) * z) * ((Real.log w.re : ℝ) : ℂ) := by
      have hr : 2 / z.re * (w.re ^ (z.re / 2) * Real.log (w.re ^ (z.re / 2))) =
          Real.exp (Real.log w.re * (z.re / 2)) * Real.log w.re := by
        rw [Real.log_rpow hx, Real.rpow_def_of_pos hx]
        have h21 : 2 / z.re * (z.re / 2) = 1 := by
          field_simp
        calc 2 / z.re * (Real.exp (Real.log w.re * (z.re / 2)) * (z.re / 2 * Real.log w.re))
            = (2 / z.re * (z.re / 2)) *
                (Real.exp (Real.log w.re * (z.re / 2)) * Real.log w.re) := by ring
          _ = Real.exp (Real.log w.re * (z.re / 2)) * Real.log w.re := by
              rw [h21, one_mul]
      unfold dpowFn
      rw [hr, hcp, Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have key : powFn (z + h) w - powFn z w - h * dpowFn z w =
        Complex.exp (((Real.log w.re : ℝ) : ℂ) * z) *
          (Complex.exp (((Real.log w.re : ℝ) : ℂ) * h) - 1 - ((Real.log w.re : ℝ) : ℂ) * h) := by
      rw [e1, e2, e3]
      ring
    have hre : (((Real.log w.re : ℝ) : ℂ) * z).re = Real.log w.re * z.re := by
      rw [Complex.re_ofReal_mul]
    have hu : ‖((Real.log w.re : ℝ) : ℂ) * h‖ = -Real.log w.re * ‖h‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hℓ]
    have hexp : ‖Complex.exp (((Real.log w.re : ℝ) : ℂ) * h) - 1 - ((Real.log w.re : ℝ) : ℂ) * h‖ ≤
        (-Real.log w.re * ‖h‖) ^ 2 * Real.exp (-Real.log w.re * ‖h‖) := by
      have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (((Real.log w.re : ℝ) : ℂ) * h) 2
      rw [hu] at h2
      have hsum : ∑ m ∈ Finset.range 2, (((Real.log w.re : ℝ) : ℂ) * h) ^ m / (m.factorial : ℂ) =
          1 + ((Real.log w.re : ℝ) : ℂ) * h := by
        simp [Finset.sum_range_succ]
      rw [hsum, ← sub_sub] at h2
      exact h2
    rw [key, norm_mul, Complex.norm_exp, hre]
    calc Real.exp (Real.log w.re * z.re) *
          ‖Complex.exp (((Real.log w.re : ℝ) : ℂ) * h) - 1 - ((Real.log w.re : ℝ) : ℂ) * h‖
        ≤ Real.exp (Real.log w.re * z.re) *
          ((-Real.log w.re * ‖h‖) ^ 2 * Real.exp (-Real.log w.re * ‖h‖)) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ 8 / z.re ^ 2 * ‖h‖ ^ 2 := real_taylor_bound hz hℓ (norm_nonneg h) hh

/-- **Holomorphy of the powers.** `z ↦ A^z` is complex differentiable in operator norm on the
open right half plane. -/
theorem hasDerivAt_hpow {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (hpow A) (cfc (dpowFn z) A) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun h : ℂ ↦ hpow A (z + h) - hpow A z - h • cfc (dpowFn z) A) =O[𝓝 0]
      fun h : ℂ ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (8 / z.re ^ 2) ?_
    have hball : Metric.closedBall (0 : ℂ) (z.re / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [hball] with h hh
    rw [mem_closedBall_zero_iff] at hh
    have hzh : 0 < (z + h).re := by
      have h1 : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
      have h2 : -|h.re| ≤ h.re := neg_abs_le h.re
      rw [Complex.add_re]
      linarith
    have hc1 : ContinuousOn (powFn (z + h)) (spectrum ℂ A) := (continuous_powFn hzh).continuousOn
    have hc2 : ContinuousOn (powFn z) (spectrum ℂ A) := (continuous_powFn hz).continuousOn
    have hc3 : ContinuousOn (dpowFn z) (spectrum ℂ A) := (continuous_dpowFn hz).continuousOn
    have e3 : cfc (fun w ↦ h * dpowFn z w) A = h • cfc (dpowFn z) A :=
      cfc_const_mul h (dpowFn z) A hc3
    have e2 : cfc (fun w ↦ powFn (z + h) w - powFn z w) A =
        cfc (powFn (z + h)) A - cfc (powFn z) A :=
      cfc_sub (powFn (z + h)) (powFn z) A hc1 hc2
    have e1 : cfc (fun w ↦ (powFn (z + h) w - powFn z w) - h * dpowFn z w) A =
        cfc (fun w ↦ powFn (z + h) w - powFn z w) A - cfc (fun w ↦ h * dpowFn z w) A :=
      cfc_sub (fun w ↦ powFn (z + h) w - powFn z w) (fun w ↦ h * dpowFn z w) A
        (hc1.sub hc2) (continuousOn_const.mul hc3)
    have key : hpow A (z + h) - hpow A z - h • cfc (dpowFn z) A =
        cfc (fun w ↦ (powFn (z + h) w - powFn z w) - h * dpowFn z w) A := by
      rw [e1, e2, e3]
      rfl
    rw [key, norm_pow]
    refine norm_cfc_le (by positivity) fun w hw ↦ ?_
    obtain ⟨-, hw0, hw1⟩ := spec_real hA hA1 hw
    exact powFn_taylor hz hh hw0 hw1
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

theorem differentiableOn_hpow {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    DifferentiableOn ℂ (hpow A) {z : ℂ | 0 < z.re} :=
  fun z hz ↦ (hasDerivAt_hpow hA hA1 hz).differentiableAt.differentiableWithinAt

theorem continuousAt_hpow {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (hpow A) z :=
  (hasDerivAt_hpow hA hA1 hz).continuousAt

end HoloPow

section Identification

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A symmetric contraction semigroup on a complex Hilbert space, indexed by `t > 0`.
No continuity in `t` is assumed. -/
structure IsSymContrSemigroup (T : ℝ → K →L[ℂ] K) : Prop where
  add : ∀ {s t : ℝ}, 0 < s → 0 < t → T (s + t) = T s * T t
  sa : ∀ {t : ℝ}, 0 < t → IsSelfAdjoint (T t)
  norm_le : ∀ {t : ℝ}, 0 < t → ‖T t‖ ≤ 1

/-- Dyadic points approximate every positive real from both sides. -/
theorem exists_dyadic_near {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∃ (k p : ℕ), 1 ≤ p ∧ (p : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t ∧
      t < ((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ∧ (2 : ℝ)⁻¹ ^ k < δ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hδ ht) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hsδ : (2 : ℝ)⁻¹ ^ k < δ := lt_of_lt_of_le hk (min_le_left _ _)
  have hst : (2 : ℝ)⁻¹ ^ k < t := lt_of_lt_of_le hk (min_le_right _ _)
  refine ⟨k, ⌊t / (2 : ℝ)⁻¹ ^ k⌋₊, ?_, ?_, ?_, hsδ⟩
  · rw [Nat.one_le_floor_iff, le_div_iff₀ hs]
    linarith
  · have h := Nat.floor_le (div_nonneg ht.le hs.le)
    rwa [le_div_iff₀ hs] at h
  · have h := Nat.lt_floor_add_one (t / (2 : ℝ)⁻¹ ^ k)
    rwa [div_lt_iff₀ hs] at h

namespace IsSymContrSemigroup

variable {T : ℝ → K →L[ℂ] K}

theorem nonneg (hT : IsSymContrSemigroup T) {t : ℝ} (ht : 0 < t) : 0 ≤ T t := by
  have h2 : 0 < t / 2 := by linarith
  have hTt : T t = T (t / 2) * T (t / 2) := by
    rw [← hT.add h2 h2]
    congr 1
    ring
  rw [hTt]
  nth_rw 1 [← (hT.sa h2).star_eq]
  exact star_mul_self_nonneg _

theorem gen_nonneg (hT : IsSymContrSemigroup T) : 0 ≤ T 1 := hT.nonneg one_pos

theorem gen_norm_le (hT : IsSymContrSemigroup T) : ‖T 1‖ ≤ 1 := hT.norm_le one_pos

theorem norm_apply_antitone (hT : IsSymContrSemigroup T) (x : K) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : ‖T t x‖ ≤ ‖T s x‖ := by
  rcases hst.eq_or_lt with h | h
  · rw [h]
  · have hd : 0 < t - s := by linarith
    have hTt : T t = T (t - s) * T s := by
      rw [← hT.add hd hs]
      congr 1
      ring
    rw [hTt]
    calc ‖(T (t - s) * T s) x‖ = ‖T (t - s) (T s x)‖ := rfl
      _ ≤ ‖T (t - s)‖ * ‖T s x‖ := (T (t - s)).le_opNorm _
      _ ≤ 1 * ‖T s x‖ := mul_le_mul_of_nonneg_right (hT.norm_le hd) (norm_nonneg _)
      _ = ‖T s x‖ := one_mul _

theorem dyadic (hT : IsSymContrSemigroup T) (k : ℕ) :
    T ((2 : ℝ)⁻¹ ^ k) = hpow (T 1) ((((2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) := by
  have hA := hT.gen_nonneg
  have hA1 := hT.gen_norm_le
  induction k with
  | zero =>
    rw [pow_zero, Complex.ofReal_one, hpow_one hA hA1]
  | succ k ih =>
    have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have hss : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by
      rw [pow_succ]
      ring
    have hb0 : 0 ≤ T ((2 : ℝ)⁻¹ ^ (k + 1)) := hT.nonneg hs
    have hb2 : T ((2 : ℝ)⁻¹ ^ (k + 1)) * T ((2 : ℝ)⁻¹ ^ (k + 1)) =
        hpow (T 1) ((((2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) := by
      rw [← hT.add hs hs, hss, ih]
    have hc0 : 0 ≤ hpow (T 1) ((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ)) : ℂ) := hpow_real_nonneg hA hA1 hs
    have hsre : 0 < ((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ)) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hs
    have hc2 : hpow (T 1) ((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ)) : ℂ) *
        hpow (T 1) ((((2 : ℝ)⁻¹ ^ (k + 1) : ℝ)) : ℂ) =
        hpow (T 1) ((((2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) := by
      rw [← hpow_add hA hA1 hsre hsre, ← Complex.ofReal_add, hss]
    exact (CFC.sqrt_unique hb2 hb0).symm.trans (CFC.sqrt_unique hc2 hc0)

theorem dyadic_mul (hT : IsSymContrSemigroup T) (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    T ((p : ℝ) * (2 : ℝ)⁻¹ ^ k) = hpow (T 1) ((((p : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) := by
  have hA := hT.gen_nonneg
  have hA1 := hT.gen_norm_le
  have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  induction p, hp using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, one_mul]
    exact hT.dyadic k
  | succ p hp ih =>
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hps : (0 : ℝ) < (p : ℝ) * (2 : ℝ)⁻¹ ^ k := mul_pos hp0 hs
    have hsplit : ((p + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k =
        (p : ℝ) * (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ k := by
      push_cast
      ring
    have hre1 : 0 < ((((p : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hps
    have hre2 : 0 < ((((2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hs
    rw [hsplit, hT.add hps hs, ih, hT.dyadic k, Complex.ofReal_add, hpow_add hA hA1 hre1 hre2]

theorem norm_apply_eq_hpow (hT : IsSymContrSemigroup T) (x : K) {t : ℝ} (ht : 0 < t) :
    ‖T t x‖ = ‖hpow (T 1) (t : ℂ) x‖ := by
  have hA := hT.gen_nonneg
  have hA1 := hT.gen_norm_le
  have hG : ContinuousAt (fun s : ℝ ↦ ‖hpow (T 1) (s : ℂ) x‖) t := by
    have h1 : ContinuousAt (hpow (T 1)) ((t : ℝ) : ℂ) :=
      continuousAt_hpow hA hA1 (by rw [Complex.ofReal_re]; exact ht)
    have h2 : ContinuousAt (fun s : ℝ ↦ hpow (T 1) (s : ℂ)) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ)) h1 Complex.continuous_ofReal.continuousAt
    exact (h2.clm_apply continuousAt_const).norm
  have key : ∀ ε > 0, ‖T t x‖ ≤ ‖hpow (T 1) (t : ℂ) x‖ + ε ∧
      ‖hpow (T 1) (t : ℂ) x‖ ≤ ‖T t x‖ + ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.mp hG ε hε
    obtain ⟨k, p, hp1, hpl, hpu, hsδ⟩ := exists_dyadic_near ht hδ
    have hs : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hps : (0 : ℝ) < (p : ℝ) * (2 : ℝ)⁻¹ ^ k := mul_pos hp0 hs
    have hpu' : t ≤ ((p + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      push_cast
      exact hpu.le
    have m1 : ‖T t x‖ ≤ ‖T ((p : ℝ) * (2 : ℝ)⁻¹ ^ k) x‖ := hT.norm_apply_antitone x hps hpl
    have m2 : ‖T (((p + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k) x‖ ≤ ‖T t x‖ :=
      hT.norm_apply_antitone x ht hpu'
    rw [hT.dyadic_mul k hp1] at m1
    rw [hT.dyadic_mul k (Nat.le_add_left 1 p)] at m2
    have c1 : dist ‖hpow (T 1) ((((p : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) x‖
        ‖hpow (T 1) (t : ℂ) x‖ < ε := by
      refine hδG ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have c2 : dist ‖hpow (T 1) (((((p + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k : ℝ)) : ℂ) x‖
        ‖hpow (T 1) (t : ℂ) x‖ < ε := by
      refine hδG ?_
      rw [Real.dist_eq, abs_lt]
      push_cast
      constructor <;> linarith
    rw [Real.dist_eq, abs_lt] at c1 c2
    constructor <;> linarith
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (key ε hε).1)
    (le_of_forall_pos_le_add fun ε hε ↦ (key ε hε).2)

/-- **The semigroup is the family of powers of its generator `T 1`.** -/
theorem eq_hpow (hT : IsSymContrSemigroup T) {t : ℝ} (ht : 0 < t) :
    T t = hpow (T 1) (t : ℂ) := by
  have hA := hT.gen_nonneg
  have hA1 := hT.gen_norm_le
  have h2 : 0 < t / 2 := by linarith
  have h2re : 0 < (((t / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact h2
  have hTt : T t = T (t / 2) * T (t / 2) := by
    rw [← hT.add h2 h2]
    congr 1
    ring
  have hPt : hpow (T 1) (t : ℂ) =
      hpow (T 1) ((t / 2 : ℝ) : ℂ) * hpow (T 1) ((t / 2 : ℝ) : ℂ) := by
    rw [← hpow_add hA hA1 h2re h2re, ← Complex.ofReal_add]
    congr 2
    ring
  have hsym1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hT.sa h2)
  have hsym2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (hpow_real_isSelfAdjoint hA hA1 (t / 2))
  apply ContinuousLinearMap.coe_injective
  refine (ext_inner_map _ _).mp fun x ↦ ?_
  show ⟪T t x, x⟫_ℂ = ⟪hpow (T 1) (t : ℂ) x, x⟫_ℂ
  have e1 : ⟪T t x, x⟫_ℂ = ((‖T (t / 2) x‖ : ℝ) : ℂ) ^ 2 := by
    rw [hTt]
    calc ⟪(T (t / 2) * T (t / 2)) x, x⟫_ℂ = ⟪T (t / 2) x, T (t / 2) x⟫_ℂ :=
          hsym1 (T (t / 2) x) x
      _ = ((‖T (t / 2) x‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  have e2 : ⟪hpow (T 1) (t : ℂ) x, x⟫_ℂ =
      ((‖hpow (T 1) ((t / 2 : ℝ) : ℂ) x‖ : ℝ) : ℂ) ^ 2 := by
    rw [hPt]
    calc ⟪(hpow (T 1) ((t / 2 : ℝ) : ℂ) * hpow (T 1) ((t / 2 : ℝ) : ℂ)) x, x⟫_ℂ =
          ⟪hpow (T 1) ((t / 2 : ℝ) : ℂ) x, hpow (T 1) ((t / 2 : ℝ) : ℂ) x⟫_ℂ :=
          hsym2 (hpow (T 1) ((t / 2 : ℝ) : ℂ) x) x
      _ = ((‖hpow (T 1) ((t / 2 : ℝ) : ℂ) x‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [e1, e2, hT.norm_apply_eq_hpow x h2]

end IsSymContrSemigroup

end Identification

section Boundary

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {A : K →L[ℂ] K}

theorem continuous_mk_left (t : ℝ) : Continuous fun ε : ℝ ↦ (⟨ε, t⟩ : ℂ) := by
  have h : (fun ε : ℝ ↦ (⟨ε, t⟩ : ℂ)) = fun ε : ℝ ↦ (ε : ℂ) + (t : ℂ) * Complex.I := by
    funext ε
    exact Complex.mk_eq_add_mul_I ε t
  rw [h]
  exact Complex.continuous_ofReal.add continuous_const

theorem continuous_mk_right (ε : ℝ) : Continuous fun t : ℝ ↦ (⟨ε, t⟩ : ℂ) := by
  have h : (fun t : ℝ ↦ (⟨ε, t⟩ : ℂ)) = fun t : ℝ ↦ (ε : ℂ) + (t : ℂ) * Complex.I := by
    funext t
    exact Complex.mk_eq_add_mul_I ε t
  rw [h]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem norm_hpow_apply_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (x : K) :
    ‖hpow A z x‖ ≤ ‖x‖ :=
  calc ‖hpow A z x‖ ≤ ‖hpow A z‖ * ‖x‖ := (hpow A z).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_hpow_le hA hA1 hz) (norm_nonneg _)
    _ = ‖x‖ := one_mul _

/-- `⟪A^z x, A^w y⟫ = ⟪A^(conj w + z) x, y⟫`. -/
theorem inner_hpow_hpow (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (x y : K) : ⟪hpow A z x, hpow A w y⟫_ℂ = ⟪hpow A (conj w + z) x, y⟫_ℂ := by
  have hcw : 0 < (conj w).re := by
    rw [Complex.conj_re]
    exact hw
  rw [hpow_add hA hA1 hcw hz, ← hpow_star hA hA1 w, ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_left (hpow A w) y (hpow A z x)).symm

/-- `s ↦ Re ⟪A^s x, x⟫`; for `s > 0` it is `‖A^(s/2) x‖²`. -/
def qf (A : K →L[ℂ] K) (x : K) (s : ℝ) : ℝ := RCLike.re ⟪hpow A (s : ℂ) x, x⟫_ℂ

theorem norm_sq_hpow_apply (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (x : K) :
    ‖hpow A z x‖ ^ 2 = qf A x (2 * z.re) := by
  have h : conj z + z = ((2 * z.re : ℝ) : ℂ) := by
    rw [add_comm, Complex.add_conj]
  unfold qf
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_hpow_hpow hA hA1 hz hz, h]

theorem isSymContrSemigroup_hpow (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    IsSymContrSemigroup (fun t : ℝ ↦ hpow A (t : ℂ)) where
  add := fun {s t} hs ht ↦ by
    show hpow A ((s + t : ℝ) : ℂ) = hpow A (s : ℂ) * hpow A (t : ℂ)
    rw [Complex.ofReal_add]
    exact hpow_add hA hA1 (by rw [Complex.ofReal_re]; exact hs)
      (by rw [Complex.ofReal_re]; exact ht)
  sa := fun {t} _ ↦ hpow_real_isSelfAdjoint hA hA1 t
  norm_le := fun {t} ht ↦ norm_hpow_le hA hA1 (by rw [Complex.ofReal_re]; exact ht)

theorem qf_eq (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {s : ℝ} (hs : 0 < s) :
    qf A x s = ‖hpow A ((s / 2 : ℝ) : ℂ) x‖ ^ 2 := by
  have h := norm_sq_hpow_apply hA hA1 (z := ((s / 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith) x
  rw [h, Complex.ofReal_re]
  congr 1
  ring

theorem qf_antitone (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {s s' : ℝ} (hs : 0 < s)
    (hss' : s ≤ s') : qf A x s' ≤ qf A x s := by
  rw [qf_eq hA hA1 x hs, qf_eq hA hA1 x (lt_of_lt_of_le hs hss')]
  have h := (isSymContrSemigroup_hpow hA hA1).norm_apply_antitone x (s := s / 2) (t := s' / 2)
    (by linarith) (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem qf_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {s : ℝ} (hs : 0 < s) :
    qf A x s ≤ ‖x‖ ^ 2 := by
  rw [qf_eq hA hA1 x hs]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_hpow_apply_le hA hA1 (by rw [Complex.ofReal_re]; linarith) x) 2

theorem re_inner_hpow_line (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (t : ℝ) (x : K) :
    RCLike.re ⟪hpow A ⟨ε, t⟩ x, hpow A ⟨ε', t⟩ x⟫_ℂ = qf A x (ε + ε') := by
  have h : conj (⟨ε', t⟩ : ℂ) + (⟨ε, t⟩ : ℂ) = ((ε + ε' : ℝ) : ℂ) := by
    apply Complex.ext
    · show ε' + ε = ε + ε'
      ring
    · show -t + t = 0
      ring
  unfold qf
  rw [inner_hpow_hpow hA hA1 (z := ⟨ε, t⟩) (w := ⟨ε', t⟩) hε hε', h]

/-- the supremum of `qf A x` over `s > 0` (its limit as `s → 0+`) -/
def qsup (A : K →L[ℂ] K) (x : K) : ℝ := ⨆ s : Set.Ioi (0 : ℝ), qf A x s

theorem qf_le_qsup (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {s : ℝ} (hs : 0 < s) :
    qf A x s ≤ qsup A x := by
  have hbdd : BddAbove (Set.range fun s : Set.Ioi (0 : ℝ) ↦ qf A x s) := by
    refine ⟨‖x‖ ^ 2, ?_⟩
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    exact qf_le hA hA1 x hs
  exact le_ciSup hbdd ⟨s, hs⟩

theorem exists_qf_gt (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ qsup A x - η < qf A x s₀ := by
  have h : qsup A x - η < ⨆ s : Set.Ioi (0 : ℝ), qf A x s := by
    show qsup A x - η < qsup A x
    linarith
  obtain ⟨⟨s, hs⟩, hlt⟩ := exists_lt_of_lt_ciSup h
  exact ⟨s, hs, hlt⟩

theorem norm_sq_hpow_sub_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (t : ℝ) (x : K) :
    ‖hpow A ⟨ε, t⟩ x - hpow A ⟨ε', t⟩ x‖ ^ 2 ≤ 2 * (qsup A x - qf A x (2 * (ε + ε'))) := by
  have e1 : ‖hpow A ⟨ε, t⟩ x‖ ^ 2 = qf A x (2 * ε) :=
    norm_sq_hpow_apply hA hA1 (z := ⟨ε, t⟩) hε x
  have e2 : ‖hpow A ⟨ε', t⟩ x‖ ^ 2 = qf A x (2 * ε') :=
    norm_sq_hpow_apply hA hA1 (z := ⟨ε', t⟩) hε' x
  have e3 := re_inner_hpow_line hA hA1 hε hε' t x
  have hexp : ‖hpow A ⟨ε, t⟩ x - hpow A ⟨ε', t⟩ x‖ ^ 2 =
      qf A x (2 * ε) - 2 * qf A x (ε + ε') + qf A x (2 * ε') := by
    rw [norm_sub_sq (𝕜 := ℂ), e1, e2, e3]
  have b1 := qf_le_qsup hA hA1 x (s := 2 * ε) (by linarith)
  have b2 := qf_le_qsup hA hA1 x (s := 2 * ε') (by linarith)
  have b3 := qf_antitone hA hA1 x (s := ε + ε') (s' := 2 * (ε + ε')) (by linarith) (by linarith)
  rw [hexp]
  linarith

theorem cauchy_hpow_line (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) (x : K) :
    Cauchy (Filter.map (fun ε : ℝ ↦ hpow A ⟨ε, t⟩ x) (𝓝[>] (0 : ℝ))) := by
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun η hη ↦ ?_⟩
  obtain ⟨s₀, hs₀, hlt⟩ := exists_qf_gt hA hA1 x (η := η ^ 2 / 2) (by positivity)
  refine ⟨(fun ε : ℝ ↦ hpow A ⟨ε, t⟩ x) '' Set.Ioc 0 (s₀ / 4),
    Filter.image_mem_map (Ioc_mem_nhdsGT (by positivity)), ?_⟩
  rintro _ ⟨ε, hε, rfl⟩ _ ⟨ε', hε', rfl⟩
  rw [dist_eq_norm]
  have hb := norm_sq_hpow_sub_le hA hA1 hε.1 hε'.1 t x
  have hanti : qf A x s₀ ≤ qf A x (2 * (ε + ε')) :=
    qf_antitone hA hA1 x (by linarith [hε.1, hε'.1]) (by linarith [hε.2, hε'.2])
  have hsq : ‖hpow A ⟨ε, t⟩ x - hpow A ⟨ε', t⟩ x‖ ^ 2 < η ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq

/-- the boundary value `lim_{ε → 0+} A^(ε + i t) x` -/
def bdryFun (A : K →L[ℂ] K) (t : ℝ) (x : K) : K :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ hpow A ⟨ε, t⟩ x)

theorem tendsto_bdryFun (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) (x : K) :
    Tendsto (fun ε : ℝ ↦ hpow A ⟨ε, t⟩ x) (𝓝[>] (0 : ℝ)) (𝓝 (bdryFun A t x)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (cauchy_hpow_line hA hA1 t x))

/-- the truncated family used to build the boundary operator -/
def lineFam (A : K →L[ℂ] K) (t : ℝ) (ε : ℝ) : K →L[ℂ] K :=
  if 0 < ε then hpow A ⟨ε, t⟩ else 0

theorem norm_lineFam_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t ε : ℝ) : ‖lineFam A t ε‖ ≤ 1 := by
  unfold lineFam
  split_ifs with h
  · exact norm_hpow_le hA hA1 (z := ⟨ε, t⟩) h
  · rw [norm_zero]
    exact zero_le_one

/-- **The real-time evolution** `U(t) = s-lim_{ε → 0+} A^(ε + i t)` of a positive contraction
`A` (zero if `A` is not one). -/
def bdryOp (A : K →L[ℂ] K) (t : ℝ) : K →L[ℂ] K :=
  haveI : Decidable (0 ≤ A ∧ ‖A‖ ≤ 1) := Classical.propDecidable _
  if h : 0 ≤ A ∧ ‖A‖ ≤ 1 then
    ContinuousLinearMap.ofTendstoOfBoundedRange (l := 𝓝[>] (0 : ℝ)) (bdryFun A t) (lineFam A t)
      (tendsto_pi_nhds.mpr fun x ↦ (tendsto_bdryFun h.1 h.2 t x).congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        show hpow A ⟨ε, t⟩ x = (if 0 < ε then hpow A ⟨ε, t⟩ else 0) x
        rw [ite_eq_left (Set.mem_Ioi.mp hε)]))
      (isBounded_iff_forall_norm_le.mpr ⟨1, by
        rintro _ ⟨ε, rfl⟩
        exact norm_lineFam_le h.1 h.2 t ε⟩)
  else 0

theorem bdryOp_apply (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) (x : K) :
    bdryOp A t x = bdryFun A t x := by
  unfold bdryOp
  rw [dite_eq_left ⟨hA, hA1⟩]
  rfl

theorem tendsto_bdryOp (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) (x : K) :
    Tendsto (fun ε : ℝ ↦ hpow A ⟨ε, t⟩ x) (𝓝[>] (0 : ℝ)) (𝓝 (bdryOp A t x)) := by
  rw [bdryOp_apply hA hA1]
  exact tendsto_bdryFun hA hA1 t x

theorem norm_bdryOp_apply_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) (x : K) :
    ‖bdryOp A t x‖ ≤ ‖x‖ := by
  refine le_of_tendsto (tendsto_bdryOp hA hA1 t x).norm ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact norm_hpow_apply_le hA hA1 (z := ⟨ε, t⟩) hε x

theorem norm_bdryOp_le (A : K →L[ℂ] K) (t : ℝ) : ‖bdryOp A t‖ ≤ 1 := by
  by_cases h : 0 ≤ A ∧ ‖A‖ ≤ 1
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact norm_bdryOp_apply_le h.1 h.2 t x
  · unfold bdryOp
    rw [dite_eq_right h, norm_zero]
    exact zero_le_one

theorem norm_sq_hpow_sub_bdryOp_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (x : K) :
    ‖hpow A ⟨ε, t⟩ x - bdryOp A t x‖ ^ 2 ≤ 2 * (qsup A x - qf A x (4 * ε)) := by
  have hlim : Tendsto (fun ε' : ℝ ↦ ‖hpow A ⟨ε, t⟩ x - hpow A ⟨ε', t⟩ x‖ ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (‖hpow A ⟨ε, t⟩ x - bdryOp A t x‖ ^ 2)) :=
    ((tendsto_const_nhds.sub (tendsto_bdryOp hA hA1 t x)).norm).pow 2
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hε] with ε' hε'
  have hb := norm_sq_hpow_sub_le hA hA1 hε hε'.1 t x
  have hanti : qf A x (4 * ε) ≤ qf A x (2 * (ε + ε')) :=
    qf_antitone hA hA1 x (by linarith [hε'.1]) (by linarith [hε'.2])
  linarith

/-- The convergence `A^(ε + i t) x → U(t) x` is uniform in `t`. -/
theorem exists_modulus (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ t : ℝ,
      ‖hpow A ⟨ε, t⟩ x - bdryOp A t x‖ < η := by
  obtain ⟨s₀, hs₀, hlt⟩ := exists_qf_gt hA hA1 x (η := η ^ 2 / 2) (by positivity)
  refine ⟨s₀ / 4, by positivity, fun ε hε hεδ t ↦ ?_⟩
  have hb := norm_sq_hpow_sub_bdryOp_le hA hA1 hε t x
  have hanti : qf A x s₀ ≤ qf A x (4 * ε) := qf_antitone hA hA1 x (by linarith) (by linarith)
  have hsq : ‖hpow A ⟨ε, t⟩ x - bdryOp A t x‖ ^ 2 < η ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq

theorem tendsto_hpow_add_line (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (t : ℝ)
    (x : K) :
    Tendsto (fun ε : ℝ ↦ hpow A (z + ⟨ε, t⟩) x) (𝓝[>] (0 : ℝ))
      (𝓝 (hpow A (z + ⟨0, t⟩) x)) := by
  have hz0 : 0 < (z + (⟨0, t⟩ : ℂ)).re := by
    show 0 < z.re + 0
    linarith
  have hc1 : ContinuousAt (hpow A) (z + (⟨0, t⟩ : ℂ)) := continuousAt_hpow hA hA1 hz0
  have hc2 : ContinuousAt (fun ε : ℝ ↦ z + (⟨ε, t⟩ : ℂ)) 0 :=
    (continuous_const.add (continuous_mk_left t)).continuousAt
  have hc3 : ContinuousAt (fun ε : ℝ ↦ hpow A (z + ⟨ε, t⟩)) 0 :=
    ContinuousAt.comp (f := fun ε : ℝ ↦ z + (⟨ε, t⟩ : ℂ)) hc1 hc2
  have hc : ContinuousAt (fun ε : ℝ ↦ hpow A (z + ⟨ε, t⟩) x) 0 :=
    hc3.clm_apply continuousAt_const
  exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto

theorem hpow_bdryOp (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (t : ℝ) (x : K) :
    hpow A z (bdryOp A t x) = hpow A (z + ⟨0, t⟩) x := by
  have h1 : Tendsto (fun ε : ℝ ↦ hpow A z (hpow A ⟨ε, t⟩ x)) (𝓝[>] (0 : ℝ))
      (𝓝 (hpow A z (bdryOp A t x))) :=
    ((hpow A z).continuous.tendsto _).comp (tendsto_bdryOp hA hA1 t x)
  refine tendsto_nhds_unique h1 ((tendsto_hpow_add_line hA hA1 hz t x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show hpow A (z + ⟨ε, t⟩) x = (hpow A z * hpow A ⟨ε, t⟩) x
  rw [hpow_add hA hA1 hz (w := ⟨ε, t⟩) hε]

theorem bdryOp_hpow (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (t : ℝ) (x : K) :
    bdryOp A t (hpow A z x) = hpow A (z + ⟨0, t⟩) x := by
  refine tendsto_nhds_unique (tendsto_bdryOp hA hA1 t (hpow A z x))
    ((tendsto_hpow_add_line hA hA1 hz t x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show hpow A (z + ⟨ε, t⟩) x = (hpow A ⟨ε, t⟩ * hpow A z) x
  rw [add_comm z, hpow_add hA hA1 (z := ⟨ε, t⟩) hε hz]

/-- **The group law of the real-time evolution.** -/
theorem bdryOp_mul (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (s t : ℝ) :
    bdryOp A s * bdryOp A t = bdryOp A (s + t) := by
  ext x
  show bdryOp A s (bdryOp A t x) = bdryOp A (s + t) x
  refine tendsto_nhds_unique (tendsto_bdryOp hA hA1 s (bdryOp A t x))
    ((tendsto_bdryOp hA hA1 (s + t) x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hpow_bdryOp hA hA1 (z := ⟨ε, s⟩) hε t x]
  congr 2
  apply Complex.ext
  · show ε = ε + 0
    ring
  · rfl

theorem bdryOp_star (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) :
    star (bdryOp A t) = bdryOp A (-t) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h1 : Tendsto (fun ε : ℝ ↦ ⟪hpow A ⟨ε, -t⟩ x, y⟫_ℂ) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪bdryOp A (-t) x, y⟫_ℂ) :=
    Filter.Tendsto.inner (tendsto_bdryOp hA hA1 (-t) x) tendsto_const_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ ⟪x, hpow A ⟨ε, t⟩ y⟫_ℂ) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪x, bdryOp A t y⟫_ℂ) :=
    Filter.Tendsto.inner tendsto_const_nhds (tendsto_bdryOp hA hA1 t y)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hst : star (hpow A ⟨ε, t⟩) = hpow A ⟨ε, -t⟩ := by
    rw [hpow_star hA hA1]
    congr 1
  rw [← hst, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The real-time evolution is strongly continuous. -/
theorem continuous_bdryOp_apply (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) :
    Continuous fun t : ℝ ↦ bdryOp A t x := by
  rw [Metric.continuous_iff]
  intro t₀ η hη
  obtain ⟨δ₁, hδ₁, hmod⟩ := exists_modulus hA hA1 x (η := η / 3) (by positivity)
  have hc : ContinuousAt (fun t : ℝ ↦ hpow A ⟨δ₁, t⟩ x) t₀ := by
    have hc1 : ContinuousAt (hpow A) (⟨δ₁, t₀⟩ : ℂ) :=
      continuousAt_hpow hA hA1 (z := ⟨δ₁, t₀⟩) hδ₁
    have hc3 : ContinuousAt (fun t : ℝ ↦ hpow A ⟨δ₁, t⟩) t₀ :=
      ContinuousAt.comp (f := fun t : ℝ ↦ (⟨δ₁, t⟩ : ℂ)) hc1
        (continuous_mk_right δ₁).continuousAt
    exact hc3.clm_apply continuousAt_const
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hc (η / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have h1 := hmod δ₁ hδ₁ le_rfl t
  have h2 := hmod δ₁ hδ₁ le_rfl t₀
  have h3 := hδc ht
  rw [dist_eq_norm] at h3 ⊢
  calc ‖bdryOp A t x - bdryOp A t₀ x‖
      = ‖((hpow A ⟨δ₁, t⟩ x - hpow A ⟨δ₁, t₀⟩ x) - (hpow A ⟨δ₁, t⟩ x - bdryOp A t x))
          + (hpow A ⟨δ₁, t₀⟩ x - bdryOp A t₀ x)‖ := by
        congr 1
        abel
    _ ≤ ‖(hpow A ⟨δ₁, t⟩ x - hpow A ⟨δ₁, t₀⟩ x) - (hpow A ⟨δ₁, t⟩ x - bdryOp A t x)‖
          + ‖hpow A ⟨δ₁, t₀⟩ x - bdryOp A t₀ x‖ := norm_add_le _ _
    _ ≤ (‖hpow A ⟨δ₁, t⟩ x - hpow A ⟨δ₁, t₀⟩ x‖ + ‖hpow A ⟨δ₁, t⟩ x - bdryOp A t x‖)
          + ‖hpow A ⟨δ₁, t₀⟩ x - bdryOp A t₀ x‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ < η := by linarith

/-- **The evolution on the closed right half plane**: `A^z` for `Re z > 0`, the real-time
evolution `U(Im z)` otherwise. -/
def evo (A : K →L[ℂ] K) (z : ℂ) : K →L[ℂ] K :=
  if 0 < z.re then hpow A z else bdryOp A z.im

theorem evo_of_pos {z : ℂ} (hz : 0 < z.re) : evo A z = hpow A z := ite_eq_left hz

theorem evo_of_re_eq_zero {z : ℂ} (hz : z.re = 0) : evo A z = bdryOp A z.im :=
  ite_eq_right (by rw [hz]; exact lt_irrefl 0)

theorem norm_evo_le (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) : ‖evo A z‖ ≤ 1 := by
  rcases hz.eq_or_lt with h | h
  · rw [evo_of_re_eq_zero h.symm]
    exact norm_bdryOp_le A _
  · rw [evo_of_pos h]
    exact norm_hpow_le hA hA1 h

theorem eq_mk_zero_of_re_eq_zero {w : ℂ} (hw : w.re = 0) : w = ⟨0, w.im⟩ := by
  apply Complex.ext
  · exact hw
  · rfl

/-- **The semigroup law on the closed right half plane.** -/
theorem evo_add (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    evo A (z + w) = evo A z * evo A w := by
  rcases hz.eq_or_lt with hz0 | hzp <;> rcases hw.eq_or_lt with hw0 | hwp
  · have hzw : (z + w).re = 0 := by
      rw [Complex.add_re, ← hz0, ← hw0, add_zero]
    rw [evo_of_re_eq_zero hzw, evo_of_re_eq_zero hz0.symm, evo_of_re_eq_zero hw0.symm,
      bdryOp_mul hA hA1, Complex.add_im]
  · have hzw : 0 < (z + w).re := by
      rw [Complex.add_re]
      linarith
    rw [evo_of_pos hzw, evo_of_re_eq_zero hz0.symm, evo_of_pos hwp]
    ext x
    show hpow A (z + w) x = bdryOp A z.im (hpow A w x)
    rw [bdryOp_hpow hA hA1 hwp, add_comm z w]
    congr 3
    exact eq_mk_zero_of_re_eq_zero hz0.symm
  · have hzw : 0 < (z + w).re := by
      rw [Complex.add_re]
      linarith
    rw [evo_of_pos hzw, evo_of_pos hzp, evo_of_re_eq_zero hw0.symm]
    ext x
    show hpow A (z + w) x = hpow A z (bdryOp A w.im x)
    rw [hpow_bdryOp hA hA1 hzp]
    congr 3
    exact eq_mk_zero_of_re_eq_zero hw0.symm
  · have hzw : 0 < (z + w).re := by
      rw [Complex.add_re]
      linarith
    rw [evo_of_pos hzw, evo_of_pos hzp, evo_of_pos hwp, hpow_add hA hA1 hzp hwp]

theorem evo_star (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    star (evo A z) = evo A (conj z) := by
  rcases hz.eq_or_lt with h | h
  · have hc : (conj z).re = 0 := by
      rw [Complex.conj_re]
      exact h.symm
    rw [evo_of_re_eq_zero h.symm, evo_of_re_eq_zero hc, bdryOp_star hA hA1, Complex.conj_im]
  · have hc : 0 < (conj z).re := by
      rw [Complex.conj_re]
      exact h
    rw [evo_of_pos h, evo_of_pos hc, hpow_star hA hA1]

theorem differentiableOn_evo (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    DifferentiableOn ℂ (evo A) {z : ℂ | 0 < z.re} :=
  (differentiableOn_hpow hA hA1).congr fun z hz ↦ evo_of_pos hz

/-- The evolution is strongly continuous on the closed right half plane. -/
theorem continuousWithinAt_evo_apply (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (x : K) {z₀ : ℂ}
    (hz₀ : 0 ≤ z₀.re) :
    ContinuousWithinAt (fun z ↦ evo A z x) {z : ℂ | 0 ≤ z.re} z₀ := by
  rcases hz₀.eq_or_lt with h0 | hp
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ₁, hδ₁, hmod⟩ := exists_modulus hA hA1 x (η := η / 2) (by positivity)
    have hU : ContinuousAt (fun t : ℝ ↦ bdryOp A t x) z₀.im :=
      (continuous_bdryOp_apply hA hA1 x).continuousAt
    obtain ⟨δ₂, hδ₂, hδU⟩ := Metric.continuousAt_iff.mp hU (η / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro z hz hdist
    rw [dist_eq_norm] at hdist
    have hre : |z.re| < min δ₁ δ₂ := by
      have h1 : |(z - z₀).re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re, ← h0, sub_zero] at h1
      linarith
    have him : dist z.im z₀.im < δ₂ := by
      have h1 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h1
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist (min_le_right _ _))
    have hUz := hδU him
    rw [evo_of_re_eq_zero h0.symm]
    rw [dist_eq_norm] at hUz ⊢
    rcases (show 0 ≤ z.re from hz).eq_or_lt with hz0 | hzp
    · rw [evo_of_re_eq_zero hz0.symm]
      linarith
    · rw [evo_of_pos hzp]
      have hle : z.re ≤ δ₁ :=
        le_of_lt (lt_of_lt_of_le (abs_lt.mp hre).2 (min_le_left _ _))
      have hm : ‖hpow A z x - bdryOp A z.im x‖ < η / 2 := by
        have h := hmod z.re hzp hle z.im
        rwa [Complex.eta] at h
      calc ‖hpow A z x - bdryOp A z₀.im x‖
          = ‖(hpow A z x - bdryOp A z.im x) + (bdryOp A z.im x - bdryOp A z₀.im x)‖ := by
            congr 1
            abel
        _ ≤ ‖hpow A z x - bdryOp A z.im x‖ + ‖bdryOp A z.im x - bdryOp A z₀.im x‖ :=
            norm_add_le _ _
        _ < η := by linarith
  · have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp
    have hc : ContinuousAt (fun z ↦ hpow A z x) z₀ :=
      (continuousAt_hpow hA hA1 hp).clm_apply continuousAt_const
    have heq : (fun z ↦ evo A z x) =ᶠ[𝓝 z₀] fun z ↦ hpow A z x := by
      filter_upwards [hopen] with z hz
      rw [evo_of_pos hz]
    exact (hc.congr heq.symm).continuousWithinAt

/-- Joint continuity of `(z, v) ↦ E(z) v` on the closed right half plane. -/
theorem continuousOn_evo_apply₂ (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    ContinuousOn (fun p : ℂ × K ↦ evo A p.1 p.2) ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) := by
  rintro ⟨z₀, v₀⟩ ⟨hz₀, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have hc := continuousWithinAt_evo_apply hA hA1 v₀ hz₀
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp hc (η / 2) (by positivity)
  refine ⟨min δ (η / 2), lt_min hδ (by positivity), ?_⟩
  rintro ⟨z, v⟩ ⟨hz, -⟩ hdist
  rw [Prod.dist_eq] at hdist
  obtain ⟨hd1, hd2⟩ := max_lt_iff.mp hdist
  have hd1' : dist z z₀ < δ := lt_of_lt_of_le hd1 (min_le_left _ _)
  have hd2' : dist v v₀ < η / 2 := lt_of_lt_of_le hd2 (min_le_right _ _)
  have h1 := hδc hz hd1'
  rw [dist_eq_norm] at h1 hd2' ⊢
  show ‖evo A z v - evo A z₀ v₀‖ < η
  calc ‖evo A z v - evo A z₀ v₀‖
      = ‖evo A z (v - v₀) + (evo A z v₀ - evo A z₀ v₀)‖ := by
        rw [map_sub]
        congr 1
        abel
    _ ≤ ‖evo A z (v - v₀)‖ + ‖evo A z v₀ - evo A z₀ v₀‖ := norm_add_le _ _
    _ ≤ ‖v - v₀‖ + ‖evo A z v₀ - evo A z₀ v₀‖ := by
        refine add_le_add ?_ le_rfl
        calc ‖evo A z (v - v₀)‖ ≤ ‖evo A z‖ * ‖v - v₀‖ := (evo A z).le_opNorm _
          _ ≤ 1 * ‖v - v₀‖ :=
              mul_le_mul_of_nonneg_right (norm_evo_le hA hA1 hz) (norm_nonneg _)
          _ = ‖v - v₀‖ := one_mul _
    _ < η := by linarith

end Boundary

section MultiTime

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The multi-time chain `E(z_0) B_0 E(z_1) B_1 ⋯ E(z_{m-1}) B_{m-1} x`. -/
def chain (A : K →L[ℂ] K) : ∀ (m : ℕ), (Fin m → (K →L[ℂ] K)) → (Fin m → ℂ) → K → K
  | 0, _, _, x => x
  | m + 1, B, z, x => evo A (z 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x))

theorem chain_zero (A : K →L[ℂ] K) (B : Fin 0 → (K →L[ℂ] K)) (z : Fin 0 → ℂ) (x : K) :
    chain A 0 B z x = x := rfl

theorem chain_succ (A : K →L[ℂ] K) (m : ℕ) (B : Fin (m + 1) → (K →L[ℂ] K))
    (z : Fin (m + 1) → ℂ) (x : K) :
    chain A (m + 1) B z x =
      evo A (z 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)) := rfl

/-- The chain is bounded on the closed tube. -/
theorem norm_chain_le {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    ∀ (m : ℕ) (B : Fin m → (K →L[ℂ] K)) (z : Fin m → ℂ) (x : K), (∀ j, 0 ≤ (z j).re) →
      ‖chain A m B z x‖ ≤ (∏ j, ‖B j‖) * ‖x‖
  | 0, B, z, x, _ => by
    rw [chain_zero, Fin.prod_univ_zero, one_mul]
  | m + 1, B, z, x, hz => by
    have ih := norm_chain_le hA hA1 m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x
      (fun j ↦ hz j.succ)
    rw [chain_succ, Fin.prod_univ_succ]
    calc ‖evo A (z 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x))‖
        ≤ ‖evo A (z 0)‖ * ‖B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)‖ :=
          (evo A (z 0)).le_opNorm _
      _ ≤ 1 * ‖B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)‖ :=
          mul_le_mul_of_nonneg_right (norm_evo_le hA hA1 (hz 0)) (norm_nonneg _)
      _ = ‖B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)‖ := one_mul _
      _ ≤ ‖B 0‖ * ‖chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x‖ := (B 0).le_opNorm _
      _ ≤ ‖B 0‖ * ((∏ j : Fin m, ‖B j.succ‖) * ‖x‖) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖B 0‖ * (∏ j : Fin m, ‖B j.succ‖) * ‖x‖ := by ring

/-- **Boundary values.** The chain is continuous on the closed tube `{Re z_j ≥ 0}`. -/
theorem continuousOn_chain {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    ∀ (m : ℕ) (B : Fin m → (K →L[ℂ] K)) (x : K),
      ContinuousOn (fun z : Fin m → ℂ ↦ chain A m B z x) {z | ∀ j, 0 ≤ (z j).re}
  | 0, B, x => continuousOn_const
  | m + 1, B, x => by
    have ih := continuousOn_chain hA hA1 m (fun j ↦ B j.succ) x
    have htail : Continuous fun z : Fin (m + 1) → ℂ ↦ (fun j : Fin m ↦ z j.succ) :=
      continuous_pi fun j ↦ continuous_apply j.succ
    have hmaps : Set.MapsTo (fun z : Fin (m + 1) → ℂ ↦ (fun j : Fin m ↦ z j.succ))
        {z | ∀ j, 0 ≤ (z j).re} {z | ∀ j, 0 ≤ (z j).re} := fun z hz j ↦ hz j.succ
    have h1 : ContinuousOn (fun z : Fin (m + 1) → ℂ ↦
        chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x) {z | ∀ j, 0 ≤ (z j).re} :=
      ih.comp htail.continuousOn hmaps
    have h2 : ContinuousOn (fun z : Fin (m + 1) → ℂ ↦
        B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)) {z | ∀ j, 0 ≤ (z j).re} :=
      (B 0).continuous.comp_continuousOn h1
    have h3 : ContinuousOn (fun z : Fin (m + 1) → ℂ ↦
        ((z 0, B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)) : ℂ × K))
        {z | ∀ j, 0 ≤ (z j).re} :=
      (continuous_apply 0).continuousOn.prodMk h2
    have hmaps2 : Set.MapsTo (fun z : Fin (m + 1) → ℂ ↦
        ((z 0, B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)) : ℂ × K))
        {z | ∀ j, 0 ≤ (z j).re} ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) :=
      fun z hz ↦ ⟨hz 0, Set.mem_univ _⟩
    exact (continuousOn_evo_apply₂ hA hA1).comp h3 hmaps2

theorem isOpen_tube (m : ℕ) : IsOpen {z : Fin m → ℂ | ∀ j, 0 < (z j).re} := by
  have h : {z : Fin m → ℂ | ∀ j, 0 < (z j).re} = ⋂ j : Fin m, {z | 0 < (z j).re} := by
    ext z
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))

/-- **Joint holomorphy.** The chain is complex differentiable, jointly in all the variables, on
the open tube `{Re z_j > 0}`. -/
theorem differentiableOn_chain {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    ∀ (m : ℕ) (B : Fin m → (K →L[ℂ] K)) (x : K),
      DifferentiableOn ℂ (fun z : Fin m → ℂ ↦ chain A m B z x) {z | ∀ j, 0 < (z j).re}
  | 0, B, x => differentiableOn_const _
  | m + 1, B, x => by
    have ih := differentiableOn_chain hA hA1 m (fun j ↦ B j.succ) x
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have htz : (fun j : Fin m ↦ z j.succ) ∈ {w : Fin m → ℂ | ∀ j, 0 < (w j).re} :=
      fun j ↦ hz j.succ
    have hd1 : DifferentiableAt ℂ (fun w : Fin m → ℂ ↦ chain A m (fun j ↦ B j.succ) w x)
        (fun j : Fin m ↦ z j.succ) :=
      (ih _ htz).differentiableAt ((isOpen_tube m).mem_nhds htz)
    have htail : DifferentiableAt ℂ
        (fun ζ : Fin (m + 1) → ℂ ↦ (fun j : Fin m ↦ ζ j.succ)) z :=
      differentiableAt_pi.mpr fun j ↦ differentiableAt_apply j.succ z
    have hd2 : DifferentiableAt ℂ (fun ζ : Fin (m + 1) → ℂ ↦
        chain A m (fun j ↦ B j.succ) (fun j ↦ ζ j.succ) x) z :=
      DifferentiableAt.comp (f := fun ζ : Fin (m + 1) → ℂ ↦ (fun j : Fin m ↦ ζ j.succ)) z
        hd1 htail
    have hd3 : DifferentiableAt ℂ (fun ζ : Fin (m + 1) → ℂ ↦
        B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ ζ j.succ) x)) z :=
      (B 0).differentiableAt.comp z hd2
    have hd4 : DifferentiableAt ℂ (fun ζ : Fin (m + 1) → ℂ ↦ hpow A (ζ 0)) z := by
      have h0 : DifferentiableAt ℂ (hpow A) (z 0) :=
        (hasDerivAt_hpow hA hA1 (hz 0)).differentiableAt
      exact DifferentiableAt.comp (f := fun ζ : Fin (m + 1) → ℂ ↦ ζ 0) z h0
        (differentiableAt_apply 0 z)
    have hd5 : DifferentiableAt ℂ (fun ζ : Fin (m + 1) → ℂ ↦
        hpow A (ζ 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ ζ j.succ) x))) z :=
      hd4.clm_apply hd3
    refine hd5.congr_of_eventuallyEq ?_
    have hopen : {ζ : Fin (m + 1) → ℂ | 0 < (ζ 0).re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))).mem_nhds
        (hz 0)
    filter_upwards [hopen] with ζ hζ
    show evo A (ζ 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ ζ j.succ) x)) = _
    rw [evo_of_pos hζ]

/-- The real-time chain is the limit of the chain on the tube as the real parts go to `0+`. -/
theorem tendsto_chain_boundary {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (m : ℕ)
    (B : Fin m → (K →L[ℂ] K)) (t : Fin m → ℝ) (x : K) :
    Tendsto (fun ε : ℝ ↦ chain A m B (fun j ↦ (⟨ε, t j⟩ : ℂ)) x) (𝓝[>] (0 : ℝ))
      (𝓝 (chain A m B (fun j ↦ (⟨0, t j⟩ : ℂ)) x)) := by
  have hmem : (fun j ↦ (⟨0, t j⟩ : ℂ)) ∈ {z : Fin m → ℂ | ∀ j, 0 ≤ (z j).re} :=
    fun j ↦ le_rfl
  have hc := (continuousOn_chain hA hA1 m B x) _ hmem
  have hg : Tendsto (fun ε : ℝ ↦ (fun j ↦ (⟨ε, t j⟩ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝[{z : Fin m → ℂ | ∀ j, 0 ≤ (z j).re}] (fun j ↦ (⟨0, t j⟩ : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous fun ε : ℝ ↦ (fun j : Fin m ↦ (⟨ε, t j⟩ : ℂ)) :=
        continuous_pi fun j ↦ continuous_mk_left (t j)
      exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      intro j
      exact le_of_lt (Set.mem_Ioi.mp hε)
  exact hc.tendsto.comp hg

end MultiTime

section FixedAndDecay

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {A : K →L[ℂ] K}

theorem tendsto_ofReal_seq :
    Tendsto (fun n : ℕ ↦ (((1 + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ (((1 + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop
        (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    rwa [Complex.ofReal_one] at h2
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    show (((1 + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ) ≠ 1
    intro h
    have h' : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- A vector fixed by the real powers is fixed by all the complex powers (identity theorem). -/
theorem hpow_apply_eq_of_fixed (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {v : K}
    (hv : ∀ t : ℝ, 0 < t → hpow A (t : ℂ) v = v) {z : ℂ} (hz : 0 < z.re) : hpow A z v = v := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (fun z ↦ hpow A z v) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      ((differentiableOn_hpow hA hA1).clm_apply (differentiableOn_const v)) hU
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ ↦ v) {z : ℂ | 0 < z.re} := analyticOnNhd_const
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (1 : ℂ).re
    rw [Complex.one_re]
    exact one_pos
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (fun z ↦ hpow A z v) z = (fun _ : ℂ ↦ v) z := by
    refine tendsto_ofReal_seq.frequently
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ ?_))
    exact hv _ (by positivity)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconn h1 hfreq hz

theorem evo_apply_eq_of_fixed (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {v : K}
    (hv : ∀ t : ℝ, 0 < t → hpow A (t : ℂ) v = v) {z : ℂ} (hz : 0 ≤ z.re) : evo A z v = v := by
  rcases hz.eq_or_lt with h | h
  · rw [evo_of_re_eq_zero h.symm]
    refine tendsto_nhds_unique (tendsto_bdryOp hA hA1 z.im v) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hpow_apply_eq_of_fixed hA hA1 hv (z := ⟨ε, z.im⟩) (Set.mem_Ioi.mp hε)).symm
  · rw [evo_of_pos h]
    exact hpow_apply_eq_of_fixed hA hA1 hv h

/-- The norm of `A^z x` depends on `Re z` only. -/
theorem norm_hpow_apply_eq (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {z : ℂ} (hz : 0 < z.re) (x : K) :
    ‖hpow A z x‖ = ‖hpow A ((z.re : ℝ) : ℂ) x‖ := by
  have h1 := norm_sq_hpow_apply hA hA1 hz x
  have h2 := norm_sq_hpow_apply hA hA1 (z := ((z.re : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hz) x
  rw [Complex.ofReal_re] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)

/-- The real-time evolution preserves the norm of `U(0) x`. -/
theorem norm_bdryOp_apply_eq (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) (t : ℝ) (x : K) :
    ‖bdryOp A t x‖ = ‖bdryOp A 0 x‖ := by
  refine tendsto_nhds_unique (tendsto_bdryOp hA hA1 t x).norm
    ((tendsto_bdryOp hA hA1 0 x).norm.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := Set.mem_Ioi.mp hε
  rw [norm_hpow_apply_eq hA hA1 (z := ⟨ε, 0⟩) hε' x, norm_hpow_apply_eq hA hA1 (z := ⟨ε, t⟩) hε' x]

end FixedAndDecay

section OSApplication

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The complexified Osterwalder–Schrader Hilbert space. -/
abbrev OSHilbertC (D : OSData E) : Type _ := Cx (OSHilbert D)

/-- The complexified vacuum. -/
def osVacuumC (D : OSData E) : OSHilbertC D := Cx.ofReal (osVacuum D)

/-- The complexified OS semigroup. -/
def osSemigroupC (D : OSData E) (t : ℝ) : OSHilbertC D →L[ℂ] OSHilbertC D :=
  Cx.map (osSemigroup D t)

theorem isSymContrSemigroup_os (D : OSData E) : IsSymContrSemigroup (osSemigroupC D) where
  add := fun {s t} hs ht ↦ by
    show Cx.map (osSemigroup D (s + t)) = Cx.map (osSemigroup D s) * Cx.map (osSemigroup D t)
    rw [osSemigroup_add D hs.le ht.le, ← Cx.map_mul]
    rfl
  sa := fun {t} ht ↦ Cx.map_isSelfAdjoint fun x y ↦ osSemigroup_symm D ht.le x y
  norm_le := fun {t} ht ↦ (Cx.norm_map_le _).trans
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
      rw [one_mul]
      exact osSemigroup_norm_le D ht.le ψ)

/-- The generator of the holomorphic semigroup: the complexified `T(1)`. -/
def osGen (D : OSData E) : OSHilbertC D →L[ℂ] OSHilbertC D := osSemigroupC D 1

theorem osGen_nonneg (D : OSData E) : 0 ≤ osGen D := (isSymContrSemigroup_os D).gen_nonneg

theorem osGen_norm_le (D : OSData E) : ‖osGen D‖ ≤ 1 := (isSymContrSemigroup_os D).gen_norm_le

/-- **The OS evolution on the closed right half plane** `{Re z ≥ 0}`: the holomorphic semigroup
`e^{-zH}` for `Re z > 0`, the real-time evolution `e^{-i (Im z) H}` on the imaginary axis. -/
def osEvolve (D : OSData E) (z : ℂ) : OSHilbertC D →L[ℂ] OSHilbertC D := evo (osGen D) z

/-- **The real-time (Minkowski) evolution** `U(t) = e^{-itH}` of the OS Hilbert space. -/
def osRealTime (D : OSData E) (t : ℝ) : OSHilbertC D →L[ℂ] OSHilbertC D := bdryOp (osGen D) t

theorem hpow_osGen_ofReal (D : OSData E) {t : ℝ} (ht : 0 < t) :
    hpow (osGen D) (t : ℂ) = Cx.map (osSemigroup D t) :=
  ((isSymContrSemigroup_os D).eq_hpow ht).symm

/-- **Euclidean times.** On the positive real axis the evolution is the complexified OS
semigroup. -/
theorem osEvolve_ofReal (D : OSData E) {t : ℝ} (ht : 0 < t) :
    osEvolve D (t : ℂ) = Cx.map (osSemigroup D t) := by
  unfold osEvolve
  rw [evo_of_pos (by rw [Complex.ofReal_re]; exact ht)]
  exact hpow_osGen_ofReal D ht

/-- **Holomorphy.** `z ↦ osEvolve D z` is complex differentiable in operator norm on the open
right half plane. -/
theorem differentiableOn_osEvolve (D : OSData E) :
    DifferentiableOn ℂ (osEvolve D) {z : ℂ | 0 < z.re} :=
  differentiableOn_evo (osGen_nonneg D) (osGen_norm_le D)

theorem norm_osEvolve_le (D : OSData E) {z : ℂ} (hz : 0 ≤ z.re) : ‖osEvolve D z‖ ≤ 1 :=
  norm_evo_le (osGen_nonneg D) (osGen_norm_le D) hz

/-- **The semigroup law** on the closed right half plane. -/
theorem osEvolve_add (D : OSData E) {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    osEvolve D (z + w) = osEvolve D z * osEvolve D w :=
  evo_add (osGen_nonneg D) (osGen_norm_le D) hz hw

theorem osEvolve_star (D : OSData E) {z : ℂ} (hz : 0 ≤ z.re) :
    star (osEvolve D z) = osEvolve D (conj z) :=
  evo_star (osGen_nonneg D) (osGen_norm_le D) hz

/-- **Boundary values.** The evolution is strongly continuous on the closed right half plane. -/
theorem continuousOn_osEvolve_apply (D : OSData E) (x : OSHilbertC D) :
    ContinuousOn (fun z ↦ osEvolve D z x) {z : ℂ | 0 ≤ z.re} :=
  fun _ hz ↦ continuousWithinAt_evo_apply (osGen_nonneg D) (osGen_norm_le D) x hz

theorem osEvolve_imag (D : OSData E) (t : ℝ) : osEvolve D ⟨0, t⟩ = osRealTime D t :=
  evo_of_re_eq_zero rfl

/-- The real-time evolution is the strong limit of the holomorphic semigroup. -/
theorem tendsto_osEvolve_osRealTime (D : OSData E) (t : ℝ) (x : OSHilbertC D) :
    Tendsto (fun ε : ℝ ↦ osEvolve D ⟨ε, t⟩ x) (𝓝[>] (0 : ℝ)) (𝓝 (osRealTime D t x)) := by
  refine (tendsto_bdryOp (osGen_nonneg D) (osGen_norm_le D) t x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show hpow (osGen D) ⟨ε, t⟩ x = evo (osGen D) ⟨ε, t⟩ x
  rw [evo_of_pos (z := ⟨ε, t⟩) (Set.mem_Ioi.mp hε)]

/-- **The group law** of the real-time evolution. -/
theorem osRealTime_add (D : OSData E) (s t : ℝ) :
    osRealTime D (s + t) = osRealTime D s * osRealTime D t :=
  (bdryOp_mul (osGen_nonneg D) (osGen_norm_le D) s t).symm

theorem osRealTime_star (D : OSData E) (t : ℝ) : star (osRealTime D t) = osRealTime D (-t) :=
  bdryOp_star (osGen_nonneg D) (osGen_norm_le D) t

theorem norm_osRealTime_le (D : OSData E) (t : ℝ) : ‖osRealTime D t‖ ≤ 1 :=
  norm_bdryOp_le (osGen D) t

/-- The real-time evolution preserves the norm of `U(0) x`. -/
theorem norm_osRealTime_apply (D : OSData E) (t : ℝ) (x : OSHilbertC D) :
    ‖osRealTime D t x‖ = ‖osRealTime D 0 x‖ :=
  norm_bdryOp_apply_eq (osGen_nonneg D) (osGen_norm_le D) t x

theorem continuous_osRealTime_apply (D : OSData E) (x : OSHilbertC D) :
    Continuous fun t : ℝ ↦ osRealTime D t x :=
  continuous_bdryOp_apply (osGen_nonneg D) (osGen_norm_le D) x

/-- **The vacuum is invariant** under the whole evolution. -/
theorem osEvolve_vacuum (D : OSData E) {z : ℂ} (hz : 0 ≤ z.re) :
    osEvolve D z (osVacuumC D) = osVacuumC D := by
  refine evo_apply_eq_of_fixed (osGen_nonneg D) (osGen_norm_le D) (fun t ht ↦ ?_) hz
  rw [hpow_osGen_ofReal D ht]
  show Cx.map (osSemigroup D t) (Cx.ofReal (osVacuum D)) = Cx.ofReal (osVacuum D)
  rw [Cx.map_ofReal, osSemigroup_vacuum D ht.le]

theorem osRealTime_vacuum (D : OSData E) (t : ℝ) : osRealTime D t (osVacuumC D) = osVacuumC D := by
  rw [← osEvolve_imag]
  exact osEvolve_vacuum D (z := ⟨0, t⟩) le_rfl

/-- **The mass gap in complex time.** If the OS semigroup contracts the orthogonal complement of
the vacuum at the rate `Δ`, then the holomorphic semigroup contracts the complex orthogonal
complement of the vacuum at the rate `Δ · Re z`. -/
theorem norm_osEvolve_apply_le_of_gap (D : OSData E) {Δ : ℝ}
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫_ℝ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    {x : OSHilbertC D} (hx : ⟪osVacuumC D, x⟫_ℂ = 0) {z : ℂ} (hz : 0 < z.re) :
    ‖osEvolve D z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ := by
  have hre : ⟪osVacuum D, x.re⟫_ℝ = 0 := by
    have h := congrArg Complex.re hx
    rw [Cx.inner_re, Complex.zero_re] at h
    have h0 : ⟪(osVacuumC D).im, x.im⟫_ℝ = 0 := by
      show ⟪(0 : OSHilbert D), x.im⟫_ℝ = 0
      exact inner_zero_left _
    rw [h0, add_zero] at h
    exact h
  have him : ⟪osVacuum D, x.im⟫_ℝ = 0 := by
    have h := congrArg Complex.im hx
    rw [Cx.inner_im, Complex.zero_im] at h
    have h0 : ⟪(osVacuumC D).im, x.re⟫_ℝ = 0 := by
      show ⟪(0 : OSHilbert D), x.re⟫_ℝ = 0
      exact inner_zero_left _
    rw [h0, sub_zero] at h
    exact h
  have h1 := hgap hz.le x.re hre
  have h2 := hgap hz.le x.im him
  unfold osEvolve
  rw [evo_of_pos hz, norm_hpow_apply_eq (osGen_nonneg D) (osGen_norm_le D) hz,
    hpow_osGen_ofReal D hz]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [Cx.norm_sq, mul_pow, Cx.norm_sq]
  show ‖osSemigroup D z.re x.re‖ ^ 2 + ‖osSemigroup D z.re x.im‖ ^ 2 ≤
    Real.exp (-Δ * z.re) ^ 2 * (‖x.re‖ ^ 2 + ‖x.im‖ ^ 2)
  have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow] at h1' h2'
  linarith

/-! ### The multi-time functions, for every `m` -/

/-- At Euclidean times the complex chain is the tree's `osMultiStepChain`. -/
theorem chain_ofReal (D : OSData E) :
    ∀ (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (t : Fin m → ℝ),
      (∀ j, 0 < t j) → ∀ ψ : OSHilbert D,
      chain (osGen D) m (fun j ↦ Cx.map (A j)) (fun j ↦ ((t j : ℝ) : ℂ)) (Cx.ofReal ψ) =
        Cx.ofReal (MultiPointOSWightman.osMultiStepChain D m A t ψ)
  | 0, A, t, _, ψ => rfl
  | m + 1, A, t, ht, ψ => by
    have ih := chain_ofReal D m (fun j ↦ A j.succ) (fun j ↦ t j.succ) (fun j ↦ ht j.succ) ψ
    have h0 : evo (osGen D) ((t 0 : ℝ) : ℂ) = Cx.map (osSemigroup D (t 0)) :=
      osEvolve_ofReal D (ht 0)
    show evo (osGen D) ((t 0 : ℝ) : ℂ) (Cx.map (A 0) (chain (osGen D) m
      (fun j ↦ Cx.map (A j.succ)) (fun j ↦ ((t j.succ : ℝ) : ℂ)) (Cx.ofReal ψ))) = _
    rw [ih, h0, Cx.map_ofReal, Cx.map_ofReal]
    rfl

/-- **The multi-time function on the tube**:
`⟪φ, E(z_0) A_0 E(z_1) A_1 ⋯ E(z_{m-1}) A_{m-1} ψ⟫` for bounded operators `A_j` of the OS Hilbert
space. -/
def osTube (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (z : Fin m → ℂ) : ℂ :=
  ⟪Cx.ofReal φ, chain (osGen D) m (fun j ↦ Cx.map (A j)) z (Cx.ofReal ψ)⟫_ℂ

/-- **The real-time (Wightman) multi-time function**
`⟪φ, U(t_0) A_0 U(t_1) A_1 ⋯ U(t_{m-1}) A_{m-1} ψ⟫`. -/
def osWightman (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (t : Fin m → ℝ) : ℂ :=
  osTube D m A φ ψ (fun j ↦ (⟨0, t j⟩ : ℂ))

/-- **Euclidean points.** At positive real times the tube function is the Euclidean multi-step
function of the tree. -/
theorem osTube_ofReal (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (t : Fin m → ℝ) (ht : ∀ j, 0 < t j) :
    osTube D m A φ ψ (fun j ↦ ((t j : ℝ) : ℂ)) =
      ((⟪φ, MultiPointOSWightman.osMultiStepChain D m A t ψ⟫_ℝ : ℝ) : ℂ) := by
  unfold osTube
  rw [chain_ofReal D m A t ht ψ, Cx.inner_ofReal]

/-- **Joint holomorphy** on the open tube, for every `m`. -/
theorem differentiableOn_osTube (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) :
    DifferentiableOn ℂ (osTube D m A φ ψ) {z | ∀ j, 0 < (z j).re} :=
  (innerSL ℂ (Cx.ofReal φ)).differentiable.comp_differentiableOn
    (differentiableOn_chain (osGen_nonneg D) (osGen_norm_le D) m (fun j ↦ Cx.map (A j))
      (Cx.ofReal ψ))

/-- **Continuity up to the boundary** of the tube, for every `m`. -/
theorem continuousOn_osTube (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) :
    ContinuousOn (osTube D m A φ ψ) {z | ∀ j, 0 ≤ (z j).re} :=
  (innerSL ℂ (Cx.ofReal φ)).continuous.comp_continuousOn
    (continuousOn_chain (osGen_nonneg D) (osGen_norm_le D) m (fun j ↦ Cx.map (A j))
      (Cx.ofReal ψ))

/-- **The bound** on the closed tube. -/
theorem norm_osTube_le (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) {z : Fin m → ℂ} (hz : ∀ j, 0 ≤ (z j).re) :
    ‖osTube D m A φ ψ z‖ ≤ ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) := by
  have h := norm_chain_le (osGen_nonneg D) (osGen_norm_le D) m (fun j ↦ Cx.map (A j)) z
    (Cx.ofReal ψ) hz
  have hprod : (∏ j, ‖Cx.map (A j)‖) ≤ ∏ j, ‖A j‖ :=
    Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ Cx.norm_map_le (A j))
  rw [Cx.norm_ofReal] at h
  have h' : ‖chain (osGen D) m (fun j ↦ Cx.map (A j)) z (Cx.ofReal ψ)‖ ≤
      (∏ j, ‖A j‖) * ‖ψ‖ :=
    h.trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))
  calc ‖osTube D m A φ ψ z‖
      ≤ ‖Cx.ofReal φ‖ * ‖chain (osGen D) m (fun j ↦ Cx.map (A j)) z (Cx.ofReal ψ)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) := by
        rw [Cx.norm_ofReal]
        exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)

/-- **The Wightman function is the boundary value of the tube function.** -/
theorem tendsto_osTube_osWightman (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) (t : Fin m → ℝ) :
    Tendsto (fun ε : ℝ ↦ osTube D m A φ ψ (fun j ↦ (⟨ε, t j⟩ : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (osWightman D m A φ ψ t)) :=
  ((innerSL ℂ (Cx.ofReal φ)).continuous.tendsto _).comp
    (tendsto_chain_boundary (osGen_nonneg D) (osGen_norm_le D) m (fun j ↦ Cx.map (A j)) t
      (Cx.ofReal ψ))

theorem norm_osWightman_le (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (t : Fin m → ℝ) :
    ‖osWightman D m A φ ψ t‖ ≤ ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) :=
  norm_osTube_le D m A φ ψ (fun _ ↦ le_rfl)

end OSApplication

section BoundedSymmetric

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The powers of a map symmetric for the OS form are symmetric. -/
theorem os_pow_symm (D : OSData E) {L : E →ₗ[ℝ] E}
    (hL : ∀ x x', D.S (L x) x' = D.S x (L x')) :
    ∀ (n : ℕ) (x x' : E), D.S ((L ^ n) x) x' = D.S x ((L ^ n) x')
  | 0, x, x' => by
    rw [pow_zero]
    rfl
  | n + 1, x, x' => by
    have e1 : (L ^ (n + 1)) x = (L ^ n) (L x) := by
      rw [pow_succ]
      rfl
    have e2 : (L ^ (n + 1)) x' = L ((L ^ n) x') := by
      rw [pow_succ']
      rfl
    rw [e1, e2, os_pow_symm D hL n (L x) x', hL]

/-- **The multiple reflection bound.** A linear map that is symmetric for the OS form and whose
moments grow at most geometrically is bounded for the OS norm, with the geometric rate as its
bound and no prefactor. -/
theorem os_symm_bounded (D : OSData E) {L : E →ₗ[ℝ] E}
    (hL : ∀ x x', D.S (L x) x' = D.S x (L x')) {M : ℝ} (hM : 0 ≤ M) (C : E → ℝ)
    (hmom : ∀ (x : E) (n : ℕ), D.S ((L ^ n) x) ((L ^ n) x) ≤ M ^ (2 * n) * C x) (x : E) :
    D.S (L x) (L x) ≤ M ^ 2 * D.S x x := by
  have hstep : ∀ n : ℕ, (D.S ((L ^ n) x) ((L ^ n) x)) ^ 2 ≤
      D.S x x * D.S ((L ^ (2 * n)) x) ((L ^ (2 * n)) x) := by
    intro n
    have h1 : D.S ((L ^ n) x) ((L ^ n) x) = D.S x ((L ^ (2 * n)) x) := by
      rw [os_pow_symm D hL n x ((L ^ n) x), two_mul, pow_add]
      rfl
    rw [h1]
    exact os_cauchy_schwarz D x ((L ^ (2 * n)) x)
  have hdy : ∀ r : ℕ, (D.S (L x) (L x)) ^ (2 ^ r) ≤
      (D.S x x) ^ (2 ^ r - 1) * D.S ((L ^ (2 ^ r)) x) ((L ^ (2 ^ r)) x) := by
    intro r
    induction r with
    | zero =>
      have h0 : (L ^ (2 ^ 0)) x = L x := by
        rw [pow_zero, pow_one]
      rw [h0]
      simp
    | succ r ih =>
      have h2 := hstep (2 ^ r)
      have hpow : 2 * 2 ^ r = 2 ^ (r + 1) := by
        rw [pow_succ]
        ring
      rw [hpow] at h2
      have hnn : 0 ≤ (D.S (L x) (L x)) ^ (2 ^ r) := pow_nonneg (D.S_nonneg _) _
      have hsq := pow_le_pow_left₀ hnn ih 2
      have hexp : (2 ^ r - 1) + (2 ^ r - 1) + 1 = 2 ^ (r + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      calc (D.S (L x) (L x)) ^ (2 ^ (r + 1))
          = ((D.S (L x) (L x)) ^ (2 ^ r)) ^ 2 := by
            rw [← pow_mul, pow_succ]
        _ ≤ ((D.S x x) ^ (2 ^ r - 1) * D.S ((L ^ (2 ^ r)) x) ((L ^ (2 ^ r)) x)) ^ 2 := hsq
        _ = ((D.S x x) ^ (2 ^ r - 1)) ^ 2 *
              (D.S ((L ^ (2 ^ r)) x) ((L ^ (2 ^ r)) x)) ^ 2 := mul_pow _ _ _
        _ ≤ ((D.S x x) ^ (2 ^ r - 1)) ^ 2 *
              (D.S x x * D.S ((L ^ (2 ^ (r + 1))) x) ((L ^ (2 ^ (r + 1))) x)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (D.S x x) ^ ((2 ^ r - 1) + (2 ^ r - 1) + 1) *
              D.S ((L ^ (2 ^ (r + 1))) x) ((L ^ (2 ^ (r + 1))) x) := by
            rw [sq, ← pow_add, ← mul_assoc, ← pow_succ]
        _ = (D.S x x) ^ (2 ^ (r + 1) - 1) *
              D.S ((L ^ (2 ^ (r + 1))) x) ((L ^ (2 ^ (r + 1))) x) := by
            rw [hexp]
  rcases eq_or_lt_of_le (D.S_nonneg x) with hx0 | hxpos
  · have h0 : D.S (L x) (L x) = 0 := by
      rw [hL]
      exact os_null_left D hx0.symm _
    rw [h0, ← hx0, mul_zero]
  · rcases eq_or_lt_of_le hM with hM0 | hMpos
    · have h1 := hmom x 1
      have hL1 : (L ^ 1) x = L x := by
        rw [pow_one]
      rw [hL1, ← hM0] at h1
      have h1' : D.S (L x) (L x) ≤ 0 := by
        simpa using h1
      have h0 : D.S (L x) (L x) = 0 := le_antisymm h1' (D.S_nonneg _)
      rw [h0]
      exact mul_nonneg (sq_nonneg M) (D.S_nonneg x)
    · have hBpos : 0 < M ^ 2 * D.S x x := mul_pos (pow_pos hMpos 2) hxpos
      have hC'nn : 0 ≤ max 0 (C x / D.S x x) := le_max_left _ _
      refine le_of_pow_two_pow_le_mul (C := max 0 (C x / D.S x x)) (D.S_nonneg _) hBpos hC'nn
        fun r ↦ ?_
      have h1 := hdy r
      have h2 := hmom x (2 ^ r)
      have hK : C x ≤ D.S x x * max 0 (C x / D.S x x) := by
        have hle : C x / D.S x x ≤ max 0 (C x / D.S x x) := le_max_right _ _
        have := (div_le_iff₀ hxpos).mp hle
        linarith
      have hs1 : (D.S x x) ^ (2 ^ r - 1) * D.S x x = (D.S x x) ^ (2 ^ r) := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      have hMnn : 0 ≤ M ^ (2 * 2 ^ r) := pow_nonneg hM _
      calc (D.S (L x) (L x)) ^ (2 ^ r)
          ≤ (D.S x x) ^ (2 ^ r - 1) * D.S ((L ^ (2 ^ r)) x) ((L ^ (2 ^ r)) x) := h1
        _ ≤ (D.S x x) ^ (2 ^ r - 1) * (M ^ (2 * 2 ^ r) * C x) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hxpos.le _)
        _ ≤ (D.S x x) ^ (2 ^ r - 1) * (M ^ (2 * 2 ^ r) * (D.S x x * max 0 (C x / D.S x x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hMnn)
              (pow_nonneg hxpos.le _)
        _ = (M ^ 2 * D.S x x) ^ (2 ^ r) * max 0 (C x / D.S x x) := by
            rw [mul_pow, ← pow_mul, ← hs1]
            ring

/-- The operator on the OS pre-Hilbert quotient induced by a bounded symmetric map. -/
def osOpQuot (D : OSData E) (L : E →ₗ[ℝ] E) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, D.S (L x) (L x) ≤ M ^ 2 * D.S x x) : OSQuot D →L[ℝ] OSQuot D :=
  LinearMap.mkContinuous
    (Submodule.mapQ (osNullSubmodule D) (osNullSubmodule D) L (by
      intro x hx
      change D.S (L x) (L x) = 0
      change D.S x x = 0 at hx
      have h := hb x
      rw [hx, mul_zero] at h
      exact le_antisymm h (D.S_nonneg _)))
    M
    (fun q ↦ by
      refine Quotient.inductionOn' q fun x ↦ ?_
      change ‖(Submodule.Quotient.mk (L x) : OSQuot D)‖ ≤
        M * ‖(Submodule.Quotient.mk x : OSQuot D)‖
      have hsq : ‖(Submodule.Quotient.mk (L x) : OSQuot D)‖ ^ 2 ≤
          (M * ‖(Submodule.Quotient.mk x : OSQuot D)‖) ^ 2 := by
        rw [mul_pow, osQuot_norm_sq_mk, osQuot_norm_sq_mk]
        exact hb x
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
        two_ne_zero).mp hsq)

/-- **The bounded operator on the OS Hilbert space** induced by a bounded symmetric map. -/
def osOp (D : OSData E) (L : E →ₗ[ℝ] E) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, D.S (L x) (L x) ≤ M ^ 2 * D.S x x) : OSHilbert D →L[ℝ] OSHilbert D :=
  (osOpQuot D L M hM hb).completion

theorem osOp_embed (D : OSData E) (L : E →ₗ[ℝ] E) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, D.S (L x) (L x) ≤ M ^ 2 * D.S x x) (x : E) :
    osOp D L M hM hb (osEmbed D x) = osEmbed D (L x) := by
  simp only [osOp, osEmbed, Function.comp_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
    UniformSpace.Completion.coe_toComplL, ContinuousLinearMap.completion_apply_coe]
  rfl

theorem norm_osOp_apply_le (D : OSData E) (L : E →ₗ[ℝ] E) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, D.S (L x) (L x) ≤ M ^ 2 * D.S x x) (ψ : OSHilbert D) :
    ‖osOp D L M hM hb ψ‖ ≤ M * ‖ψ‖ := by
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change ‖osOp D L M hM hb (osEmbed D x)‖ ≤ M * ‖osEmbed D x‖
    rw [osOp_embed]
    have hsq : ‖osEmbed D (L x)‖ ^ 2 ≤ (M * ‖osEmbed D x‖) ^ 2 := by
      rw [mul_pow, osEmbed_norm_sq, osEmbed_norm_sq]
      exact hb x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
      two_ne_zero).mp hsq

theorem norm_osOp_le (D : OSData E) (L : E →ₗ[ℝ] E) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, D.S (L x) (L x) ≤ M ^ 2 * D.S x x) : ‖osOp D L M hM hb‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (norm_osOp_apply_le D L M hM hb)

end BoundedSymmetric

section TimeZeroFields

variable (𝔇 : EuclideanDatum)

/-- **A bounded time-zero observable** of a Euclidean datum: an observable of positive time that
the reflection fixes, bounded by `M` in the state (`ev (a² (M² - y²)) ≥ 0` for every `a`). -/
structure IsTimeZeroBounded (y : 𝔇.Obs) (M : ℝ) : Prop where
  mem_pos : y ∈ 𝔇.Pos
  refl_eq : 𝔇.refl y = y
  nonneg : 0 ≤ M
  bound : ∀ a : 𝔇.Obs, 𝔇.ev (a * a * (y * y)) ≤ M ^ 2 * 𝔇.ev (a * a)

/-- The unit is a bounded time-zero observable. -/
theorem isTimeZeroBounded_one : IsTimeZeroBounded 𝔇 (1 : 𝔇.Obs) 1 where
  mem_pos := 𝔇.Pos.one_mem
  refl_eq := map_one 𝔇.refl
  nonneg := zero_le_one
  bound := fun a ↦ by
    rw [mul_one, mul_one, one_pow, one_mul]

/-- Multiplication by an observable of positive time, on the observables of positive time. -/
def mulPos (y : 𝔇.Obs) (hy : y ∈ 𝔇.Pos) : 𝔇.Pos →ₗ[ℝ] 𝔇.Pos where
  toFun x := ⟨y * (x : 𝔇.Obs), 𝔇.Pos.mul_mem hy x.2⟩
  map_add' x x' := Subtype.ext (by
    show y * ((x : 𝔇.Obs) + (x' : 𝔇.Obs)) = y * (x : 𝔇.Obs) + y * (x' : 𝔇.Obs)
    rw [mul_add])
  map_smul' c x := Subtype.ext (by
    show y * (c • (x : 𝔇.Obs)) = c • (y * (x : 𝔇.Obs))
    rw [mul_smul_comm])

theorem mulPos_coe (y : 𝔇.Obs) (hy : y ∈ 𝔇.Pos) (x : 𝔇.Pos) :
    ((mulPos 𝔇 y hy x : 𝔇.Pos) : 𝔇.Obs) = y * (x : 𝔇.Obs) := rfl

theorem mulPos_pow_coe (y : 𝔇.Obs) (hy : y ∈ 𝔇.Pos) :
    ∀ (n : ℕ) (x : 𝔇.Pos), ((((mulPos 𝔇 y hy) ^ n) x : 𝔇.Pos) : 𝔇.Obs) = y ^ n * (x : 𝔇.Obs)
  | 0, x => by
    rw [pow_zero, pow_zero, one_mul]
    rfl
  | n + 1, x => by
    have e1 : ((mulPos 𝔇 y hy) ^ (n + 1)) x = ((mulPos 𝔇 y hy) ^ n) (mulPos 𝔇 y hy x) := by
      rw [pow_succ]
      rfl
    rw [e1, mulPos_pow_coe y hy n (mulPos 𝔇 y hy x), mulPos_coe, pow_succ]
    ring

theorem rpForm_mulPos_symm {y : 𝔇.Obs} (hy : y ∈ 𝔇.Pos) (hr : 𝔇.refl y = y) (x x' : 𝔇.Pos) :
    𝔇.toOSData.S (mulPos 𝔇 y hy x) x' = 𝔇.toOSData.S x (mulPos 𝔇 y hy x') := by
  show 𝔇.ev (𝔇.refl (y * (x : 𝔇.Obs)) * (x' : 𝔇.Obs)) =
    𝔇.ev (𝔇.refl (x : 𝔇.Obs) * (y * (x' : 𝔇.Obs)))
  rw [map_mul 𝔇.refl, hr]
  congr 1
  ring

theorem ev_sq_mul_pow_le {y : 𝔇.Obs} {M : ℝ}
    (hb : ∀ a : 𝔇.Obs, 𝔇.ev (a * a * (y * y)) ≤ M ^ 2 * 𝔇.ev (a * a)) (a : 𝔇.Obs) :
    ∀ n : ℕ, 𝔇.ev (a * a * (y ^ n * y ^ n)) ≤ M ^ (2 * n) * 𝔇.ev (a * a)
  | 0 => by
    simp
  | n + 1 => by
    have ih := ev_sq_mul_pow_le hb a n
    have h1 := hb (a * y ^ n)
    have e1 : a * a * (y ^ (n + 1) * y ^ (n + 1)) = (a * y ^ n) * (a * y ^ n) * (y * y) := by
      ring
    have e2 : 𝔇.ev ((a * y ^ n) * (a * y ^ n)) = 𝔇.ev (a * a * (y ^ n * y ^ n)) := by
      congr 1
      ring
    rw [e1]
    calc 𝔇.ev (a * y ^ n * (a * y ^ n) * (y * y))
        ≤ M ^ 2 * 𝔇.ev (a * y ^ n * (a * y ^ n)) := h1
      _ = M ^ 2 * 𝔇.ev (a * a * (y ^ n * y ^ n)) := by rw [e2]
      _ ≤ M ^ 2 * (M ^ (2 * n) * 𝔇.ev (a * a)) := mul_le_mul_of_nonneg_left ih (sq_nonneg M)
      _ = M ^ (2 * (n + 1)) * 𝔇.ev (a * a) := by ring

theorem rpForm_mulPos_pow_le {y : 𝔇.Obs} {M : ℝ} (h : IsTimeZeroBounded 𝔇 y M) (x : 𝔇.Pos)
    (n : ℕ) :
    𝔇.toOSData.S (((mulPos 𝔇 y h.mem_pos) ^ n) x) (((mulPos 𝔇 y h.mem_pos) ^ n) x) ≤
      M ^ (2 * n) * 𝔇.ev ((x : 𝔇.Obs) * (x : 𝔇.Obs)) := by
  show 𝔇.ev (𝔇.refl ((((mulPos 𝔇 y h.mem_pos) ^ n) x : 𝔇.Pos) : 𝔇.Obs) *
    ((((mulPos 𝔇 y h.mem_pos) ^ n) x : 𝔇.Pos) : 𝔇.Obs)) ≤ _
  rw [mulPos_pow_coe, map_mul 𝔇.refl, map_pow 𝔇.refl, h.refl_eq]
  have hbc : y ^ n * 𝔇.refl (x : 𝔇.Obs) * (y ^ n * (x : 𝔇.Obs)) =
      (𝔇.refl (x : 𝔇.Obs) * y ^ n) * ((x : 𝔇.Obs) * y ^ n) := by
    ring
  have hsq := 𝔇.ev_sq_nonneg (𝔇.refl (x : 𝔇.Obs) * y ^ n - (x : 𝔇.Obs) * y ^ n)
  have hexp : (𝔇.refl (x : 𝔇.Obs) * y ^ n - (x : 𝔇.Obs) * y ^ n) *
      (𝔇.refl (x : 𝔇.Obs) * y ^ n - (x : 𝔇.Obs) * y ^ n) =
      𝔇.refl (x : 𝔇.Obs) * 𝔇.refl (x : 𝔇.Obs) * (y ^ n * y ^ n) -
        ((𝔇.refl (x : 𝔇.Obs) * y ^ n) * ((x : 𝔇.Obs) * y ^ n) +
          (𝔇.refl (x : 𝔇.Obs) * y ^ n) * ((x : 𝔇.Obs) * y ^ n)) +
        (x : 𝔇.Obs) * (x : 𝔇.Obs) * (y ^ n * y ^ n) := by
    ring
  rw [hexp, map_add, map_sub, map_add] at hsq
  have hb2 := ev_sq_mul_pow_le 𝔇 h.bound (𝔇.refl (x : 𝔇.Obs)) n
  have e' : 𝔇.ev (𝔇.refl (x : 𝔇.Obs) * 𝔇.refl (x : 𝔇.Obs)) =
      𝔇.ev ((x : 𝔇.Obs) * (x : 𝔇.Obs)) := by
    rw [← map_mul 𝔇.refl, 𝔇.ev_refl]
  rw [e'] at hb2
  have hc2 := ev_sq_mul_pow_le 𝔇 h.bound (x : 𝔇.Obs) n
  rw [hbc]
  linarith

/-- **The field operator of a bounded time-zero observable** on the OS Hilbert space: bounded by
`M`, acting on the classes of the observables of positive time by multiplication. -/
def tzOp {y : 𝔇.Obs} {M : ℝ} (h : IsTimeZeroBounded 𝔇 y M) :
    OSHilbert 𝔇.toOSData →L[ℝ] OSHilbert 𝔇.toOSData :=
  osOp 𝔇.toOSData (mulPos 𝔇 y h.mem_pos) M h.nonneg
    (os_symm_bounded 𝔇.toOSData (rpForm_mulPos_symm 𝔇 h.mem_pos h.refl_eq) h.nonneg
      (fun x ↦ 𝔇.ev ((x : 𝔇.Obs) * (x : 𝔇.Obs))) (fun x n ↦ rpForm_mulPos_pow_le 𝔇 h x n))

theorem tzOp_embed {y : 𝔇.Obs} {M : ℝ} (h : IsTimeZeroBounded 𝔇 y M) (x : 𝔇.Pos) :
    tzOp 𝔇 h (osEmbed 𝔇.toOSData x) = osEmbed 𝔇.toOSData (mulPos 𝔇 y h.mem_pos x) :=
  osOp_embed _ _ _ _ _ x

theorem norm_tzOp_le {y : 𝔇.Obs} {M : ℝ} (h : IsTimeZeroBounded 𝔇 y M) : ‖tzOp 𝔇 h‖ ≤ M :=
  norm_osOp_le _ _ _ _ _

/-- The nested observable of positive time
`τ_{t_0}(y_0 · τ_{t_1}(y_1 ⋯ τ_{t_{m-1}}(y_{m-1} · x)))`. -/
def nestPos : ∀ (m : ℕ) (y : Fin m → 𝔇.Obs), (∀ j, y j ∈ 𝔇.Pos) → (Fin m → ℝ) → 𝔇.Pos → 𝔇.Pos
  | 0, _, _, _, x => x
  | m + 1, y, hy, t, x =>
      𝔇.posShift (t 0) (mulPos 𝔇 (y 0) (hy 0)
        (nestPos m (fun j ↦ y j.succ) (fun j ↦ hy j.succ) (fun j ↦ t j.succ) x))

theorem nestPos_succ_coe (m : ℕ) (y : Fin (m + 1) → 𝔇.Obs) (hy : ∀ j, y j ∈ 𝔇.Pos)
    (t : Fin (m + 1) → ℝ) (ht : 0 ≤ t 0) (x : 𝔇.Pos) :
    ((nestPos 𝔇 (m + 1) y hy t x : 𝔇.Pos) : 𝔇.Obs) =
      𝔇.trans (t 0) (y 0 * ((nestPos 𝔇 m (fun j ↦ y j.succ) (fun j ↦ hy j.succ)
        (fun j ↦ t j.succ) x : 𝔇.Pos) : 𝔇.Obs)) :=
  𝔇.posShift_coe ht _

/-- **The Feynman–Kac formula.** The tree's multi-step chain of the field operators of bounded
time-zero observables, on the class of an observable of positive time, is the class of the
nested observable. -/
theorem osMultiStepChain_tz :
    ∀ (m : ℕ) (y : Fin m → 𝔇.Obs) (M : Fin m → ℝ) (h : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j))
      (t : Fin m → ℝ), (∀ j, 0 ≤ t j) → ∀ x : 𝔇.Pos,
      MultiPointOSWightman.osMultiStepChain 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (h j)) t
          (osEmbed 𝔇.toOSData x) =
        osEmbed 𝔇.toOSData (nestPos 𝔇 m y (fun j ↦ (h j).mem_pos) t x)
  | 0, y, M, h, t, _, x => rfl
  | m + 1, y, M, h, t, ht, x => by
    have ih := osMultiStepChain_tz m (fun j ↦ y j.succ) (fun j ↦ M j.succ) (fun j ↦ h j.succ)
      (fun j ↦ t j.succ) (fun j ↦ ht j.succ) x
    show osSemigroup 𝔇.toOSData (t 0) (tzOp 𝔇 (h 0)
      (MultiPointOSWightman.osMultiStepChain 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (h j.succ))
        (fun j ↦ t j.succ) (osEmbed 𝔇.toOSData x))) = _
    rw [ih, tzOp_embed, osSemigroup_embed 𝔇.toOSData (ht 0)]
    rfl

/-- **The Schwinger functions of bounded time-zero fields, for every `m`**, are inner products
of the tree's multi-step chain. -/
theorem ev_nestPos_eq_inner (m : ℕ) (y : Fin m → 𝔇.Obs) (M : Fin m → ℝ)
    (h : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j)
    (x x' : 𝔇.Pos) :
    𝔇.ev (𝔇.refl (x' : 𝔇.Obs) *
        ((nestPos 𝔇 m y (fun j ↦ (h j).mem_pos) t x : 𝔇.Pos) : 𝔇.Obs)) =
      ⟪osEmbed 𝔇.toOSData x', MultiPointOSWightman.osMultiStepChain 𝔇.toOSData m
        (fun j ↦ tzOp 𝔇 (h j)) t (osEmbed 𝔇.toOSData x)⟫_ℝ := by
  rw [osMultiStepChain_tz 𝔇 m y M h t ht x, osEmbed_inner]
  rfl

/-- **The Schwinger functions of bounded time-zero fields are the Euclidean points of the tube
function, for every `m`.** With `tendsto_osTube_osWightman`, `differentiableOn_osTube`,
`continuousOn_osTube` and `norm_osTube_le`: every such Schwinger function is the restriction to
positive real times of a function holomorphic on the open tube and continuous on its closure,
whose values on the imaginary axes are the real-time functions `osWightman`. -/
theorem schwinger_tz_eq_osTube (m : ℕ) (y : Fin m → 𝔇.Obs) (M : Fin m → ℝ)
    (h : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) (t : Fin m → ℝ) (ht : ∀ j, 0 < t j)
    (x x' : 𝔇.Pos) :
    ((𝔇.ev (𝔇.refl (x' : 𝔇.Obs) *
        ((nestPos 𝔇 m y (fun j ↦ (h j).mem_pos) t x : 𝔇.Pos) : 𝔇.Obs)) : ℝ) : ℂ) =
      osTube 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (h j)) (osEmbed 𝔇.toOSData x')
        (osEmbed 𝔇.toOSData x) (fun j ↦ ((t j : ℝ) : ℂ)) := by
  rw [osTube_ofReal 𝔇.toOSData m _ _ _ t ht,
    ev_nestPos_eq_inner 𝔇 m y M h t (fun j ↦ (ht j).le) x x']

end TimeZeroFields

section Unitarity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem tendsto_zero_of_sq_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : Tendsto (fun a ↦ f a ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have h1 : Tendsto (fun a ↦ Real.sqrt (f a ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  exact h1.congr fun a ↦ Real.sqrt_sq (hf a)

theorem lipschitz_osSemigroup (D : OSData E) (ε : ℝ) : LipschitzWith 1 (osSemigroup D ε) := by
  refine LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  by_cases h : 0 ≤ ε
  · exact osSemigroup_norm_le D h _
  · have hid : osSemigroup D ε = ContinuousLinearMap.id ℝ (OSHilbert D) := by
      unfold osSemigroup
      rw [dite_eq_right h]
    rw [hid]
    exact le_rfl

/-- If the two-point functions are continuous at time zero, the OS semigroup is strongly
continuous at zero. -/
theorem tendsto_osSemigroup_zero (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    (ψ : OSHilbert D) :
    Tendsto (fun ε : ℝ ↦ osSemigroup D ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 ψ) := by
  have heq : Equicontinuous (fun (ε : ℝ) (ψ : OSHilbert D) ↦ osSemigroup D ε ψ) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun ε ↦ lipschitz_osSemigroup D ε)).equicontinuous
  have hclosed : IsClosed {ψ : OSHilbert D |
      Tendsto (fun ε : ℝ ↦ osSemigroup D ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 ψ)} :=
    heq.isClosed_setOfPred_tendsto continuous_id
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change Tendsto (fun ε : ℝ ↦ osSemigroup D ε (osEmbed D x)) (𝓝[>] (0 : ℝ))
      (𝓝 (osEmbed D x))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_sq_tendsto_zero (fun ε ↦ norm_nonneg _) ?_
    have hg : Tendsto (fun ε : ℝ ↦ 2 * (D.S x x - D.S x (D.shift ε x))) (𝓝[>] (0 : ℝ))
        (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ D.S x x - D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ))
          (𝓝 (D.S x x - D.S x x)) := tendsto_const_nhds.sub (hcont x)
      have h2 := h1.const_mul 2
      rw [sub_self, mul_zero] at h2
      exact h2
    refine squeeze_zero' (Filter.Eventually.of_forall fun ε ↦ sq_nonneg _) ?_ hg
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 ≤ ε := le_of_lt (Set.mem_Ioi.mp hε)
    rw [osSemigroup_embed D hε0, ← map_sub, osEmbed_norm_sq]
    have hc := os_shift_contraction D hε0 x
    have hsym := D.S_symm (D.shift ε x) x
    simp only [map_sub, LinearMap.sub_apply]
    linarith

theorem tendsto_cx_map_osSemigroup_zero (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    (x : OSHilbertC D) :
    Tendsto (fun ε : ℝ ↦ Cx.map (osSemigroup D ε) x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_osSemigroup_zero D hcont x.re)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_osSemigroup_zero D hcont x.im)
  have hsum : Tendsto (fun ε : ℝ ↦ ‖osSemigroup D ε x.re - x.re‖ +
      ‖osSemigroup D ε x.im - x.im‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  refine squeeze_zero (fun ε ↦ norm_nonneg _) (fun ε ↦ ?_) hsum
  exact Cx.norm_le_re_add_im (Cx.map (osSemigroup D ε) x - x)

/-- **Unitarity.** If the two-point functions are continuous at time zero, then `U(0) = 1`. -/
theorem osRealTime_zero (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x))) :
    osRealTime D 0 = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  show bdryOp (osGen D) 0 x = x
  refine tendsto_nhds_unique (tendsto_bdryOp (osGen_nonneg D) (osGen_norm_le D) 0 x)
    ((tendsto_cx_map_osSemigroup_zero D hcont x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := hpow_osGen_ofReal D (Set.mem_Ioi.mp hε)
  show Cx.map (osSemigroup D ε) x = hpow (osGen D) ((ε : ℝ) : ℂ) x
  rw [h]

/-- **The real-time evolution is a unitary group** when the two-point functions are continuous
at time zero. -/
theorem osRealTime_unitary (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    (t : ℝ) :
    star (osRealTime D t) * osRealTime D t = 1 ∧ osRealTime D t * star (osRealTime D t) = 1 := by
  rw [osRealTime_star]
  constructor
  · rw [← osRealTime_add, neg_add_cancel, osRealTime_zero D hcont]
  · rw [← osRealTime_add, add_neg_cancel, osRealTime_zero D hcont]

/-- The same for a Euclidean datum, with the continuity read on its expectation. -/
theorem osRealTime_zero_of_datum (𝔇 : EuclideanDatum)
    (hcont : ∀ x ∈ 𝔇.Pos, Tendsto (fun ε : ℝ ↦ 𝔇.ev (𝔇.refl x * 𝔇.trans ε x)) (𝓝[>] (0 : ℝ))
      (𝓝 (𝔇.ev (𝔇.refl x * x)))) :
    osRealTime 𝔇.toOSData 0 = 1 := by
  refine osRealTime_zero 𝔇.toOSData fun x ↦ ?_
  refine (hcont x x.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show 𝔇.ev (𝔇.refl (x : 𝔇.Obs) * 𝔇.trans ε (x : 𝔇.Obs)) =
    𝔇.ev (𝔇.refl (x : 𝔇.Obs) * ((𝔇.posShift ε x : 𝔇.Pos) : 𝔇.Obs))
  rw [𝔇.posShift_coe (le_of_lt (Set.mem_Ioi.mp hε))]

end Unitarity

section DatumGap

/-- **The mass gap of a Euclidean datum, in complex time.** The gap `Δ` of `𝔇.HasMassGap Δ`
is the rate at which the holomorphic semigroup contracts the complex orthogonal complement of
the vacuum. -/
theorem norm_osEvolve_apply_le_of_hasMassGap (𝔇 : EuclideanDatum) {Δ : ℝ} (h : 𝔇.HasMassGap Δ)
    {x : OSHilbertC 𝔇.toOSData} (hx : ⟪osVacuumC 𝔇.toOSData, x⟫_ℂ = 0) {z : ℂ}
    (hz : 0 < z.re) :
    ‖osEvolve 𝔇.toOSData z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ :=
  norm_osEvolve_apply_le_of_gap 𝔇.toOSData (fun {t} ht ψ hψ ↦ (h.2.1 ht ψ hψ).1) hx hz

end DatumGap

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.Cx.map_isSelfAdjoint
#print axioms Aperanton.OSRealTime.Cx.norm_ofReal
#print axioms Aperanton.OSRealTime.Cx.inner_ofReal
#print axioms Aperanton.OSRealTime.hasDerivAt_hpow
#print axioms Aperanton.OSRealTime.hpow_add
#print axioms Aperanton.OSRealTime.hpow_star
#print axioms Aperanton.OSRealTime.norm_hpow_le
#print axioms Aperanton.OSRealTime.IsSymContrSemigroup.eq_hpow
#print axioms Aperanton.OSRealTime.tendsto_bdryOp
#print axioms Aperanton.OSRealTime.exists_modulus
#print axioms Aperanton.OSRealTime.bdryOp_mul
#print axioms Aperanton.OSRealTime.bdryOp_star
#print axioms Aperanton.OSRealTime.continuous_bdryOp_apply
#print axioms Aperanton.OSRealTime.evo_add
#print axioms Aperanton.OSRealTime.evo_star
#print axioms Aperanton.OSRealTime.continuousOn_evo_apply₂
#print axioms Aperanton.OSRealTime.norm_chain_le
#print axioms Aperanton.OSRealTime.continuousOn_chain
#print axioms Aperanton.OSRealTime.differentiableOn_chain
#print axioms Aperanton.OSRealTime.tendsto_chain_boundary
#print axioms Aperanton.OSRealTime.evo_apply_eq_of_fixed
#print axioms Aperanton.OSRealTime.norm_bdryOp_apply_eq
#print axioms Aperanton.OSRealTime.osEvolve_ofReal
#print axioms Aperanton.OSRealTime.differentiableOn_osEvolve
#print axioms Aperanton.OSRealTime.norm_osEvolve_le
#print axioms Aperanton.OSRealTime.osEvolve_add
#print axioms Aperanton.OSRealTime.osEvolve_star
#print axioms Aperanton.OSRealTime.continuousOn_osEvolve_apply
#print axioms Aperanton.OSRealTime.osEvolve_imag
#print axioms Aperanton.OSRealTime.tendsto_osEvolve_osRealTime
#print axioms Aperanton.OSRealTime.osRealTime_add
#print axioms Aperanton.OSRealTime.osRealTime_star
#print axioms Aperanton.OSRealTime.norm_osRealTime_le
#print axioms Aperanton.OSRealTime.norm_osRealTime_apply
#print axioms Aperanton.OSRealTime.continuous_osRealTime_apply
#print axioms Aperanton.OSRealTime.osEvolve_vacuum
#print axioms Aperanton.OSRealTime.osRealTime_vacuum
#print axioms Aperanton.OSRealTime.norm_osEvolve_apply_le_of_gap
#print axioms Aperanton.OSRealTime.norm_osEvolve_apply_le_of_hasMassGap
#print axioms Aperanton.OSRealTime.chain_ofReal
#print axioms Aperanton.OSRealTime.osTube_ofReal
#print axioms Aperanton.OSRealTime.differentiableOn_osTube
#print axioms Aperanton.OSRealTime.continuousOn_osTube
#print axioms Aperanton.OSRealTime.norm_osTube_le
#print axioms Aperanton.OSRealTime.tendsto_osTube_osWightman
#print axioms Aperanton.OSRealTime.norm_osWightman_le
#print axioms Aperanton.OSRealTime.os_symm_bounded
#print axioms Aperanton.OSRealTime.norm_osOp_le
#print axioms Aperanton.OSRealTime.osOp_embed
#print axioms Aperanton.OSRealTime.isTimeZeroBounded_one
#print axioms Aperanton.OSRealTime.tzOp_embed
#print axioms Aperanton.OSRealTime.norm_tzOp_le
#print axioms Aperanton.OSRealTime.osMultiStepChain_tz
#print axioms Aperanton.OSRealTime.ev_nestPos_eq_inner
#print axioms Aperanton.OSRealTime.schwinger_tz_eq_osTube
#print axioms Aperanton.OSRealTime.tendsto_osSemigroup_zero
#print axioms Aperanton.OSRealTime.osRealTime_zero
#print axioms Aperanton.OSRealTime.osRealTime_unitary
#print axioms Aperanton.OSRealTime.osRealTime_zero_of_datum
