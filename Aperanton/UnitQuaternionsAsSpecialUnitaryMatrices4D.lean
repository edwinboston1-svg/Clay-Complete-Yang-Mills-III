import Aperanton.NormalizedHaarProbabilityOnLinks4D
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix

/-!
# The fundamental two-dimensional representation of the links

The unit quaternions represent the whole special unitary group in dimension
two, with its usual group law and topology. The scalar observable used in
the strip calculation is the trace of this representation.
-/

set_option autoImplicit false

namespace WilsonStrip.Link
open Matrix

def matrix (x : Link) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x.a,x.b⟩, ⟨x.c,x.d⟩; ⟨-x.c,x.d⟩, ⟨x.a,-x.b⟩]

theorem matrix_trace (x : Link) : (matrix x).trace = (tr x : ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace_fin_two, matrix, tr]; ring

theorem matrix_det (x : Link) : (matrix x).det = 1 := by
  apply Complex.ext <;> simp [Matrix.det_fin_two, matrix]
  · linarith only [x.unit]
  · ring

theorem matrix_mul (x y : Link) : matrix (x*y) = matrix x * matrix y := by
  ext r c; fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [matrix, Matrix.mul_apply, Fin.sum_univ_two, mul_a, mul_b, mul_c, mul_d] <;> ring

theorem matrix_one : matrix 1 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> apply Complex.ext <;> simp [matrix, one_def]

theorem matrix_inv (x : Link) : matrix x⁻¹ = star (matrix x) := by
  ext r c; fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [matrix, inv_def]

theorem matrix_mem (x : Link) : matrix x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, ← matrix_inv, ← matrix_mul,
    mul_inv_cancel, matrix_one]
  exact ⟨rfl, matrix_det x⟩

theorem matrix_injective : Function.Injective matrix := by
  intro x y h
  have h0 : (⟨x.a,x.b⟩ : ℂ) = ⟨y.a,y.b⟩ := congrArg (fun A => A 0 0) h
  have h1 : (⟨x.c,x.d⟩ : ℂ) = ⟨y.c,y.d⟩ := congrArg (fun A => A 0 1) h
  exact Link.ext (congrArg Complex.re h0) (congrArg Complex.im h0)
    (congrArg Complex.re h1) (congrArg Complex.im h1)

theorem matrix_onto (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hm : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : ∃ x, matrix x = M := by
  obtain ⟨hu,hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hm
  have ae : M.adjugate = star M := by
    apply left_inv_eq_right_inv _ (Matrix.mem_unitaryGroup_iff.mp hu)
    rw [Matrix.adjugate_mul, hd, one_smul]
  have h11 : M 1 1 = star (M 0 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using
      congrArg (fun A => A 0 0) ae
  have h10 : M 1 0 = -star (M 0 1) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using
      congrArg (fun A => -(A 1 0)) ae
  have hunit : (M 0 0).re^2 + (M 0 0).im^2 + (M 0 1).re^2 + (M 0 1).im^2 = 1 := by
    rw [Matrix.det_fin_two, h11, h10] at hd
    have h := congrArg Complex.re hd
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re] at h
    linarith only [h]
  refine ⟨⟨(M 0 0).re,(M 0 0).im,(M 0 1).re,(M 0 1).im,hunit⟩, ?_⟩
  ext r c; fin_cases r <;> fin_cases c <;> apply Complex.ext <;> simp [matrix,h11,h10]

noncomputable def matrixEquivalence : Link ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun x := ⟨matrix x, matrix_mem x⟩
  invFun m := (matrix_onto m.val m.property).choose
  left_inv x := matrix_injective (matrix_onto (matrix x) (matrix_mem x)).choose_spec
  right_inv m := Subtype.ext (matrix_onto m.val m.property).choose_spec
  map_mul' x y := Subtype.ext (matrix_mul x y)

theorem continuous_matrix_representation : Continuous matrix := by
  have pair {a b : Link → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun x => (⟨a x, b x⟩ : ℂ)) := by
    have eq (x : Link) : (⟨a x, b x⟩ : ℂ) = (a x : ℂ) + (b x : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [eq]
    exact (Complex.continuous_ofReal.comp ha).add
      ((Complex.continuous_ofReal.comp hb).mul continuous_const)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact pair continuous_a continuous_b
  · exact pair continuous_c continuous_d
  · exact pair continuous_c.neg continuous_d
  · exact pair continuous_a continuous_b.neg

noncomputable def matrixHomeomorphism : Link ≃ₜ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Continuous.homeoOfEquivCompactToT2 (f := matrixEquivalence.toEquiv)
    (continuous_matrix_representation.subtype_mk matrix_mem)

open MeasureTheory

/-- The link probability pushes forward to normalized Haar on the matrix group,
with its Borel sigma algebra. -/
theorem matrix_haar [MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)] :
    IsProbabilityMeasure (linkHaar.map matrixEquivalence) ∧
    (linkHaar.map matrixEquivalence).IsHaarMeasure := by
  have hc : Continuous matrixEquivalence := matrixHomeomorphism.continuous
  constructor
  · constructor
    rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · have : linkHaar.IsHaarMeasure := by unfold linkHaar; infer_instance
    exact Measure.isHaarMeasure_map_of_isFiniteMeasure linkHaar
      matrixEquivalence.toMonoidHom hc matrixEquivalence.surjective

end WilsonStrip.Link
