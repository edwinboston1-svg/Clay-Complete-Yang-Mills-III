import Aperanton.WilsonCosine

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-!
# The determinant of the curved Wilson Hessian against a direction-preserving matrix: the gain of the six pairs and the paramagnetic trace

Namespace `Aperanton.WilsonCrossDirection`. The module imports `Aperanton.WilsonCosine`. The
notation is that of `WilsonSixPairs`; `W`, `C`, `P` are the Weitzenböck, cosine and paramagnetic
parts `wilsonHessMatWeitz U F.T`, `wilsonHessMatCos U F.T`, `wilsonHessMatPara U F.T`.

* `trace_product_nn`: the trace of the product of two positive semidefinite real matrices is not
  negative.
* `trace_cos_nonpos`: for a positive semidefinite `K`, `Tr (K⁻¹ C) ≤ 0`.
* `pos_of_floor`: a symmetric matrix whose quadratic form is at least `a ∑ v_i²` with `a > 0` is
  positive definite.
* `determinant_with_cos`: on a box with every period at least 3, for a symmetric `K` with
  `K i j = 0` whenever the directions of `i` and `j` differ, and `M = K + (W + C + P)`: FROM
  `a ∑ v_i² ≤ vᵀ K v ≤ b ∑ v_i²` and `a ∑ v_i² ≤ vᵀ M v ≤ b ∑ v_i²` for every `v`, with `a > 0`:
  `0 < det K`, `0 < det M`, `Tr (K⁻¹ W) = 0`, `Tr (K⁻¹ C) ≤ 0` and
  `(3 c_R / (8 b²)) ∑_p energy F U p - (1 / 2) Tr (K⁻¹ P) ≤ (1 / 2) (log det K - log det M)`.

The proof joins `logDet_add_le_trace_sub_sq` of root 1332 with `off_floor_with_cos`: the sum of
the squares of the entries of `W + C + P` is at least the sum over the entries between links of
different directions, which is at least `(3 c_R / 2) ∑_p energy F U p`.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticBlocks Aperanton.ParamagneticWholeField
open Aperanton.GeneralSimpleLieParaSplit4D
open Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D
open Aperanton.WeitzenbockSplitAndHaarJacobian4D
open Aperanton.CurlChannelOfTheBoxAndBlockForm4D
open Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D
namespace Aperanton.WilsonCrossDirection
noncomputable section
variable {N : Fin 4 → ℕ} {d m : ℕ} {c_R : ℝ}


lemma trace_product_nn {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  obtain ⟨V,l,hV,_,he⟩ := Aperanton.Section5ToIntegralBridge4D.real_symm_spectral_decomp
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  have hu := hA.conjTranspose_mul_mul_same V
  have hv := hB.conjTranspose_mul_mul_same V
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, he, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one] at hu
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hv
  rw [he, Matrix.mul_assoc, Matrix.trace_mul_cycle]
  unfold Matrix.trace
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  exact mul_nonneg hv.diag_nonneg (by simpa using (hu.diag_nonneg (i := i)))

variable [∀ μ, NeZero (N μ)]

theorem trace_cos_nonpos (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) {K : Matrix (Ix N m) (Ix N m) ℝ}
    (hK : K.PosSemidef) : Matrix.trace (K⁻¹ * wilsonHessMatCos U T) ≤ 0 := by
  obtain ⟨_,hs,_,_,_,_,_,_,hn⟩ := wilsonHessMat_symm_and_threeTerm_split U T
  have hp : (-wilsonHessMatCos U T).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (Matrix.isHermitian_iff_isSymm.mpr hs).neg
    intro x
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
    exact hn x
  simpa only [Matrix.mul_neg, Matrix.trace_neg, neg_nonneg] using trace_product_nn hK.inv hp

lemma pos_of_floor {I : Type*} [Fintype I] {A : Matrix I I ℝ} (hA : A.IsSymm)
    {a : ℝ} (ha : 0 < a)
    (hl : ∀ v : I → ℝ, a * (∑ i, (v i)^2) ≤ dotProduct v (A.mulVec v)) :
    A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hA)
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  rw [star_trivial]
  exact (mul_pos ha (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)).trans_le (hl x)

theorem determinant_with_cos (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (K : Matrix (Ix N m) (Ix N m) ℝ) (hKs : K.IsSymm)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0)
    {a b : ℝ} (ha : 0 < a) :
    let W := wilsonHessMatWeitz U F.T
    let C := wilsonHessMatCos U F.T
    let P := wilsonHessMatPara U F.T
    let M := K + (W + C + P)
    (∀ v : Ix N m → ℝ, a * (∑ i, (v i)^2) ≤ dotProduct v (K.mulVec v)) →
    (∀ v : Ix N m → ℝ, dotProduct v (K.mulVec v) ≤ b * ∑ i, (v i)^2) →
    (∀ v : Ix N m → ℝ, a * (∑ i, (v i)^2) ≤ dotProduct v (M.mulVec v)) →
    (∀ v : Ix N m → ℝ, dotProduct v (M.mulVec v) ≤ b * ∑ i, (v i)^2) →
    0 < K.det ∧ 0 < M.det ∧ Matrix.trace (K⁻¹ * W) = 0 ∧
    Matrix.trace (K⁻¹ * C) ≤ 0 ∧
    3*c_R/(8*b^2) * ∑ p, energy F U p - (1/2:ℝ) * Matrix.trace (K⁻¹ * P) ≤
      (1/2:ℝ) * (Real.log K.det - Real.log M.det) := by
  intro W C P M hlo hhi hml hmh
  have hpos := pos_of_floor hKs ha hlo
  have hw : Matrix.trace (K⁻¹ * W) = 0 :=
    trace_inv_mul_wilsonHessMatWeitz_eq_zero U F.T hpos.det_pos.ne' hK
  have hc : Matrix.trace (K⁻¹ * C) ≤ 0 := trace_cos_nonpos U F.T hpos.posSemidef
  obtain ⟨_,hC,hP,_⟩ := wilsonHessMat_symm_and_threeTerm_split U F.T
  have hs : (W+C+P).IsSymm := ((wilsonHessMatWeitz_isSymm U F.T).add hC).add hP
  have hm : M.PosDef := pos_of_floor (hKs.add hs) ha hml
  refine ⟨hpos.det_pos, hm.det_pos, hw, hc, ?_⟩
  have hu := logDet_add_le_trace_sub_sq hKs hs ha hlo hml hhi hmh
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hw] at hu
  have hf := off_floor_with_cos hN F U hU hUi 0 (fun _ _ _ ↦ rfl)
  rw [zero_add] at hf
  have hsum : 3*c_R/2 * ∑ p, energy F U p ≤ ∑ i, ∑ j, ((W+C+P) i j)^2 := by
    refine hf.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    rw [sectorOff_apply]
    split_ifs
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · exact le_rfl
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 4*b^2)
  rw [show 3*c_R/(8*b^2) * ∑ p, energy F U p =
    (3*c_R/2 * ∑ p, energy F U p) / (4*b^2) by ring]
  unfold M
  linarith only [hu,hdiv,hc]

end
end Aperanton.WilsonCrossDirection
