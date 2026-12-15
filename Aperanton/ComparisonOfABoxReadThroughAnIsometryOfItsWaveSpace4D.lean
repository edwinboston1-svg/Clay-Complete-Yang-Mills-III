/-
  Aperanton.ComparisonOfABoxReadThroughAnIsometryOfItsWaveSpace4D
  The comparison of a box is at most the comparison of its operator of time layers compressed by
  an isometry of the wave space of another slice, plus twice the logarithm of the ratio of the two
  totals.  When the compressed operator is a multiple of the operator of the other box, the
  comparison of the first box is bounded by the comparison of the second.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The comparison of a box read through an isometry of its wave space

## What it binds
`polyPartition4D` (the truncated total of a box), `polyAxis0Defect` (the truncated comparison of a
box along its first axis: twice the logarithm of the total at `n` time layers minus the logarithm
of the total at `2 n` time layers), `gramSlice` (the symmetric matrix of one time layer of a slice
on the finite space of waves `SliceMode M d K`), `polyPartition4D_eq_trace_pow` (the truncated
total of `n` layers is the trace of the `n`-th power of that matrix) and `one_le_polyPartition4D`.

## What it proves
* `CTI1` (`trace_transpose_mul_self_nonneg`): the trace of `Aᵀ A` is not negative.
* `CTI2` (`trace_transpose_idem_mul_nonneg`), `CTI3` (`trace_idem_sandwich_le`): for a symmetric
  `E` with `E E = E` and every `X`, `0 ≤ Tr (Xᵀ E X)` and `Tr (Xᵀ E X) ≤ Tr (Xᵀ X)`.
* `CTI4` (`trace_compress_mul_self_le`): THE COMPRESSION LOWERS THE TRACE OF THE SQUARE.  For a
  symmetric `P` and a matrix `V` with `Vᵀ V = 1`,
  `Tr ((Vᵀ P V) (Vᵀ P V)) ≤ Tr (P P)`.
* `CTI5` (`opComparison_le_compress`): with `opComparison P = 2 log Tr P - log Tr (P P)`,
  `opComparison P ≤ opComparison (Vᵀ P V) + 2 (log Tr P - log Tr (Vᵀ P V))`.
* `CTI6` (`opComparison_smul`): `opComparison (κ Q) = opComparison Q` for `κ > 0`.
* `CTI7` (`opComparison_le_of_compress_eq_smul`): if `Vᵀ P V = κ Q` with `κ > 0`, then
  `opComparison P ≤ opComparison Q + 2 (log Tr P - log (κ Tr Q))`.
* `CTI8` (`opComparison_le_add_of_share`): if moreover `exp (-(s / 2)) Tr P ≤ κ Tr Q` and
  `opComparison Q ≤ a`, then `opComparison P ≤ a + s`.
* `CTI9` (`opComparison_pow`), `CTI10` (`polyAxis0Defect_eq_opComparison`): the truncated
  comparison of a box at `n` time layers is `opComparison` of the `n`-th power of the Gram slice.
* `CTI11` (`polyAxis0Defect_le_of_isometry`): THE STEP IN OPERATOR FORM.  Let `T` be the Gram
  slice of a slice `M` at the coupling `β` and `T'` the Gram slice of a slice `M'` at the coupling
  `β'`.  If `V` with `Vᵀ V = 1` maps the waves of `M'` to waves of `M` and
  `Vᵀ T ^ n V = κ T' ^ n'` with `κ > 0`, then the comparison of the box of `n` layers over `M` at
  `β` is at most the comparison of the box of `n'` layers over `M'` at `β'` plus
  `2 (log Z - log (κ Z'))`, `Z` and `Z'` the two totals.
* `CTI12` (`polyAxis0Defect_le_add_of_isometry_share`): if moreover `exp (-(s / 2)) Z ≤ κ Z'`,
  the first comparison is at most the second plus `s`.
* `CTI13` (`trace_mul_gram_nonneg`), `CTI14` (`sq_mul_trace_le_of_dominates`): THE ONE-SIDED
  FORM OF THE SQUARES.  If a symmetric `A` dominates `κ Q` as a quadratic form, `κ ≥ 0` and
  `Q = Rᵀ R`, then `κ² Tr (Q Q) ≤ Tr (A A)`.
* `CTI15` (`opComparison_le_of_compress_dominates`), `CTI17`
  (`polyAxis0Defect_le_of_isometry_dominates`): THE STEP FROM A ONE-SIDED BOUND.  The equation of
  `CTI7` and `CTI11` is replaced by the inequality of quadratic forms `κ T' ^ n' ≤ Vᵀ T ^ n V`,
  with `T' ^ n'` of the form `Sᵀ S`; the conclusion is the same.  `gramSlice_pow_two_mul_eq`:
  every even power of the Gram slice is of that form.
* `CTI16` (`opComparison_le_of_unit_wave`), `CTI18` (`polyAxis0Defect_le_of_unit_wave`), `CTI19`
  (`polyAxis0Defect_le_of_unit_wave_share`): ONE WAVE.  For every wave `v` of unit length the
  comparison of the box of `n` layers is at most `2 (log Z - log (v ⬝ᵥ T ^ n *ᵥ v))`; if one wave
  carries the share `exp (-(s / 2))` of the total, the comparison is at most `s`.

## From which hypotheses
`CTI1` to `CTI10`, `CTI13`, `CTI14`, `CTI16`, `CTI18` and `CTI19` take no hypothesis beyond the
ones they name.  `CTI11`, `CTI12`, `CTI15` and `CTI17` take the matrix `V` with `Vᵀ V = 1` and the
equation `Vᵀ T ^ n V = κ T' ^ n'`, or the inequality `κ T' ^ n' ≤ Vᵀ T ^ n V`, as hypotheses: no
statement of this module gives such a `V` for two slices and two couplings.  `CTI18` and `CTI19`
take the wave `v` as given: no statement of this module gives a wave that carries a stated share
of the total of a box.
-/

namespace Aperanton.ComparisonThroughIsometry

open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

section Matrices

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The comparison of an operator `P` of time layers: twice the logarithm of its trace minus the
logarithm of the trace of its square. -/
def opComparison (P : Matrix I I ℝ) : ℝ :=
  2 * Real.log P.trace - Real.log (P * P).trace

/-- **CTI1.** The trace of `Aᵀ A` is a sum of squares. -/
theorem trace_transpose_mul_self_nonneg (A : Matrix I J ℝ) : 0 ≤ (Aᵀ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A i j)

/-- **CTI2.** For a symmetric `F` with `F F = F`, the trace of `Xᵀ F X` is not negative. -/
theorem trace_transpose_idem_mul_nonneg {F : Matrix I I ℝ} (hF : Fᵀ = F) (hFF : F * F = F)
    (X : Matrix I J ℝ) : 0 ≤ (Xᵀ * F * X).trace := by
  have hFF' : ∀ Y : Matrix I J ℝ, F * (F * Y) = F * Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, hFF]
  have key : Xᵀ * F * X = (F * X)ᵀ * (F * X) := by
    simp only [Matrix.transpose_mul, hF, Matrix.mul_assoc, hFF']
  rw [key]
  exact trace_transpose_mul_self_nonneg (F * X)

/-- **CTI3.** For a symmetric `E` with `E E = E`: `Tr (Xᵀ E X) ≤ Tr (Xᵀ X)`. -/
theorem trace_idem_sandwich_le {E : Matrix I I ℝ} (hE : Eᵀ = E)
    (hEE : E * E = E) (X : Matrix I J ℝ) : (Xᵀ * E * X).trace ≤ (Xᵀ * X).trace := by
  classical
  have hFt : (1 - E)ᵀ = 1 - E := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hE]
  have hFF : (1 - E) * (1 - E) = 1 - E := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEE, sub_self,
      sub_zero]
  have h0 := trace_transpose_idem_mul_nonneg hFt hFF X
  have hsplit : (Xᵀ * (1 - E) * X).trace = (Xᵀ * X).trace - (Xᵀ * E * X).trace := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub]
  rw [hsplit] at h0
  linarith

/-- **CTI4, the compression lowers the trace of the square.** For a symmetric `P` and `V` with
`Vᵀ V = 1`: `Tr ((Vᵀ P V) (Vᵀ P V)) ≤ Tr (P P)`. -/
theorem trace_compress_mul_self_le [DecidableEq J] {P : Matrix I I ℝ}
    (hP : Pᵀ = P) {V : Matrix I J ℝ} (hV : Vᵀ * V = 1) :
    ((Vᵀ * P * V) * (Vᵀ * P * V)).trace ≤ (P * P).trace := by
  have hE : (V * Vᵀ)ᵀ = V * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hEE : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV, Matrix.one_mul]
  have h1 : (P * (V * Vᵀ) * P).trace ≤ (P * P).trace := by
    simpa only [hP] using trace_idem_sandwich_le hE hEE P
  have h3 := trace_idem_sandwich_le hE hEE (Vᵀ * P)ᵀ
  have e3 : ((Vᵀ * P)ᵀ)ᵀ * (V * Vᵀ) * (Vᵀ * P)ᵀ = (Vᵀ * P * V) * (Vᵀ * P * V) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc]
  have e2 : (((Vᵀ * P)ᵀ)ᵀ * (Vᵀ * P)ᵀ).trace = (P * (V * Vᵀ) * P).trace := by
    rw [Matrix.trace_mul_comm ((Vᵀ * P)ᵀ)ᵀ ((Vᵀ * P)ᵀ)]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc]
  rw [e3, e2] at h3
  exact h3.trans h1

/-- **CTI5.** The comparison of `P` is at most the comparison of its compression plus twice the
difference of the logarithms of the two traces. -/
theorem opComparison_le_compress [DecidableEq J] {P : Matrix I I ℝ}
    (hP : Pᵀ = P) {V : Matrix I J ℝ} (hV : Vᵀ * V = 1)
    (hpos : 0 < ((Vᵀ * P * V) * (Vᵀ * P * V)).trace) :
    opComparison P ≤ opComparison (Vᵀ * P * V) +
      2 * (Real.log P.trace - Real.log (Vᵀ * P * V).trace) := by
  have hlog := Real.log_le_log hpos (trace_compress_mul_self_le hP hV)
  unfold opComparison
  linarith

/-- **CTI6.** The comparison does not read a positive factor of the operator. -/
theorem opComparison_smul {κ : ℝ} (hκ : 0 < κ) {Q : Matrix J J ℝ} (hQ : 0 < Q.trace)
    (hQQ : 0 < (Q * Q).trace) : opComparison (κ • Q) = opComparison Q := by
  unfold opComparison
  have h1 : (κ • Q).trace = κ * Q.trace := by rw [Matrix.trace_smul, smul_eq_mul]
  have h2 : ((κ • Q) * (κ • Q)).trace = κ ^ 2 * (Q * Q).trace := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [h1, h2, Real.log_mul hκ.ne' hQ.ne', Real.log_mul (pow_pos hκ 2).ne' hQQ.ne',
    Real.log_pow]
  push_cast
  ring

/-- **CTI7.** If the compression of `P` is `κ Q` with `κ > 0`, the comparison of `P` is at most
the comparison of `Q` plus `2 (log Tr P - log (κ Tr Q))`. -/
theorem opComparison_le_of_compress_eq_smul [DecidableEq J]
    {P : Matrix I I ℝ} (hP : Pᵀ = P) {V : Matrix I J ℝ} (hV : Vᵀ * V = 1) {κ : ℝ}
    (hκ : 0 < κ) {Q : Matrix J J ℝ} (hQ : 0 < Q.trace) (hQQ : 0 < (Q * Q).trace)
    (hc : Vᵀ * P * V = κ • Q) :
    opComparison P ≤ opComparison Q + 2 * (Real.log P.trace - Real.log (κ * Q.trace)) := by
  have hpos : 0 < ((Vᵀ * P * V) * (Vᵀ * P * V)).trace := by
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    exact mul_pos (mul_pos hκ hκ) hQQ
  have h := opComparison_le_compress hP hV hpos
  rw [hc, opComparison_smul hκ hQ hQQ, Matrix.trace_smul, smul_eq_mul] at h
  exact h

/-- **CTI8.** If moreover the compression keeps the share `exp (-(s / 2))` of the trace of `P`
and the comparison of `Q` is at most `a`, the comparison of `P` is at most `a + s`. -/
theorem opComparison_le_add_of_share [DecidableEq J] {P : Matrix I I ℝ}
    (hP : Pᵀ = P) {V : Matrix I J ℝ} (hV : Vᵀ * V = 1) {κ : ℝ} (hκ : 0 < κ)
    {Q : Matrix J J ℝ} (hQ : 0 < Q.trace) (hQQ : 0 < (Q * Q).trace)
    (hc : Vᵀ * P * V = κ • Q) {a s : ℝ} (ha : opComparison Q ≤ a) (hPpos : 0 < P.trace)
    (hshare : Real.exp (-(s / 2)) * P.trace ≤ κ * Q.trace) :
    opComparison P ≤ a + s := by
  have h := opComparison_le_of_compress_eq_smul hP hV hκ hQ hQQ hc
  have hlog : Real.log (Real.exp (-(s / 2)) * P.trace) ≤ Real.log (κ * Q.trace) :=
    Real.log_le_log (mul_pos (Real.exp_pos _) hPpos) hshare
  rw [Real.log_mul (Real.exp_pos _).ne' hPpos.ne', Real.log_exp] at hlog
  linarith

/-- **CTI13.** For `D` with a non-negative quadratic form and every `R`:
`0 ≤ Tr (D (Rᵀ R))`. -/
theorem trace_mul_gram_nonneg {L : Type*} [Fintype L] {D : Matrix J J ℝ}
    (hD : ∀ x : J → ℝ, 0 ≤ x ⬝ᵥ (D *ᵥ x)) (R : Matrix L J ℝ) :
    0 ≤ (D * (Rᵀ * R)).trace := by
  have h : (D * (Rᵀ * R)).trace = ∑ l, (fun j ↦ R l j) ⬝ᵥ (D *ᵥ fun j ↦ R l j) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec]
  rw [h]
  exact Finset.sum_nonneg fun l _ ↦ hD _

/-- **CTI14, the one-sided form of the squares.** If the symmetric `A` dominates `κ Q` as a
quadratic form, `κ ≥ 0` and `Q = Rᵀ R`, then `κ² Tr (Q Q) ≤ Tr (A A)`. -/
theorem sq_mul_trace_le_of_dominates {L : Type*} [Fintype L] {A Q : Matrix J J ℝ}
    (hA : Aᵀ = A) {κ : ℝ} (hκ : 0 ≤ κ) (R : Matrix L J ℝ) (hQ : Q = Rᵀ * R)
    (hdom : ∀ x : J → ℝ, κ * (x ⬝ᵥ (Q *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x)) :
    κ ^ 2 * (Q * Q).trace ≤ (A * A).trace := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix J J ℝ, D = A - κ • Q := ⟨_, rfl⟩
  have hQt : Qᵀ = Q := by
    rw [hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hDt : Dᵀ = D := by
    rw [hD, Matrix.transpose_sub, Matrix.transpose_smul, hA, hQt]
  have hDpos : ∀ x : J → ℝ, 0 ≤ x ⬝ᵥ (D *ᵥ x) := fun x ↦ by
    rw [hD, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [hdom x]
  have h1 : 0 ≤ (D * D).trace := by
    have h := trace_transpose_mul_self_nonneg D
    rwa [hDt] at h
  have h2 : 0 ≤ (D * Q).trace := by
    rw [hQ]
    exact trace_mul_gram_nonneg hDpos R
  have hA' : A = D + κ • Q := by
    rw [hD]
    abel
  have hexp : (A * A).trace =
      (D * D).trace + 2 * κ * (D * Q).trace + κ ^ 2 * (Q * Q).trace := by
    rw [hA']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Q D]
    ring
  rw [hexp]
  nlinarith [mul_nonneg hκ h2]

/-- **CTI15, the step from a one-sided bound.** If the compression of `P` dominates `κ Q` as a
quadratic form, `κ > 0` and `Q = Rᵀ R`, the comparison of `P` is at most the comparison of `Q`
plus `2 (log Tr P - log (κ Tr Q))`. -/
theorem opComparison_le_of_compress_dominates {L : Type*} [Fintype L] [DecidableEq J]
    {P : Matrix I I ℝ} (hP : Pᵀ = P) {V : Matrix I J ℝ} (hV : Vᵀ * V = 1) {κ : ℝ}
    (hκ : 0 < κ) {Q : Matrix J J ℝ} (R : Matrix L J ℝ) (hQR : Q = Rᵀ * R)
    (hQ : 0 < Q.trace) (hQQ : 0 < (Q * Q).trace)
    (hdom : ∀ x : J → ℝ, κ * (x ⬝ᵥ (Q *ᵥ x)) ≤ x ⬝ᵥ ((Vᵀ * P * V) *ᵥ x)) :
    opComparison P ≤ opComparison Q + 2 * (Real.log P.trace - Real.log (κ * Q.trace)) := by
  have hA : (Vᵀ * P * V)ᵀ = Vᵀ * P * V := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc]
  have h1 := sq_mul_trace_le_of_dominates hA hκ.le R hQR hdom
  have h2 := trace_compress_mul_self_le hP hV
  have hpos : 0 < κ ^ 2 * (Q * Q).trace := mul_pos (pow_pos hκ 2) hQQ
  have hlog := Real.log_le_log hpos (h1.trans h2)
  rw [Real.log_mul (pow_pos hκ 2).ne' hQQ.ne', Real.log_pow] at hlog
  push_cast at hlog
  unfold opComparison
  rw [Real.log_mul hκ.ne' hQ.ne']
  linarith

/-- **CTI16, one wave.** For a symmetric `P` and a wave `v` of unit length with
`0 < v ⬝ᵥ P *ᵥ v`: `opComparison P ≤ 2 (log Tr P - log (v ⬝ᵥ P *ᵥ v))`. -/
theorem opComparison_le_of_unit_wave {P : Matrix I I ℝ} (hP : Pᵀ = P) {v : I → ℝ}
    (hv : v ⬝ᵥ v = 1) (hpos : 0 < v ⬝ᵥ (P *ᵥ v)) :
    opComparison P ≤ 2 * (Real.log P.trace - Real.log (v ⬝ᵥ (P *ᵥ v))) := by
  obtain ⟨V, hVdef⟩ : ∃ V : Matrix I Unit ℝ, V = Matrix.of fun i _ ↦ v i := ⟨_, rfl⟩
  have hV : Vᵀ * V = 1 := by
    ext a b
    have hab : (Vᵀ * V) a b = v ⬝ᵥ v := by
      simp only [hVdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
    rw [hab, hv, Subsingleton.elim a b, Matrix.one_apply_eq]
  have hc : Vᵀ * P * V = (v ⬝ᵥ (P *ᵥ v)) • (1 : Matrix Unit Unit ℝ) := by
    ext a b
    have hab : (Vᵀ * P * V) a b = v ⬝ᵥ (P *ᵥ v) := by
      simp only [hVdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hab, Matrix.smul_apply, Subsingleton.elim a b, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
  have hQ : 0 < (1 : Matrix Unit Unit ℝ).trace := by simp
  have hQQ : 0 < ((1 : Matrix Unit Unit ℝ) * 1).trace := by simp
  have h := opComparison_le_of_compress_eq_smul hP hV hpos hQ hQQ hc
  have h0 : opComparison (1 : Matrix Unit Unit ℝ) = 0 := by
    simp [opComparison]
  have h1 : (1 : Matrix Unit Unit ℝ).trace = 1 := by simp
  rw [h0, zero_add, h1, mul_one] at h
  exact h

/-- **CTI9.** The comparison of a power: `2 log Tr T ^ n - log Tr T ^ (2 n)`. -/
theorem opComparison_pow [DecidableEq I] (T : Matrix I I ℝ) (n : ℕ) :
    opComparison (T ^ n) = 2 * Real.log (T ^ n).trace - Real.log (T ^ (2 * n)).trace := by
  unfold opComparison
  rw [← pow_add, ← two_mul]

end Matrices

section Boxes

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The truncated total of `n` time layers is the trace of the `n`-th power of the Gram slice. -/
theorem polyPartition4D_eq_gramSlice_trace_pow {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n]
    [DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R (K := K) hb0 m M

omit [T2Space G] [SecondCountableTopology G] in
/-- The Gram slice is a symmetric matrix. -/
theorem gramSlice_transpose {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) :
    (gramSlice G M R β (K := K))ᵀ = gramSlice G M R β (K := K) := by
  have h := (gramSlice_isHermitian G M R β (K := K)).eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- **CTI10.** The truncated comparison of a box at `n` time layers is `opComparison` of the
`n`-th power of the Gram slice. -/
theorem polyAxis0Defect_eq_opComparison {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    [DecidableEq (SliceMode M d K)] :
    polyAxis0Defect G R β K n M = opComparison ((gramSlice G M R β (K := K)) ^ n) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  rw [opComparison_pow]
  unfold polyAxis0Defect
  rw [polyPartition4D_eq_gramSlice_trace_pow G R hβ n,
    polyPartition4D_eq_gramSlice_trace_pow G R hβ (2 * n)]

/-- **CTI11, the step in operator form.** If `V` with `Vᵀ V = 1` carries the `n`-th power of the
Gram slice of `M` at `β` to `κ` times the `n'`-th power of the Gram slice of `M'` at `β'`, the
comparison of the first box is at most the comparison of the second plus
`2 (log Z - log (κ Z'))`. -/
theorem polyAxis0Defect_le_of_isometry {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    [∀ a, NeZero (M' a)] {d K K' : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (n n' : ℕ) [NeZero n] [NeZero n']
    [DecidableEq (SliceMode M d K)] [DecidableEq (SliceMode M' d K')]
    (V : Matrix (SliceMode M d K) (SliceMode M' d K') ℝ) (hV : Vᵀ * V = 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : Vᵀ * (gramSlice G M R β (K := K)) ^ n * V =
      κ • (gramSlice G M' R β' (K := K')) ^ n') :
    polyAxis0Defect G R β K n M ≤ polyAxis0Defect G R β' K' n' M' +
      2 * (Real.log (polyPartition4D G R β K (cons4 n M)) -
        Real.log (κ * polyPartition4D G R β' K' (cons4 n' M'))) := by
  have : NeZero (2 * n') := ⟨mul_ne_zero two_ne_zero (NeZero.ne n')⟩
  have hP : ((gramSlice G M R β (K := K)) ^ n)ᵀ = (gramSlice G M R β (K := K)) ^ n := by
    rw [Matrix.transpose_pow, gramSlice_transpose G R β]
  have hZ' := one_le_polyPartition4D G R (K := K') hβ' (cons4 n' M')
  have hZ2' := one_le_polyPartition4D G R (K := K') hβ' (cons4 (2 * n') M')
  rw [polyPartition4D_eq_gramSlice_trace_pow G R hβ' n'] at hZ'
  rw [polyPartition4D_eq_gramSlice_trace_pow G R hβ' (2 * n'), two_mul, pow_add] at hZ2'
  have h := opComparison_le_of_compress_eq_smul hP hV hκ (lt_of_lt_of_le one_pos hZ')
    (lt_of_lt_of_le one_pos hZ2') hc
  rw [polyAxis0Defect_eq_opComparison G R hβ n, polyAxis0Defect_eq_opComparison G R hβ' n',
    polyPartition4D_eq_gramSlice_trace_pow G R hβ n,
    polyPartition4D_eq_gramSlice_trace_pow G R hβ' n']
  exact h

/-- **CTI12.** If moreover `exp (-(s / 2)) Z ≤ κ Z'` for the two totals, the comparison of the
first box is at most the comparison of the second plus `s`. -/
theorem polyAxis0Defect_le_add_of_isometry_share {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    [∀ a, NeZero (M' a)] {d K K' : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (n n' : ℕ) [NeZero n] [NeZero n']
    [DecidableEq (SliceMode M d K)] [DecidableEq (SliceMode M' d K')]
    (V : Matrix (SliceMode M d K) (SliceMode M' d K') ℝ) (hV : Vᵀ * V = 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : Vᵀ * (gramSlice G M R β (K := K)) ^ n * V =
      κ • (gramSlice G M' R β' (K := K')) ^ n')
    {s : ℝ}
    (hshare : Real.exp (-(s / 2)) * polyPartition4D G R β K (cons4 n M) ≤
      κ * polyPartition4D G R β' K' (cons4 n' M')) :
    polyAxis0Defect G R β K n M ≤ polyAxis0Defect G R β' K' n' M' + s := by
  have h := polyAxis0Defect_le_of_isometry G R hβ hβ' n n' V hV hκ hc
  have hZ : 0 < polyPartition4D G R β K (cons4 n M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R (K := K) hβ (cons4 n M))
  have hlog : Real.log (Real.exp (-(s / 2)) * polyPartition4D G R β K (cons4 n M)) ≤
      Real.log (κ * polyPartition4D G R β' K' (cons4 n' M')) :=
    Real.log_le_log (mul_pos (Real.exp_pos _) hZ) hshare
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hlog
  linarith

omit [T2Space G] [SecondCountableTopology G] in
/-- An even power of the Gram slice is of the form `Sᵀ S`, with `S` the half power. -/
theorem gramSlice_pow_two_mul_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (k : ℕ) [DecidableEq (SliceMode M d K)] :
    (gramSlice G M R β (K := K)) ^ (2 * k) =
      ((gramSlice G M R β (K := K)) ^ k)ᵀ * (gramSlice G M R β (K := K)) ^ k := by
  rw [Matrix.transpose_pow, gramSlice_transpose G R β, ← pow_add, ← two_mul]

/-- **CTI17, the step from a one-sided bound, on the boxes.** If the compression by `V` of the
`n`-th power of the Gram slice of `M` at `β` dominates, as a quadratic form, `κ` times the `n'`-th
power of the Gram slice of `M'` at `β'`, and that power is of the form `Sᵀ S`, the comparison of
the first box is at most the comparison of the second plus `2 (log Z - log (κ Z'))`. -/
theorem polyAxis0Defect_le_of_isometry_dominates {M M' : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    [∀ a, NeZero (M' a)] {d K K' : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ} (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (n n' : ℕ) [NeZero n] [NeZero n']
    [DecidableEq (SliceMode M d K)] [DecidableEq (SliceMode M' d K')]
    (V : Matrix (SliceMode M d K) (SliceMode M' d K') ℝ) (hV : Vᵀ * V = 1)
    {κ : ℝ} (hκ : 0 < κ) {L : Type*} [Fintype L] (S : Matrix L (SliceMode M' d K') ℝ)
    (hS : (gramSlice G M' R β' (K := K')) ^ n' = Sᵀ * S)
    (hdom : ∀ x : SliceMode M' d K' → ℝ,
      κ * (x ⬝ᵥ (((gramSlice G M' R β' (K := K')) ^ n') *ᵥ x)) ≤
        x ⬝ᵥ ((Vᵀ * (gramSlice G M R β (K := K)) ^ n * V) *ᵥ x)) :
    polyAxis0Defect G R β K n M ≤ polyAxis0Defect G R β' K' n' M' +
      2 * (Real.log (polyPartition4D G R β K (cons4 n M)) -
        Real.log (κ * polyPartition4D G R β' K' (cons4 n' M'))) := by
  have : NeZero (2 * n') := ⟨mul_ne_zero two_ne_zero (NeZero.ne n')⟩
  have hP : ((gramSlice G M R β (K := K)) ^ n)ᵀ = (gramSlice G M R β (K := K)) ^ n := by
    rw [Matrix.transpose_pow, gramSlice_transpose G R β]
  have hZ' := one_le_polyPartition4D G R (K := K') hβ' (cons4 n' M')
  have hZ2' := one_le_polyPartition4D G R (K := K') hβ' (cons4 (2 * n') M')
  rw [polyPartition4D_eq_gramSlice_trace_pow G R hβ' n'] at hZ'
  rw [polyPartition4D_eq_gramSlice_trace_pow G R hβ' (2 * n'), two_mul, pow_add] at hZ2'
  have h := opComparison_le_of_compress_dominates hP hV hκ S hS (lt_of_lt_of_le one_pos hZ')
    (lt_of_lt_of_le one_pos hZ2') hdom
  rw [polyAxis0Defect_eq_opComparison G R hβ n, polyAxis0Defect_eq_opComparison G R hβ' n',
    polyPartition4D_eq_gramSlice_trace_pow G R hβ n,
    polyPartition4D_eq_gramSlice_trace_pow G R hβ' n']
  exact h

/-- **CTI18, one wave, on the boxes.** For a wave `v` of unit length with a positive value of
the `n`-th power of the Gram slice, the comparison of the box of `n` layers is at most
`2 (log Z - log (v ⬝ᵥ T ^ n *ᵥ v))`. -/
theorem polyAxis0Defect_le_of_unit_wave {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    [DecidableEq (SliceMode M d K)] {v : SliceMode M d K → ℝ} (hv : v ⬝ᵥ v = 1)
    (hpos : 0 < v ⬝ᵥ (((gramSlice G M R β (K := K)) ^ n) *ᵥ v)) :
    polyAxis0Defect G R β K n M ≤
      2 * (Real.log (polyPartition4D G R β K (cons4 n M)) -
        Real.log (v ⬝ᵥ (((gramSlice G M R β (K := K)) ^ n) *ᵥ v))) := by
  have hP : ((gramSlice G M R β (K := K)) ^ n)ᵀ = (gramSlice G M R β (K := K)) ^ n := by
    rw [Matrix.transpose_pow, gramSlice_transpose G R β]
  rw [polyAxis0Defect_eq_opComparison G R hβ n,
    polyPartition4D_eq_gramSlice_trace_pow G R hβ n]
  exact opComparison_le_of_unit_wave hP hv hpos

/-- **CTI19.** If one wave of unit length carries the share `exp (-(s / 2))` of the total of the
box, the comparison of the box is at most `s`. -/
theorem polyAxis0Defect_le_of_unit_wave_share {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    [DecidableEq (SliceMode M d K)] {v : SliceMode M d K → ℝ} (hv : v ⬝ᵥ v = 1) {s : ℝ}
    (hshare : Real.exp (-(s / 2)) * polyPartition4D G R β K (cons4 n M) ≤
      v ⬝ᵥ (((gramSlice G M R β (K := K)) ^ n) *ᵥ v)) :
    polyAxis0Defect G R β K n M ≤ s := by
  have hZ : 0 < polyPartition4D G R β K (cons4 n M) :=
    lt_of_lt_of_le one_pos (one_le_polyPartition4D G R (K := K) hβ (cons4 n M))
  have hpos : 0 < v ⬝ᵥ (((gramSlice G M R β (K := K)) ^ n) *ᵥ v) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) hshare
  have h := polyAxis0Defect_le_of_unit_wave G R hβ n hv hpos
  have hlog : Real.log (Real.exp (-(s / 2)) * polyPartition4D G R β K (cons4 n M)) ≤
      Real.log (v ⬝ᵥ (((gramSlice G M R β (K := K)) ^ n) *ᵥ v)) :=
    Real.log_le_log (mul_pos (Real.exp_pos _) hZ) hshare
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hlog
  linarith

end Boxes

end

end Aperanton.ComparisonThroughIsometry
