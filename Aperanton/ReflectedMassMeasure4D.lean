/-
  Aperanton/ReflectedMassMeasure4D.lean -- THE MASSES OF A RUNG ON A WINDOW: THE READINGS OF A
  RUNG ARE A FINITE POSITIVE COMBINATION OF POWERS, WITH THE WEIGHT ABOVE A LEVEL.

  The page: DOCS/III-EXOTHEN-IV-THE-NULL-CONE-QUANTIZATION-OF-GRAVITY-READ-AT-ITS-SOURCE-AND-AGAINST-THE-LATTICE-REFLECTION-MODULES.md,
  section 6 (staked before this module, in commit 14ed773718); statements S1, S2 and S3.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ReflectedHankelReading4D

/-!
# The masses of a rung on a window

`ReflectedHankelReading4D` proved that the Hankel form of the readings of a rung is positive
semidefinite on a window, and named "the measure of the masses" as absent from it.  This file
gives that measure on the window, as finitely many points with weights.

## Main statements

* `atoms_of_gram`: vectors `x 0, …, x J` of a real inner product space with
  `⟪x i, x j⟫ = h (i + j)` give points and weights `w ≥ 0` with `h k = ∑ w · pts ^ k` for every
  `k` with `k + 1 ≤ 2 J`.  The points are the eigenvalues of the shift `x i ↦ x (i + 1)`
  compressed to the span of `x 0, …, x (J - 1)`.
* `atoms_of_hankel` (S1): the same from a positive semidefinite Hankel form on `0, …, J`.
* `hankel_nonneg_of_atoms`: the converse, on every window.
* `weight_mul_pow_le_moment`, `weight_le_moment_div`, `weight_le_of_rep` (S3): the weight of
  the points of modulus at least `t`.
* `reading_atoms` (S2), `reading_masses`, `ymExpect4D_reading_atoms`: the readings of a rung,
  under the hypotheses of `hankel_nonneg` and no other; the last with the expectation of the
  lattice measure written out.
* `window_sharp`, `diagonal_not_enough`, `weight_bound_needs_pos`: three weakened statements
  that are false, each with its example.

The mathematics is classical: the truncated Hamburger moment problem (Curto and Fialkow 1991) and
Gauss quadrature.  What the library lacked is the instance for the lattice measure.

## What this file does not prove

* A gap.  Nothing here bounds a point away from `1`, or says where the weights sit.
* That the points are nonnegative, that they are at most one, or that points and weights are
  unique.
* An upper bound for a reading.
* The index `2 J` of the window: it is false in general (`window_sharp`).
* `UnboundedCold`, `hoffB`, `hseq`, `hmgf`, or any term of them.  The four-dimensional continuum
  gap is not proved.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

namespace Aperanton.ReflectedMassMeasure4D

noncomputable section

/-! ## Vectors with the Gram matrix of a window -/

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `c ↦ ∑ i, c i • x (i + s)` on `Fin J → ℝ`. -/
def comb (x : ℕ → E) (J s : ℕ) : (Fin J → ℝ) →ₗ[ℝ] E :=
  ∑ i : Fin J, (LinearMap.proj i : (Fin J → ℝ) →ₗ[ℝ] ℝ).smulRight (x (i.val + s))

lemma comb_apply (x : ℕ → E) (J s : ℕ) (c : Fin J → ℝ) :
    comb x J s c = ∑ i : Fin J, c i • x (i.val + s) := by
  simp [comb, LinearMap.sum_apply]

lemma comb_single (x : ℕ → E) (J s : ℕ) (i : Fin J) :
    comb x J s (Pi.single i 1) = x (i.val + s) := by
  rw [comb_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

variable {x : ℕ → E} {h : ℕ → ℝ} {J : ℕ}

/-- The shifted Gram form is symmetric. -/
lemma inner_comb_shift (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j))
    (c d : Fin J → ℝ) :
    ⟪comb x J 1 c, comb x J 0 d⟫ = ⟪comb x J 0 c, comb x J 1 d⟫ := by
  simp only [comb_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx (j.val + 1) (i.val + 0) (by omega) (by omega),
    hx (j.val + 0) (i.val + 1) (by omega) (by omega)]
  congr 3
  omega

lemma x_mem (x : ℕ → E) {J i : ℕ} (hi : i < J) : x i ∈ LinearMap.range (comb x J 0) :=
  ⟨Pi.single ⟨i, hi⟩ 1, by simpa using comb_single x J 0 ⟨i, hi⟩⟩

/-- `⟪P v, u⟫ = ⟪v, u⟫` for `u` in the span, `P` the orthogonal projection onto it. -/
lemma inner_proj_left (x : ℕ → E) (J : ℕ) (v : E) {u : E}
    (hu : u ∈ LinearMap.range (comb x J 0)) :
    ⟪(LinearMap.range (comb x J 0)).starProjection v, u⟫ = ⟪v, u⟫ := by
  have h0 := Submodule.starProjection_inner_eq_zero (K := LinearMap.range (comb x J 0)) v u hu
  rw [inner_sub_left] at h0
  linarith

/-- The projection onto the span, with values in the span. -/
def projU (x : ℕ → E) (J : ℕ) : E →ₗ[ℝ] LinearMap.range (comb x J 0) :=
  ((LinearMap.range (comb x J 0)).starProjection : E →ₗ[ℝ] E).codRestrict _
    (fun v ↦ (LinearMap.range (comb x J 0)).starProjection_apply_mem v)

lemma coe_projU (x : ℕ → E) (J : ℕ) (v : E) :
    ((projU x J v : LinearMap.range (comb x J 0)) : E) =
      (LinearMap.range (comb x J 0)).starProjection v := rfl

lemma ker_le (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) :
    LinearMap.ker (comb x J 0) ≤ LinearMap.ker ((projU x J) ∘ₗ (comb x J 1)) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  apply Subtype.ext
  rw [LinearMap.comp_apply, coe_projU, ZeroMemClass.coe_zero]
  have hmem := (LinearMap.range (comb x J 0)).starProjection_apply_mem (comb x J 1 z)
  have h1 := inner_proj_left x J (comb x J 1 z) hmem
  obtain ⟨d, hd⟩ := hmem
  have h2 : ⟪comb x J 1 z, (LinearMap.range (comb x J 0)).starProjection (comb x J 1 z)⟫ = 0 := by
    rw [← hd, inner_comb_shift hx z d, hz, inner_zero_left]
  rw [h2] at h1
  exact inner_self_eq_zero.mp h1

/-- The shift `x i ↦ x (i + 1)` compressed to the span of `x 0, …, x (J - 1)`. -/
def TU (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) :
    LinearMap.range (comb x J 0) →ₗ[ℝ] LinearMap.range (comb x J 0) :=
  ((LinearMap.ker (comb x J 0)).liftQ ((projU x J) ∘ₗ (comb x J 1)) (ker_le hx)) ∘ₗ
    ((comb x J 0).quotKerEquivRange.symm : _ →ₗ[ℝ] _)

lemma TU_apply (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) (c : Fin J → ℝ) :
    TU hx ⟨comb x J 0 c, LinearMap.mem_range_self _ c⟩ = projU x J (comb x J 1 c) := by
  simp [TU, LinearMap.quotKerEquivRange_symm_apply_image]

lemma TU_symm (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) :
    (TU hx).IsSymmetric := by
  rintro ⟨u, c, rfl⟩ ⟨v, d, rfl⟩
  have hL : ⟪TU hx ⟨comb x J 0 c, LinearMap.mem_range_self _ c⟩,
      (⟨comb x J 0 d, LinearMap.mem_range_self _ d⟩ : LinearMap.range (comb x J 0))⟫ =
      ⟪comb x J 1 c, comb x J 0 d⟫ := by
    rw [TU_apply, Submodule.coe_inner, coe_projU]
    exact inner_proj_left x J _ (LinearMap.mem_range_self _ d)
  have hR : ⟪(⟨comb x J 0 c, LinearMap.mem_range_self _ c⟩ : LinearMap.range (comb x J 0)),
      TU hx ⟨comb x J 0 d, LinearMap.mem_range_self _ d⟩⟫ =
      ⟪comb x J 0 c, comb x J 1 d⟫ := by
    rw [TU_apply, Submodule.coe_inner, coe_projU]
    change ⟪comb x J 0 c, (LinearMap.range (comb x J 0)).starProjection (comb x J 1 d)⟫ = _
    rw [real_inner_comm, inner_proj_left x J _ (LinearMap.mem_range_self _ c), real_inner_comm]
  rw [hL, hR, inner_comb_shift hx c d]

lemma pow_symm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : F →ₗ[ℝ] F}
    (hT : T.IsSymmetric) : ∀ (q : ℕ) (a b : F), ⟪(T ^ q) a, b⟫ = ⟪a, (T ^ q) b⟫ := by
  intro q
  induction q with
  | zero => intro a b; simp
  | succ q ih =>
    intro a b
    have e1 : (T ^ (q + 1)) a = (T ^ q) (T a) := by rw [pow_succ, Module.End.mul_apply]
    have e2 : (T ^ (q + 1)) b = T ((T ^ q) b) := by rw [pow_succ', Module.End.mul_apply]
    rw [e1, e2, ih, hT]

lemma TU_pow (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) (hJ : 0 < J) :
    ∀ j : ℕ, j ≤ J → (((TU hx) ^ j) ⟨x 0, x_mem x hJ⟩ : E) =
      (LinearMap.range (comb x J 0)).starProjection (x j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [pow_zero, Module.End.one_apply]
    exact (Submodule.starProjection_eq_self_iff.mpr (x_mem x hJ)).symm
  | succ j ih =>
    intro hj
    have hjJ : j < J := by omega
    have h1 := ih (by omega)
    rw [Submodule.starProjection_eq_self_iff.mpr (x_mem x hjJ)] at h1
    have h2 : ((TU hx) ^ j) ⟨x 0, x_mem x hJ⟩ =
        ⟨comb x J 0 (Pi.single ⟨j, hjJ⟩ 1), LinearMap.mem_range_self _ _⟩ := by
      apply Subtype.ext
      rw [h1]
      change x j = comb x J 0 (Pi.single ⟨j, hjJ⟩ 1)
      rw [comb_single]
      rfl
    rw [pow_succ', Module.End.mul_apply, h2, TU_apply, coe_projU, comb_single]

lemma moment (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) (hJ : 0 < J)
    {i j : ℕ} (hi : i < J) (hj : j ≤ J) :
    ⟪(⟨x 0, x_mem x hJ⟩ : LinearMap.range (comb x J 0)),
      ((TU hx) ^ (i + j)) ⟨x 0, x_mem x hJ⟩⟫ = h (i + j) := by
  rw [pow_add, Module.End.mul_apply, ← pow_symm (TU_symm hx), Submodule.coe_inner,
    TU_pow hx hJ i hi.le, TU_pow hx hJ j hj,
    Submodule.starProjection_eq_self_iff.mpr (x_mem x hi), real_inner_comm,
    inner_proj_left x J _ (x_mem x hi), hx j i hj hi.le, add_comm]

/-- **Vectors with the Gram matrix of a window give points and weights.** -/
theorem atoms_of_gram (hx : ∀ i j : ℕ, i ≤ J → j ≤ J → ⟪x i, x j⟫ = h (i + j)) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J → h k = ∑ a, w a * pts a ^ k := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun k hk ↦ by omega⟩
  have hT := TU_symm hx
  refine ⟨Module.finrank ℝ (LinearMap.range (comb x J 0)), hT.eigenvalues rfl,
    fun m ↦ ⟪hT.eigenvectorBasis rfl m, (⟨x 0, x_mem x hJ⟩ : LinearMap.range (comb x J 0))⟫ ^ 2,
    fun m ↦ sq_nonneg _, fun k hk ↦ ?_⟩
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j : ℕ, i < J ∧ j ≤ J ∧ k = i + j :=
    ⟨k / 2, k - k / 2, by omega, by omega, by omega⟩
  have hpow : ∀ (q : ℕ) (m : Fin (Module.finrank ℝ (LinearMap.range (comb x J 0)))),
      ((TU hx) ^ q) (hT.eigenvectorBasis rfl m) =
        (hT.eigenvalues rfl m) ^ q • hT.eigenvectorBasis rfl m := by
    intro q m
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hT.apply_eigenvectorBasis rfl m,
        smul_smul, pow_succ]
      simp
  rw [← moment hx hJ hi hj,
    ← (hT.eigenvectorBasis rfl).sum_inner_mul_inner _ _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← pow_symm hT, hpow, real_inner_smul_left, real_inner_comm]
  ring

end Gram

/-! ## The Hankel form on a window -/

section Hankel

open Matrix

open scoped MatrixOrder in
/-- A positive semidefinite real matrix is the Gram matrix of vectors. -/
lemma exists_gram_vectors {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    ∃ v : n → EuclideanSpace ℝ n, ∀ i j, ⟪v i, v j⟫ = A i j := by
  classical
  have h0 : (0 : Matrix n n ℝ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A h0
  have hH : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hT : ∀ a b, CFC.sqrt A a b = CFC.sqrt A b a := fun a b ↦ by
    have h1 := hH.apply a b
    rw [star_trivial] at h1
    exact h1.symm
  refine ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ CFC.sqrt A k i), fun i j ↦ ?_⟩
  have hAij : A i j = ∑ k, CFC.sqrt A i k * CFC.sqrt A k j := by
    rw [← Matrix.mul_apply, hS]
  rw [EuclideanSpace.inner_toLp_toLp, hAij]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hT k i, mul_comm]

/-- **S1.** A sequence whose Hankel form is positive semidefinite on the window `0, …, J` is a
finite positive combination of powers, up to the index `2 J - 1`. -/
theorem atoms_of_hankel (h : ℕ → ℝ) (J : ℕ)
    (hH : ∀ c : ℕ → ℝ,
      0 ≤ ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), c i * c j * h (i + j)) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J → h k = ∑ a, w a * pts a ^ k := by
  classical
  have hA : (Matrix.of fun i j : Fin (J + 1) ↦ h (i.val + j.val)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_)
      fun y ↦ ?_
    · simp only [Matrix.of_apply, star_trivial]
      rw [add_comm]
    · have h1 := hH (fun i ↦ if hi : i < J + 1 then y ⟨i, hi⟩ else 0)
      simp only [Finset.sum_range, Fin.is_lt, dite_true, Fin.eta] at h1
      have key : star y ⬝ᵥ ((Matrix.of fun i j : Fin (J + 1) ↦ h (i.val + j.val)) *ᵥ y)
          = ∑ i : Fin (J + 1), ∑ j : Fin (J + 1), y i * y j * h (i.val + j.val) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
          Matrix.of_apply]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [key]
      exact h1
  obtain ⟨v, hv⟩ := exists_gram_vectors hA
  refine atoms_of_gram (x := fun i ↦ if hi : i < J + 1 then v ⟨i, hi⟩ else 0) (h := h) (J := J)
    fun i j hi hj ↦ ?_
  have hi' : i < J + 1 := by omega
  have hj' : j < J + 1 := by omega
  simp only [hi', hj', dite_true, hv, Matrix.of_apply]

/-- The converse, on every window: a finite positive combination of powers has a positive
semidefinite Hankel form. -/
theorem hankel_nonneg_of_atoms {m : ℕ} (pts w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a) (J : ℕ)
    (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
      c i * c j * ∑ a, w a * pts a ^ (i + j) := by
  have e1 : ∀ i j : ℕ, c i * c j * ∑ a, w a * pts a ^ (i + j)
      = ∑ a, w a * ((c i * pts a ^ i) * (c j * pts a ^ j)) := by
    intro i j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [pow_add]; ring
  have e2 : ∀ a : Fin m, ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
      w a * ((c i * pts a ^ i) * (c j * pts a ^ j))
      = w a * (∑ i ∈ range (J + 1), c i * pts a ^ i) ^ 2 := by
    intro a
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have e3 : ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
      c i * c j * ∑ a, w a * pts a ^ (i + j)
      = ∑ a, w a * (∑ i ∈ range (J + 1), c i * pts a ^ i) ^ 2 := by
    calc ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), c i * c j * ∑ a, w a * pts a ^ (i + j)
        = ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
            ∑ a, w a * ((c i * pts a ^ i) * (c j * pts a ^ j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ e1 i j
      _ = ∑ i ∈ range (J + 1), ∑ a, ∑ j ∈ range (J + 1),
            w a * ((c i * pts a ^ i) * (c j * pts a ^ j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
            w a * ((c i * pts a ^ i) * (c j * pts a ^ j)) := Finset.sum_comm
      _ = ∑ a, w a * (∑ i ∈ range (J + 1), c i * pts a ^ i) ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ e2 a
  rw [e3]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (sq_nonneg _)

/-- **S3, without division.** The weight of the points of modulus at least `t`, times
`t ^ (2 k)`, is at most the moment of order `2 k`. -/
theorem weight_mul_pow_le_moment {m : ℕ} (pts w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) :
    (∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a) * t ^ (2 * k)
      ≤ ∑ a, w a * pts a ^ (2 * k) := by
  rw [Finset.sum_mul]
  calc ∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a * t ^ (2 * k)
      ≤ ∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a * pts a ^ (2 * k) := by
        refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (hw a)
        have hta : t ≤ |pts a| := (Finset.mem_filter.mp ha).2
        calc t ^ (2 * k) ≤ |pts a| ^ (2 * k) := pow_le_pow_left₀ ht hta _
          _ = pts a ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
    _ ≤ ∑ a, w a * pts a ^ (2 * k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ ↦ ?_
        exact mul_nonneg (hw a) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

/-- **S3.** The weight of the points of modulus at least `t > 0` is at most the moment of
order `2 k` divided by `t ^ (2 k)`. -/
theorem weight_le_moment_div {m : ℕ} (pts w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a) {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    ∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a
      ≤ (∑ a, w a * pts a ^ (2 * k)) / t ^ (2 * k) := by
  rw [le_div_iff₀ (pow_pos ht _)]
  exact weight_mul_pow_le_moment pts w hw ht.le k

/-- **S3 for a sequence with a representation on the window.** -/
theorem weight_le_of_rep {h : ℕ → ℝ} {J m : ℕ} {pts w : Fin m → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hrep : ∀ k : ℕ, k + 1 ≤ 2 * J → h k = ∑ a, w a * pts a ^ k) {t : ℝ} (ht : 0 < t) {k : ℕ}
    (hk : 2 * k + 1 ≤ 2 * J) :
    ∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a ≤ h (2 * k) / t ^ (2 * k) := by
  rw [hrep (2 * k) hk]
  exact weight_le_moment_div pts w hw ht k

/-! ## Three weakened statements that are false -/

/-- **The window of S1 is sharp.** A sequence with a positive semidefinite Hankel form on the
window `0, 1, 2` and no representation up to the index `4`. -/
theorem window_sharp :
    ∃ h : ℕ → ℝ,
      (∀ c : ℕ → ℝ,
        0 ≤ ∑ i ∈ range (2 + 1), ∑ j ∈ range (2 + 1), c i * c j * h (i + j)) ∧
      ¬ ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
        ∀ k : ℕ, k ≤ 2 * 2 → h k = ∑ a, w a * pts a ^ k := by
  refine ⟨fun k ↦ if k = 0 ∨ k = 4 then 1 else 0, fun c ↦ ?_, ?_⟩
  · have e : ∑ i ∈ range (2 + 1), ∑ j ∈ range (2 + 1),
        c i * c j * (if i + j = 0 ∨ i + j = 4 then (1 : ℝ) else 0) = c 0 ^ 2 + c 2 ^ 2 := by
      simp [Finset.sum_range_succ]
      ring
    change 0 ≤ ∑ i ∈ range (2 + 1), ∑ j ∈ range (2 + 1),
        c i * c j * (if i + j = 0 ∨ i + j = 4 then (1 : ℝ) else 0)
    rw [e]
    positivity
  · rintro ⟨m, pts, w, hw, hrep⟩
    have h2 : ∑ a, w a * pts a ^ 2 = 0 := by simpa using (hrep 2 (by norm_num)).symm
    have h4 : ∑ a, w a * pts a ^ 4 = 1 := by simpa using (hrep 4 (by norm_num)).symm
    have hz : ∀ a ∈ (Finset.univ : Finset (Fin m)), w a * pts a ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hw a) (sq_nonneg _)).mp h2
    have h4' : ∑ a, w a * pts a ^ 4 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have e4 : w a * pts a ^ 4 = (w a * pts a ^ 2) * pts a ^ 2 := by ring
        rw [e4, hz a ha, zero_mul]
    linarith

/-- **The diagonal alone is not enough.** A sequence with `0 ≤ h (2 i)` for `i ≤ 2` and no
representation on the window of S1. -/
theorem diagonal_not_enough :
    ∃ h : ℕ → ℝ, (∀ i : ℕ, i ≤ 2 → 0 ≤ h (2 * i)) ∧
      ¬ ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
        ∀ k : ℕ, k + 1 ≤ 2 * 2 → h k = ∑ a, w a * pts a ^ k := by
  refine ⟨fun k ↦ if k = 1 then 2 else if k = 3 then 0 else 1, fun i _ ↦ ?_, ?_⟩
  · change (0 : ℝ) ≤ if 2 * i = 1 then 2 else if 2 * i = 3 then 0 else 1
    split_ifs <;> norm_num
  · rintro ⟨m, pts, w, hw, hrep⟩
    have h0 : ∑ a, w a * pts a ^ 0 = 1 := by simpa using (hrep 0 (by norm_num)).symm
    have h1 : ∑ a, w a * pts a ^ 1 = 2 := by simpa using (hrep 1 (by norm_num)).symm
    have h2 : ∑ a, w a * pts a ^ 2 = 1 := by simpa using (hrep 2 (by norm_num)).symm
    have key : ∑ a, w a * (pts a - 2) ^ 2
        = ∑ a, w a * pts a ^ 2 - 4 * ∑ a, w a * pts a ^ 1 + 4 * ∑ a, w a * pts a ^ 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hnn : 0 ≤ ∑ a, w a * (pts a - 2) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (sq_nonneg _)
    rw [key, h0, h1, h2] at hnn
    norm_num at hnn

/-- **S3 needs `0 < t`.** With `t = 0` allowed the bound with the division is false. -/
theorem weight_bound_needs_pos :
    ¬ ∀ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) → ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ,
      ∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a
        ≤ (∑ a, w a * pts a ^ (2 * k)) / t ^ (2 * k) := by
  intro H
  have h1 := H 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) 0 le_rfl 1
  norm_num at h1

end Hankel

/-! ## The readings of a rung -/

section Rung

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecZeroPropagation4D
open Aperanton.DecayReading4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
  {φ : Site4D N → (Link4D N → G) → ℝ} {s : G → ℝ}

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **S2. THE MASSES OF A RUNG ON A WINDOW.** Under the hypotheses of `hankel_nonneg` and no
other, the readings of a polynomial of the box are a finite positive combination of powers, up
to the index `2 J - 1`. -/
theorem reading_atoms {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J → reading N a φ s β p k = ∑ i, w i * pts i ^ k :=
  atoms_of_hankel (reading N a φ s β p) J
    (hankel_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J hhigh hp)

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **S2 and S3 together.** The points and weights of a rung, and the weight of the points of
modulus at least `t`: at most `reading (2 k) / t ^ (2 k)`. -/
theorem reading_masses {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ k : ℕ, k + 1 ≤ 2 * J → reading N a φ s β p k = ∑ i, w i * pts i ^ k) ∧
      ∀ t : ℝ, 0 < t → ∀ k : ℕ, 2 * k + 1 ≤ 2 * J →
        ∑ i ∈ univ.filter (fun i ↦ t ≤ |pts i|), w i
          ≤ reading N a φ s β p (2 * k) / t ^ (2 * k) := by
  obtain ⟨m, pts, w, hw, hrep⟩ :=
    reading_atoms hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J hhigh hp
  exact ⟨m, pts, w, hw, hrep, fun t ht k hk ↦ weight_le_of_rep hw hrep ht hk⟩

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **S2 with the expectation of the lattice measure written out.** -/
theorem ymExpect4D_reading_atoms {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J →
        ymExpect4D G s β N (rungFn N a φ
            (MvPolynomial.rename symRefl p *
              MvPolynomial.rename (symShift (a * (k : ℝ))) p))
          - ymExpect4D G s β N (rungFn N a φ p) *
            ymExpect4D G s β N
              (rungFn N a φ (MvPolynomial.rename (symShift (a * (k : ℝ))) p))
          = ∑ i, w i * pts i ^ k :=
  reading_atoms hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J hhigh hp

end Rung

end

end Aperanton.ReflectedMassMeasure4D

#print axioms Aperanton.ReflectedMassMeasure4D.atoms_of_gram
#print axioms Aperanton.ReflectedMassMeasure4D.atoms_of_hankel
#print axioms Aperanton.ReflectedMassMeasure4D.window_sharp
#print axioms Aperanton.ReflectedMassMeasure4D.reading_masses
#print axioms Aperanton.ReflectedMassMeasure4D.ymExpect4D_reading_atoms
