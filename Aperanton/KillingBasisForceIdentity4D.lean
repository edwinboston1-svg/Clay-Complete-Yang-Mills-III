/-
  KillingBasisForceIdentity4D: the force identity over a basis of the Lie algebra, for every
  simple group of the target, and the floor of the mean plaquette deficit it gives (the slope
  page's section 123; the operator's roadmap of 2026-11-20, Step B, third item, second half;
  seat iii-5e, 2026-11-20).

  For `L : IsCompactConnectedSimpleLieGroup G`, with `d = L.repDim`, the matrix range
  `carrierRange L` of the carrier, its tangent space (the kernel's `lieTangent`), `k` the
  dimension of that space (the kernel's `lieDimOf G L`) and `e` the kernel's Frobenius-
  orthonormal basis of it; on every box with every side at least two, at every link `e₀`:

  * KF1 `hasDerivAt_re_trace_mul_exp`: `t ↦ Re tr (A · exp (t X))` has the derivative
    `Re tr (X · A · exp (t X))`.
  * KF2 `sqSum_canonical_eq`: `Σ_a e_a · e_a = -(k / d) · 1`, by the invariance of the basis
    sum under the range (`sqSum_conj`) and the kernel's Schur lemma.
  * KF3 `force_identity`: at every real `β`,
    `β · Σ_a E[(force along e_a) ^ 2] = (k / d) · E[staple sum]`, the expectation of the range.
  * KF4 `sum_linkForceAlong_sq_le`: pointwise, `Σ_a (force along e_a) ^ 2 ≤ 12 · Σ_p (d - s)`
    over the six plaquettes of the link.
  * KF5 `stapleDeficit_floor`, `mean_deficit_floor`, `simple_mean_deficit_floor`: at `β ≥ 0`,
    `6 k d / (12 d β + k) ≤ E[Σ_{p ∋ e₀} (d - s (U_p))]`; summed over the links, four times
    the mean total deficit is at least the number of links times that floor; and the same on
    `G` in its own plaquette function, by the pushforward of Haar (`ymExpect4D_carrierOnto`).

  WHAT IT IS NOT.  The circle has the same identity with its own constants: no row is a step
  to `(UNB)`, and no statement of the record's 5.1 is shortened.  The Killing form does not
  enter: the scalar of KF2 is the Casimir of the carrier, `k / d`.  `(UNB)` is not proved.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SimpleLieKillingCasimir4D
import Aperanton.LinkForceSchwingerDyson4D

set_option linter.style.header false
set_option linter.style.setOption false

open Matrix Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D

namespace Aperanton.KillingBasisForceIdentity4D

noncomputable section

/-! ## 1. KF1: the derivative of a trace against the exponential -/

section ExpDeriv

open scoped Matrix.Norms.Frobenius

/-- The exponential of a real multiple of a matrix, differentiated in the multiple. -/
theorem hasDerivAt_exp_real_smul {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) (NormedSpace.exp (τ • X) * X) τ :=
  hasDerivAt_exp_smul_const X τ

/-- **KF1.** `t ↦ Re tr (A · exp (t X))` has the derivative `Re tr (X · A · exp (τ X))`. -/
theorem hasDerivAt_re_trace_mul_exp {d : ℕ} (A X : Matrix (Fin d) (Fin d) ℂ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Matrix.trace (A * NormedSpace.exp (t • X))).re)
      ((Matrix.trace (X * A * NormedSpace.exp (τ • X))).re) τ := by
  let φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun B ↦ (Matrix.trace (A * B)).re
      map_add' := fun B C ↦ by
        change (Matrix.trace (A * (B + C))).re =
          (Matrix.trace (A * B)).re + (Matrix.trace (A * C)).re
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun c B ↦ by
        change (Matrix.trace (A * (c • B))).re = c • (Matrix.trace (A * B)).re
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re] }
  have h := (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_exp_real_smul X τ)
  have hval : (Matrix.trace (A * (NormedSpace.exp (τ • X) * X))).re =
      (Matrix.trace (X * A * NormedSpace.exp (τ • X))).re := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact h.congr_deriv hval

end ExpDeriv

/-! ## 2. The Frobenius form under a unitary conjugation; Bessel; the trace of a skew matrix -/

/-- The Frobenius form is invariant under the conjugation by a unitary matrix. -/
theorem frobInner_unitary_conj {d : ℕ} (h : Matrix.unitaryGroup (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (h.1 * A * h.1ᴴ) (h.1 * B * h.1ᴴ) = frobInner A B := by
  unfold frobInner
  have hh : h.1ᴴ * h.1 = 1 := unitary_conjTranspose_mul_self h
  have hprod : (h.1 * A * h.1ᴴ)ᴴ * (h.1 * B * h.1ᴴ) = h.1 * (Aᴴ * B) * h.1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc h.1 * (Aᴴ * h.1ᴴ) * (h.1 * B * h.1ᴴ)
        = h.1 * Aᴴ * (h.1ᴴ * h.1) * B * h.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = h.1 * (Aᴴ * B) * h.1ᴴ := by
          rw [hh, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hh, Matrix.one_mul]

/-- **Bessel's inequality** for a Frobenius-orthonormal family. -/
theorem bessel_frob {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)} (e : Fin k → V)
    (he : IsFrobOrthonormal e) (B : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a, frobInner (e a).1 B ^ 2 ≤ frobInner B B := by
  set c : Fin k → ℝ := fun a ↦ frobInner (e a).1 B with hc
  set S : Matrix (Fin d) (Fin d) ℂ := ∑ a, c a • (e a).1 with hS
  have hexp : ∀ A : Matrix (Fin d) (Fin d) ℂ, frobInner A S = ∑ a, c a * frobInner A (e a).1 :=
    fun A ↦ frobInner_sum_right Finset.univ A c fun a ↦ (e a).1
  have hBS : frobInner B S = ∑ a, c a ^ 2 := by
    rw [hexp B]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [frobInner_symm B (e a).1]
    ring
  have hSe : ∀ a, frobInner S (e a).1 = c a := by
    intro a
    rw [frobInner_symm, hexp (e a).1, Finset.sum_eq_single a]
    · rw [frobInner_self_eq_frobNorm_sq, he.1 a]
      ring
    · intro b _ hb
      rw [he.2 a b (Ne.symm hb)]
      ring
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hSS : frobInner S S = ∑ a, c a ^ 2 := by
    rw [hexp S]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hSe a]
    ring
  have h0 : 0 ≤ frobInner (B - S) (B - S) := by
    rw [frobInner_self_eq_frobNorm_sq]
    positivity
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_symm S B, hBS,
    hSS] at h0
  linarith

/-- The trace of a skew-Hermitian matrix has no real part. -/
theorem re_trace_eq_zero_of_skew {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) :
    (Matrix.trace X).re = 0 := by
  have h := congrArg Matrix.trace hX
  rw [Matrix.trace_conjTranspose, Matrix.trace_neg] at h
  have h2 := congrArg Complex.re h
  rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
  linarith

/-- `tr (Aᴴ A)` is the real number `frobInner A A`. -/
theorem trace_conjTranspose_mul_self_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Aᴴ * A) = ((frobInner A A : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-! ## 3. KF2: the sum of the squares of an orthonormal basis of the Lie algebra is a scalar -/

section Casimir

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
  {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}

/-- The sum of the squares of a family of matrices of the tangent space. -/
def sqSum {k : ℕ} (e : Fin k → lieTangent H hClosed) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a, (e a).1 * (e a).1

/-- The sum of the squares of an orthonormal spanning family of the tangent space of a closed
subgroup is invariant under the conjugation by every member of the subgroup. -/
theorem sqSum_conj {k : ℕ} (e : Fin k → lieTangent H hClosed) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {h : Matrix.unitaryGroup (Fin d) ℂ} (hh : h ∈ H) :
    h.1 * sqSum e * h.1ᴴ = sqSum e := by
  classical
  set f : Fin k → Matrix (Fin d) (Fin d) ℂ := fun a ↦ h.1 * (e a).1 * h.1ᴴ with hf
  have hf_mem : ∀ a, f a ∈ lieTangent H hClosed := fun a ↦ lieTangent_ad_mem hh (e a).2
  set O : Matrix (Fin k) (Fin k) ℝ := fun b a ↦ frobInner (e b).1 (f a) with hO
  have hexp : ∀ a, f a = ∑ b, O b a • (e b).1 := fun a ↦ hspan ⟨f a, hf_mem a⟩
  have hOtO : Oᵀ * O = 1 := by
    ext a c
    rw [Matrix.mul_apply]
    have hp := frobInner_parseval hspan (hf_mem a) (f c)
    have hinv : frobInner (f a) (f c) = frobInner (e a).1 (e c).1 :=
      frobInner_unitary_conj h _ _
    have hsum : (∑ j, Oᵀ a j * O j c) = frobInner (e a).1 (e c).1 := by
      rw [← hinv, hp]
      rfl
    rw [hsum]
    by_cases hac : a = c
    · subst hac
      rw [Matrix.one_apply_eq, frobInner_self_eq_frobNorm_sq, he.1 a]
      norm_num
    · rw [Matrix.one_apply_ne hac]
      exact he.2 a c hac
  have hOOt : O * Oᵀ = 1 := _root_.mul_eq_one_comm.mp hOtO
  have hrow_eq : ∀ b, ∑ a, O b a * O b a = 1 := by
    intro b
    have hbb := congrFun (congrFun hOOt b) b
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hbb
    exact hbb
  have hrow_ne : ∀ b c, b ≠ c → ∑ a, O b a * O c a = 0 := by
    intro b c hbc
    have hbc' := congrFun (congrFun hOOt b) c
    rw [Matrix.mul_apply, Matrix.one_apply_ne hbc] at hbc'
    exact hbc'
  have hh1 : h.1ᴴ * h.1 = 1 := unitary_conjTranspose_mul_self h
  have hlhs : h.1 * sqSum e * h.1ᴴ = ∑ a, f a * f a := by
    unfold sqSum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change h.1 * ((e a).1 * (e a).1) * h.1ᴴ = h.1 * (e a).1 * h.1ᴴ * (h.1 * (e a).1 * h.1ᴴ)
    calc h.1 * ((e a).1 * (e a).1) * h.1ᴴ
        = h.1 * (e a).1 * 1 * (e a).1 * h.1ᴴ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = h.1 * (e a).1 * (h.1ᴴ * h.1) * (e a).1 * h.1ᴴ := by rw [hh1]
      _ = h.1 * (e a).1 * h.1ᴴ * (h.1 * (e a).1 * h.1ᴴ) := by simp only [Matrix.mul_assoc]
  rw [hlhs]
  calc ∑ a, f a * f a
      = ∑ a, (∑ b, O b a • (e b).1) * (∑ c, O c a • (e c).1) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← hexp a]
    _ = ∑ a, ∑ b, ∑ c, (O b a * O c a) • ((e b).1 * (e c).1) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_mul_smul_comm]
    _ = ∑ b, ∑ c, (∑ a, O b a * O c a) • ((e b).1 * (e c).1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_smul]
    _ = sqSum e := by
        unfold sqSum
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · rw [hrow_eq b, one_smul]
        · intro c _ hcb
          rw [hrow_ne b c (Ne.symm hcb), zero_smul]
        · intro hb
          exact absurd (Finset.mem_univ b) hb

end Casimir

section CarrierCasimir

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- The dimension of the Lie algebra of the matrix range (the kernel's `lieDimOf G L`). -/
abbrev lieDim : ℕ := Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))

/-- **KF2, for every orthonormal spanning family.**  On the matrix range of a simple group of
the target, the sum of the squares of a Frobenius-orthonormal spanning family of `k` members of
the tangent space is the scalar `-(k / d)`, `d` the dimension of the carrier. -/
theorem sqSum_eq_of_basis {k : ℕ}
    (e : Fin k → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) :
    sqSum e = (-(k : ℝ) / (L.repDim : ℝ)) •
      (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
  have hschur : (carrierRangeRep L).IsSchurIrreducible :=
    (carrierRangeRep_subspaceIrred L).toIsSchurIrreducible
  obtain ⟨c, hc⟩ := hschur (sqSum e) (fun h ↦ by
    have hconj := sqSum_conj e he hspan h.2
    have hh1 : h.1.1ᴴ * h.1.1 = 1 := unitary_conjTranspose_mul_self h.1
    change h.1.1 * sqSum e = sqSum e * h.1.1
    calc h.1.1 * sqSum e = h.1.1 * sqSum e * (h.1.1ᴴ * h.1.1) := by rw [hh1, Matrix.mul_one]
      _ = h.1.1 * sqSum e * h.1.1ᴴ * h.1.1 := by simp only [Matrix.mul_assoc]
      _ = sqSum e * h.1.1 := by rw [hconj])
  have hterm : ∀ a, Matrix.trace ((e a).1 * (e a).1) = -1 := by
    intro a
    have hskew : (e a).1ᴴ = -(e a).1 := (e a).2.1
    have h1 : (e a).1 * (e a).1 = -((e a).1ᴴ * (e a).1) := by
      rw [hskew, Matrix.neg_mul, neg_neg]
    rw [h1, Matrix.trace_neg, trace_conjTranspose_mul_self_eq, frobInner_self_eq_frobNorm_sq,
      he.1 a]
    norm_num
  have htr : Matrix.trace (sqSum e) = -(k : ℂ) := by
    unfold sqSum
    rw [Matrix.trace_sum, Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    simp
  have hd : (L.repDim : ℂ) ≠ 0 := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : L.repDim ≠ 0)
  have h2 : Matrix.trace (sqSum e) = c * (L.repDim : ℂ) := by
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [htr] at h2
  have hcval : c = ((-(k : ℝ) / (L.repDim : ℝ) : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination -h2
  rw [hc, hcval]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- **KF2.**  For the kernel's basis: `Σ_a e_a · e_a = -(k / d) · 1`, `k` the dimension of the
Lie algebra and `d` the dimension of the carrier. -/
theorem sqSum_canonical_eq :
    sqSum (canonicalLieBasis L) = (-(lieDim L : ℝ) / (L.repDim : ℝ)) •
      (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
  sqSum_eq_of_basis L (canonicalLieBasis L) (isFrobOrthonormal_canonicalLieBasis L)
    (span_canonicalLieBasis L)

end CarrierCasimir

/-! ## 4. The range: its plaquette function as a trace, and its one-parameter subgroups -/

section Range

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- The tangent space of the matrix range of the carrier. -/
abbrev rangeTangent : Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
  lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- The pairing of a matrix with a member of the range: `Re tr (A · V)`. -/
def trPair (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V : carrierRange L) : ℝ :=
  (Matrix.trace (A * V.1.1)).re

theorem matrixPlaq_eq_trPair (V : carrierRange L) : matrixPlaq L V = trPair L 1 V := by
  unfold trPair
  rw [Matrix.one_mul]
  rfl

theorem trPair_sum {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V : carrierRange L) :
    trPair L (∑ a ∈ s, A a) V = ∑ a ∈ s, trPair L (A a) V := by
  unfold trPair
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem trPair_smul (r : ℝ) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (V : carrierRange L) : trPair L (r • A) V = r * trPair L A V := by
  unfold trPair
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem continuous_trPair (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    Continuous (trPair L A) := by
  change Continuous fun V : carrierRange L ↦ (Matrix.trace (A * V.1.1)).re
  refine Complex.continuous_re.comp ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact continuous_const.mul ((carrierRangeRep L).ρ_cont j i)

/-- The sum of the norms of the entries of a matrix. -/
def entrySum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

/-- The pairing with a member of the range is at most the entry sum of the matrix: every entry
of a unitary matrix has norm at most one. -/
theorem abs_trPair_le (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V : carrierRange L) :
    |trPair L A V| ≤ entrySum A := by
  unfold trPair entrySum
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  have h1 : ‖V.1.1 j i‖ ≤ 1 := entry_norm_bound_of_unitary V.1.2 j i
  calc ‖A i j‖ * ‖V.1.1 j i‖ ≤ ‖A i j‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖A i j‖ := mul_one _

/-- The one-parameter subgroup of the range along a vector of its tangent space. -/
def oneParam (X : rangeTangent L) (t : ℝ) : carrierRange L :=
  ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩

theorem oneParam_zero (X : rangeTangent L) : oneParam L X 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • X.1) = 1
  rw [zero_smul, NormedSpace.exp_zero]

theorem oneParam_add (X : rangeTangent L) (a b : ℝ) :
    oneParam L X (a + b) = oneParam L X a * oneParam L X b := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp ((a + b) • X.1) =
    NormedSpace.exp (a • X.1) * NormedSpace.exp (b • X.1)
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X.1).smul_left a).smul_right b)

/-- **The derivative of the pairing along a one-parameter subgroup.** -/
theorem hasDerivAt_trPair (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V : carrierRange L)
    (X : rangeTangent L) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ trPair L A (V * oneParam L X t))
      (trPair L (X.1 * A) (V * oneParam L X τ)) τ := by
  have h := hasDerivAt_re_trace_mul_exp (A * V.1.1) X.1 τ
  have hfun : (fun t : ℝ ↦ trPair L A (V * oneParam L X t)) =
      fun t : ℝ ↦ (Matrix.trace (A * V.1.1 * NormedSpace.exp (t • X.1))).re := by
    funext t
    change (Matrix.trace (A * (V.1.1 * NormedSpace.exp (t • X.1)))).re = _
    rw [Matrix.mul_assoc]
  have hval : trPair L (X.1 * A) (V * oneParam L X τ) =
      (Matrix.trace (X.1 * (A * V.1.1) * NormedSpace.exp (τ • X.1))).re := by
    change (Matrix.trace (X.1 * A * (V.1.1 * NormedSpace.exp (τ • X.1)))).re = _
    simp only [Matrix.mul_assoc]
  rw [hfun, hval]
  exact h

end Range

/-! ## 5. The shape of a plaquette of a link under a class function, with continuity -/

/-- Multiplying a link by the identity changes nothing. -/
theorem linkMul_one_eq {G' : Type*} [Group G'] {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (U : Link4D N → G') : linkMul e₀ (1 : G') U = U := by
  funext e
  unfold linkMul
  split_ifs <;> simp

section Shape

variable {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **The shape of a plaquette of a link under a class function.**  On a box with every side at
least two, for a function `s` of the group that is invariant under conjugation and under the
inverse, the value of `s` at the holonomy of a plaquette of the link `e₀`, at the configuration
whose link `e₀` is multiplied on the left by `g`, is `s (V U * g)`, with `V` a continuous
function of the configuration that does not depend on `g`. -/
theorem class_shape (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e₀) {s : G' → ℝ}
    (hconj : ∀ h u : G', s (h * u * h⁻¹) = s u) (hinv : ∀ u : G', s u⁻¹ = s u) :
    ∃ V : (Link4D N → G') → G', Continuous V ∧
      ∀ (U : Link4D N → G') (g : G'),
        s (plaquetteHolonomy4D (linkMul e₀ g U) p) = s (V U * g) := by
  have hcomm : ∀ a b : G', s (a * b) = s (b * a) := fun a b ↦ by
    have h := hconj b (a * b)
    rw [show b * (a * b) * b⁻¹ = b * a by group] at h
    exact h.symm
  have hplus : ∀ P g Q : G', s (P * g * Q) = s (Q * P * g) := fun P g Q ↦
    (hcomm (P * g) Q).trans (congrArg s (mul_assoc Q P g).symm)
  have hminus : ∀ P g Q : G', s (P * g⁻¹ * Q) = s ((Q * P)⁻¹ * g) := fun P g Q ↦ by
    calc s (P * g⁻¹ * Q) = s ((P * g⁻¹ * Q)⁻¹) := (hinv _).symm
      _ = s (Q⁻¹ * g * P⁻¹) := congrArg s (by group)
      _ = s (P⁻¹ * (Q⁻¹ * g)) := hcomm _ _
      _ = s ((Q * P)⁻¹ * g) := congrArg s (by group)
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hμν
  have hxμ : shiftSite4D x μ ≠ x := shiftSite4D_ne_self x μ (by have := hN μ; omega)
  have hxν : shiftSite4D x ν ≠ x := shiftSite4D_ne_self x ν (by have := hN ν; omega)
  unfold linkStaplePlaquettes at hp
  have hp' : ((x, μ) : Link4D N) = e₀ ∨ ((shiftSite4D x μ, ν) : Link4D N) = e₀ ∨
      ((shiftSite4D x ν, μ) : Link4D N) = e₀ ∨ ((x, ν) : Link4D N) = e₀ :=
    (Finset.mem_filter.mp hp).2
  rcases hp' with h | h | h | h
  · subst h
    refine ⟨fun U ↦ plaquetteHolonomy4D U (x, ⟨(μ, ν), hμν⟩),
      continuous_plaquetteHolonomy4D G' _, fun U g ↦ ?_⟩
    rw [plaquetteHolonomy4D_linkMul U g x μ ν hμν hxν]
    exact hcomm _ _
  · subst h
    have h1 : ((x, μ) : Link4D N) ≠ (shiftSite4D x μ, ν) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have h3 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (shiftSite4D x μ, ν) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have h4 : ((x, ν) : Link4D N) ≠ (shiftSite4D x μ, ν) :=
      fun h ↦ hxμ (Prod.ext_iff.mp h).1.symm
    refine ⟨fun U ↦ U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹ *
        U (x, μ),
      (((continuous_apply (shiftSite4D x μ, ν)).mul
        (continuous_apply (shiftSite4D x ν, μ)).inv).mul
          (continuous_apply (x, ν)).inv).mul (continuous_apply (x, μ)), fun U g ↦ ?_⟩
    have key : plaquetteHolonomy4D (linkMul (shiftSite4D x μ, ν) g U) (x, ⟨(μ, ν), hμν⟩) =
        U (x, μ) * g *
          (U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) := by
      simp only [plaquetteHolonomy4D, linkMul, h1, h3, h4, ↓reduceIte]
      group
    rw [key]
    exact hplus _ _ _
  · subst h
    have h1 : ((x, μ) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hxν (Prod.ext_iff.mp h).1.symm
    have h2 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have h4 : ((x, ν) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    refine ⟨fun U ↦ ((U (x, ν))⁻¹ *
        (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹))⁻¹,
      ((continuous_apply (x, ν)).inv.mul
        (((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
          (continuous_apply (shiftSite4D x ν, μ)).inv)).inv, fun U g ↦ ?_⟩
    have key : plaquetteHolonomy4D (linkMul (shiftSite4D x ν, μ) g U) (x, ⟨(μ, ν), hμν⟩) =
        U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * g⁻¹ *
          (U (x, ν))⁻¹ := by
      simp only [plaquetteHolonomy4D, linkMul, h1, h2, h4, ↓reduceIte]
      group
    rw [key]
    exact hminus _ _ _
  · subst h
    have h1 : ((x, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
    have h2 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (x, ν) :=
      fun h ↦ hxμ (Prod.ext_iff.mp h).1
    have h3 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (x, ν) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    refine ⟨fun U ↦ (1 * plaquetteHolonomy4D U (x, ⟨(μ, ν), hμν⟩))⁻¹,
      (continuous_const.mul (continuous_plaquetteHolonomy4D G' _)).inv, fun U g ↦ ?_⟩
    have key : plaquetteHolonomy4D (linkMul (x, ν) g U) (x, ⟨(μ, ν), hμν⟩) =
        plaquetteHolonomy4D U (x, ⟨(μ, ν), hμν⟩) * g⁻¹ * 1 := by
      simp only [plaquetteHolonomy4D, linkMul, h1, h2, h3, ↓reduceIte]
      group
    rw [key]
    exact hminus _ _ _

end Shape

/-! ## 6. The derivatives of a plaquette of a link along a one-parameter subgroup -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The derivative, at the identity, of the plaquette function of `p` along the one-parameter
subgroup of `X` acting on the link `e₀`. -/
def plaqD1 (X : rangeTangent L) (e₀ : Link4D N) (p : Plaquette4D N)
    (U : Link4D N → carrierRange L) : ℝ :=
  deriv (fun τ : ℝ ↦ matrixPlaq L
    (plaquetteHolonomy4D (linkMul e₀ (oneParam L X τ) U) p)) 0

/-- The second derivative, at the identity, along the same one-parameter subgroup. -/
def plaqD2 (X : rangeTangent L) (e₀ : Link4D N) (p : Plaquette4D N)
    (U : Link4D N → carrierRange L) : ℝ :=
  deriv (fun τ : ℝ ↦ plaqD1 L X e₀ p (linkMul e₀ (oneParam L X τ) U)) 0

/-- **The plaquette of a link along a one-parameter subgroup, in closed form.**  There is a
continuous function `V` of the configuration, with `s (V U) = s (U_p)`, such that along every
one-parameter subgroup the plaquette function, its first derivative and its second derivative
are the pairings of `1`, `X` and `X · X` with `V U · exp (t X)`. -/
theorem exists_plaq_form (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) :
    ∃ V : (Link4D N → carrierRange L) → carrierRange L, Continuous V ∧
      (∀ U, matrixPlaq L (V U) = matrixPlaq L (plaquetteHolonomy4D U p)) ∧
      ∀ (X : rangeTangent L) (U : Link4D N → carrierRange L) (t : ℝ),
        HasDerivAt (fun τ : ℝ ↦ matrixPlaq L
            (plaquetteHolonomy4D (linkMul e₀ (oneParam L X τ) U) p))
          (trPair L X.1 (V U * oneParam L X t)) t ∧
        plaqD1 L X e₀ p (linkMul e₀ (oneParam L X t) U) =
          trPair L X.1 (V U * oneParam L X t) ∧
        HasDerivAt (fun τ : ℝ ↦ plaqD1 L X e₀ p (linkMul e₀ (oneParam L X τ) U))
          (trPair L (X.1 * X.1) (V U * oneParam L X t)) t ∧
        plaqD2 L X e₀ p (linkMul e₀ (oneParam L X t) U) =
          trPair L (X.1 * X.1) (V U * oneParam L X t) := by
  obtain ⟨V, hVc, hV⟩ := class_shape hN e₀ hp (s := matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u)
    (fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u)
  refine ⟨V, hVc, fun U ↦ ?_, fun X U t ↦ ?_⟩
  · have h := hV U 1
    rw [linkMul_one_eq, mul_one] at h
    exact h.symm
  · have hfun : ∀ W : Link4D N → carrierRange L,
        (fun τ : ℝ ↦ matrixPlaq L (plaquetteHolonomy4D (linkMul e₀ (oneParam L X τ) W) p)) =
          fun τ : ℝ ↦ trPair L 1 (V W * oneParam L X τ) := fun W ↦ by
      funext τ
      rw [hV W, matrixPlaq_eq_trPair]
    have hd1 : ∀ (W : Link4D N → carrierRange L) (σ : ℝ),
        HasDerivAt (fun τ : ℝ ↦ matrixPlaq L
            (plaquetteHolonomy4D (linkMul e₀ (oneParam L X τ) W) p))
          (trPair L X.1 (V W * oneParam L X σ)) σ := fun W σ ↦ by
      rw [hfun W]
      have h := hasDerivAt_trPair L 1 (V W) X σ
      rwa [Matrix.mul_one] at h
    have hD1 : ∀ σ : ℝ, plaqD1 L X e₀ p (linkMul e₀ (oneParam L X σ) U) =
        trPair L X.1 (V U * oneParam L X σ) := fun σ ↦ by
      unfold plaqD1
      have hcomp : (fun τ : ℝ ↦ matrixPlaq L (plaquetteHolonomy4D
          (linkMul e₀ (oneParam L X τ) (linkMul e₀ (oneParam L X σ) U)) p)) =
          fun τ : ℝ ↦ (fun ρ : ℝ ↦ matrixPlaq L (plaquetteHolonomy4D
            (linkMul e₀ (oneParam L X ρ) U) p)) (τ + σ) := by
        funext τ
        change _ = matrixPlaq L
          (plaquetteHolonomy4D (linkMul e₀ (oneParam L X (τ + σ)) U) p)
        rw [LinkForceSchwingerDyson4D.linkMul_linkMul, ← oneParam_add]
      rw [hcomp]
      have h := (hd1 U (0 + σ)).comp_add_const 0 σ
      rw [zero_add] at h
      exact h.deriv
    have hd2 : ∀ σ : ℝ,
        HasDerivAt (fun τ : ℝ ↦ plaqD1 L X e₀ p (linkMul e₀ (oneParam L X τ) U))
          (trPair L (X.1 * X.1) (V U * oneParam L X σ)) σ := fun σ ↦ by
      have hf : (fun τ : ℝ ↦ plaqD1 L X e₀ p (linkMul e₀ (oneParam L X τ) U)) =
          fun τ : ℝ ↦ trPair L X.1 (V U * oneParam L X τ) := funext hD1
      rw [hf]
      exact hasDerivAt_trPair L X.1 (V U) X σ
    refine ⟨hd1 U t, hD1 t, hd2 t, ?_⟩
    unfold plaqD2
    have hcomp : (fun τ : ℝ ↦ plaqD1 L X e₀ p
        (linkMul e₀ (oneParam L X τ) (linkMul e₀ (oneParam L X t) U))) =
        fun τ : ℝ ↦ (fun ρ : ℝ ↦ plaqD1 L X e₀ p (linkMul e₀ (oneParam L X ρ) U)) (τ + t) := by
      funext τ
      change _ = plaqD1 L X e₀ p (linkMul e₀ (oneParam L X (τ + t)) U)
      rw [LinkForceSchwingerDyson4D.linkMul_linkMul, ← oneParam_add]
    rw [hcomp]
    have h := (hd2 (0 + t)).comp_add_const 0 t
    rw [zero_add] at h
    exact h.deriv

/-- The closed form at the configuration itself. -/
theorem exists_plaq_form_zero (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) :
    ∃ V : (Link4D N → carrierRange L) → carrierRange L, Continuous V ∧
      (∀ U, matrixPlaq L (V U) = matrixPlaq L (plaquetteHolonomy4D U p)) ∧
      ∀ (X : rangeTangent L) (U : Link4D N → carrierRange L),
        plaqD1 L X e₀ p U = trPair L X.1 (V U) ∧
        plaqD2 L X e₀ p U = trPair L (X.1 * X.1) (V U) := by
  obtain ⟨V, hVc, hV0, hV⟩ := exists_plaq_form L hN e₀ hp
  refine ⟨V, hVc, hV0, fun X U ↦ ?_⟩
  obtain ⟨-, h1, -, h2⟩ := hV X U 0
  rw [oneParam_zero, linkMul_one_eq, mul_one] at h1 h2
  exact ⟨h1, h2⟩

theorem continuous_plaqD1 (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) (X : rangeTangent L) :
    Continuous (plaqD1 L X e₀ p) := by
  obtain ⟨V, hVc, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  have hf : plaqD1 L X e₀ p = fun U ↦ trPair L X.1 (V U) := funext fun U ↦ (hV X U).1
  rw [hf]
  exact (continuous_trPair L X.1).comp hVc

theorem continuous_plaqD2 (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) (X : rangeTangent L) :
    Continuous (plaqD2 L X e₀ p) := by
  obtain ⟨V, hVc, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  have hf : plaqD2 L X e₀ p = fun U ↦ trPair L (X.1 * X.1) (V U) :=
    funext fun U ↦ (hV X U).2
  rw [hf]
  exact (continuous_trPair L (X.1 * X.1)).comp hVc

theorem abs_plaqD1_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) (X : rangeTangent L)
    (U : Link4D N → carrierRange L) : |plaqD1 L X e₀ p U| ≤ entrySum X.1 := by
  obtain ⟨V, -, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  rw [(hV X U).1]
  exact abs_trPair_le L X.1 (V U)

theorem abs_plaqD2_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) (X : rangeTangent L)
    (U : Link4D N → carrierRange L) : |plaqD2 L X e₀ p U| ≤ entrySum (X.1 * X.1) := by
  obtain ⟨V, -, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  rw [(hV X U).2]
  exact abs_trPair_le L (X.1 * X.1) (V U)

/-! ## 7. KF3: the force identity -/

/-- The sum of the plaquette function over the plaquettes of a link. -/
def stapleSumRange (e₀ : Link4D N) (U : Link4D N → carrierRange L) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N e₀, matrixPlaq L (plaquetteHolonomy4D U p)

/-- The force at a link along a tangent vector: the derivative of the staple sum along the
one-parameter subgroup of `X` acting on the link. -/
def linkForceAlong (X : rangeTangent L) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N e₀, plaqD1 L X e₀ p U

/-- The second derivative of the staple sum along the same one-parameter subgroup. -/
def linkCurvAlong (X : rangeTangent L) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N e₀, plaqD2 L X e₀ p U

theorem continuous_stapleSumRange (e₀ : Link4D N) : Continuous (stapleSumRange L e₀) := by
  unfold stapleSumRange
  exact continuous_finsetSum _ fun p _ ↦
    (continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D (carrierRange L) p)

theorem continuous_linkForceAlong (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) : Continuous (linkForceAlong L X e₀) := by
  unfold linkForceAlong
  exact continuous_finsetSum _ fun p hp ↦ continuous_plaqD1 L hN e₀ hp X

theorem continuous_linkCurvAlong (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) : Continuous (linkCurvAlong L X e₀) := by
  unfold linkCurvAlong
  exact continuous_finsetSum _ fun p hp ↦ continuous_plaqD2 L hN e₀ hp X

/-- **The force identity along one tangent vector.**  On a box with every side at least two,
at every link, every real `β` and every vector `X` of the tangent space:
`E[second derivative] + β · E[force ^ 2] = 0`. -/
theorem force_identity_along (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ)
    (X : rangeTangent L) :
    ymExpect4D (carrierRange L) (matrixPlaq L) β N (linkCurvAlong L X e₀) +
      β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceAlong L X e₀ U ^ 2) = 0 := by
  have hs := continuous_matrixPlaq L
  have hFc := continuous_linkForceAlong L hN e₀ X
  have hCc := continuous_linkCurvAlong L hN e₀ X
  have hFd : ∀ (U : Link4D N → carrierRange L) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ∃ dFt : ℝ,
        HasDerivAt (fun τ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U)) dFt t ∧
        |dFt| ≤ ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum (X.1 * X.1) ∧
        (t = 0 → dFt = linkCurvAlong L X e₀ U) := by
    intro U t _
    refine ⟨linkCurvAlong L X e₀ (linkMul e₀ (oneParam L X t) U), ?_, ?_, ?_⟩
    · unfold linkForceAlong linkCurvAlong
      refine HasDerivAt.fun_sum fun p hp ↦ ?_
      obtain ⟨V, -, -, hV⟩ := exists_plaq_form L hN e₀ hp
      obtain ⟨-, -, h3, h4⟩ := hV X U t
      rw [h4]
      exact h3
    · unfold linkCurvAlong
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ linkStaplePlaquettes N e₀,
            |plaqD2 L X e₀ p (linkMul e₀ (oneParam L X t) U)|
          ≤ ∑ _p ∈ linkStaplePlaquettes N e₀, entrySum (X.1 * X.1) :=
            Finset.sum_le_sum fun p hp ↦ abs_plaqD2_le L hN e₀ hp X _
        _ = ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum (X.1 * X.1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    · intro h0
      rw [h0, oneParam_zero, linkMul_one_eq]
  have hsd : ∀ (U : Link4D N → carrierRange L) (p : Plaquette4D N),
      p ∈ linkStaplePlaquettes N e₀ → ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ∃ dst : ℝ, HasDerivAt (fun τ ↦ matrixPlaq L
          (plaquetteHolonomy4D (linkMul e₀ (oneParam L X τ) U) p)) dst t ∧
        |dst| ≤ entrySum X.1 ∧ (t = 0 → dst = plaqD1 L X e₀ p U) := by
    intro U p hp t _
    obtain ⟨V, -, -, hV⟩ := exists_plaq_form L hN e₀ hp
    obtain ⟨h1, h2, -, -⟩ := hV X U t
    refine ⟨plaqD1 L X e₀ p (linkMul e₀ (oneParam L X t) U), ?_,
      abs_plaqD1_le L hN e₀ hp X _, ?_⟩
    · rw [h2]
      exact h1
    · intro h0
      rw [h0, oneParam_zero, linkMul_one_eq]
  have hSD := ymExpect4D_linkMul_schwingerDyson_infinitesimal (carrierRange L) (N := N) hs β e₀
    (oneParam L X) (oneParam_zero L X) hFc hCc
    (fun p U ↦ plaqD1 L X e₀ p U)
    (fun p hp ↦ continuous_plaqD1 L hN e₀ hp X)
    one_pos hFd hsd
    (fun t ↦ (continuous_wilsonBoltzmann4D (carrierRange L) hs β).mul
      ((hFc.comp (LinkForceSchwingerDyson4D.continuous_linkMul_config e₀ (oneParam L X t))).mul
        (Real.continuous_exp.comp
          (LinkForceSchwingerDyson4D.continuous_linkMulDeltaAction_config hs β e₀
            (oneParam L X t)))))
  have hfun : (fun U : Link4D N → carrierRange L ↦ linkCurvAlong L X e₀ U +
      linkForceAlong L X e₀ U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, plaqD1 L X e₀ p U)) =
      fun U ↦ linkCurvAlong L X e₀ U + β * linkForceAlong L X e₀ U ^ 2 := by
    funext U
    have hq : ∑ p ∈ linkStaplePlaquettes N e₀, plaqD1 L X e₀ p U = linkForceAlong L X e₀ U :=
      rfl
    rw [hq]
    ring
  have hSD' : ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (fun U ↦ linkCurvAlong L X e₀ U + β * linkForceAlong L X e₀ U ^ 2) = 0 := by
    rw [← hfun]
    exact hSD
  have h1 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (fun U ↦ linkCurvAlong L X e₀ U + β * linkForceAlong L X e₀ U ^ 2) =
        ymExpect4D (carrierRange L) (matrixPlaq L) β N (linkCurvAlong L X e₀) +
          ymExpect4D (carrierRange L) (matrixPlaq L) β N
            (fun U ↦ β * linkForceAlong L X e₀ U ^ 2) :=
    ymExpect4D_add (carrierRange L) hs β N hCc (continuous_const.mul (hFc.pow 2))
  have h2 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (fun U ↦ β * linkForceAlong L X e₀ U ^ 2) =
        β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ linkForceAlong L X e₀ U ^ 2) :=
    ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N β
      (fun U ↦ linkForceAlong L X e₀ U ^ 2)
  rw [h1, h2] at hSD'
  exact hSD'

/-- The second derivatives along the kernel's basis sum to the scalar of KF2 times the staple
sum. -/
theorem sum_linkCurvAlong (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) :
    ∑ a, linkCurvAlong L (canonicalLieBasis L a) e₀ U =
      -((lieDim L : ℝ) / (L.repDim : ℝ)) * stapleSumRange L e₀ U := by
  unfold linkCurvAlong stapleSumRange
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨V, -, hV0, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  have h1 : ∀ a, plaqD2 L (canonicalLieBasis L a) e₀ p U =
      trPair L ((canonicalLieBasis L a).1 * (canonicalLieBasis L a).1) (V U) :=
    fun a ↦ (hV _ U).2
  have hsq : (∑ a, (canonicalLieBasis L a).1 * (canonicalLieBasis L a).1) =
      sqSum (canonicalLieBasis L) := rfl
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a, ← trPair_sum, hsq, sqSum_canonical_eq, trPair_smul,
    ← matrixPlaq_eq_trPair, hV0 U]
  ring

/-- **KF3, THE FORCE IDENTITY FOR EVERY SIMPLE GROUP OF THE TARGET.**  On a box with every side
at least two, at every link and every real `β`:
`β · Σ_a E[(force along e_a) ^ 2] = (k / d) · E[staple sum]`, with `e` the kernel's basis of
the Lie algebra of the matrix range, `k` its dimension and `d` the dimension of the carrier. -/
theorem force_identity (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ) :
    β * ∑ a, ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2) =
      ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀) := by
  have hs := continuous_matrixPlaq L
  have hsum : ∑ a, ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (linkCurvAlong L (canonicalLieBasis L a) e₀) =
        -((lieDim L : ℝ) / (L.repDim : ℝ)) *
          ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀) := by
    rw [← Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun a ↦ linkCurvAlong L (canonicalLieBasis L a) e₀)
      (fun a _ ↦ continuous_linkCurvAlong L hN e₀ _)]
    have hf : (fun U : Link4D N → carrierRange L ↦
        ∑ a, linkCurvAlong L (canonicalLieBasis L a) e₀ U) =
        fun U ↦ -((lieDim L : ℝ) / (L.repDim : ℝ)) * stapleSumRange L e₀ U :=
      funext fun U ↦ sum_linkCurvAlong L hN e₀ U
    rw [hf]
    exact ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N _ _
  have htot : ∑ a, (ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (linkCurvAlong L (canonicalLieBasis L a) e₀) +
        β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ force_identity_along L hN e₀ β _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at htot
  linarith

/-! ## 8. KF4: the force is bounded by the deficit of the plaquettes of the link -/

/-- The Frobenius form of a skew matrix with `1 - W` is the real part of the trace of the
product. -/
theorem frobInner_skew_one_sub {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (W : Matrix (Fin d) (Fin d) ℂ) :
    frobInner X (1 - W) = (Matrix.trace (X * W)).re := by
  unfold frobInner
  rw [hX, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, neg_sub, Matrix.trace_sub,
    Complex.sub_re, re_trace_eq_zero_of_skew hX, sub_zero]

/-- **KF4 at one plaquette.**  The squares of the first derivatives along the kernel's basis
sum to at most twice the deficit of the plaquette. -/
theorem sum_plaqD1_sq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e₀) (U : Link4D N → carrierRange L) :
    ∑ a, plaqD1 L (canonicalLieBasis L a) e₀ p U ^ 2 ≤
      2 * ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p)) := by
  obtain ⟨V, -, hV0, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  have h1 : ∀ a, plaqD1 L (canonicalLieBasis L a) e₀ p U =
      frobInner (canonicalLieBasis L a).1 (1 - (V U).1.1) := fun a ↦ by
    rw [(hV _ U).1, frobInner_skew_one_sub (canonicalLieBasis L a).2.1]
    rfl
  rw [Finset.sum_congr rfl fun a _ ↦ by rw [h1 a]]
  refine (bessel_frob (canonicalLieBasis L) (isFrobOrthonormal_canonicalLieBasis L) _).trans ?_
  have hdef := unitaryDefect_eq_half_frobNorm_sub_sq (V U).1
  have hud : unitaryDefect (V U).1 = (L.repDim : ℝ) - matrixPlaq L (V U) := rfl
  rw [frobInner_self_eq_frobNorm_sq, ← hV0 U, ← hud, hdef]
  linarith

/-- **KF4.**  On a box with every side at least two, pointwise:
`Σ_a (force along e_a) ^ 2 ≤ 12 · Σ_p (d - s (U_p))` over the six plaquettes of the link. -/
theorem sum_linkForceAlong_sq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) :
    ∑ a, linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2 ≤
      12 * ∑ p ∈ linkStaplePlaquettes N e₀,
        ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p)) := by
  have hcard : ((linkStaplePlaquettes N e₀).card : ℝ) = 6 := by
    rw [card_linkStaplePlaquettes hN e₀]
    norm_num
  calc ∑ a, linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2
      ≤ ∑ a, 6 * ∑ p ∈ linkStaplePlaquettes N e₀,
          plaqD1 L (canonicalLieBasis L a) e₀ p U ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have h := sq_sum_le_card_mul_sum_sq (s := linkStaplePlaquettes N e₀)
          (f := fun p ↦ plaqD1 L (canonicalLieBasis L a) e₀ p U)
        rw [hcard] at h
        exact h
    _ = 6 * ∑ p ∈ linkStaplePlaquettes N e₀,
          ∑ a, plaqD1 L (canonicalLieBasis L a) e₀ p U ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 6 * ∑ p ∈ linkStaplePlaquettes N e₀,
          2 * ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p hp ↦ sum_plaqD1_sq_le L hN e₀ hp U) (by norm_num)
    _ = 12 * ∑ p ∈ linkStaplePlaquettes N e₀,
          ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p)) := by
        rw [← Finset.mul_sum]
        ring

/-! ## 9. KF5: the floor of the mean deficit -/

/-- The deficit of the plaquettes of a link. -/
def stapleDeficitRange (e₀ : Link4D N) (U : Link4D N → carrierRange L) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N e₀,
    ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))

theorem continuous_stapleDeficitRange (e₀ : Link4D N) :
    Continuous (stapleDeficitRange L e₀) := by
  unfold stapleDeficitRange
  exact continuous_finsetSum _ fun p _ ↦ continuous_const.sub
    ((continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D (carrierRange L) p))

/-- **From an identity of the forces and the pointwise bound to the floor.**  On a box with
every side at least two, for a real `b ≥ 0` and a coupling `β`: the identity
`b · Σ_a E[(force along e_a) ^ 2] = (k / d) · E[staple sum]` of the expectations at `β`, with
the pointwise bound `Σ_a (force along e_a) ^ 2 ≤ 12 · deficit`, gives
`6 k d / (12 d b + k) ≤ E[deficit of the plaquettes of the link]`.  The force identity is the
case `b = β`. -/
theorem stapleDeficit_floor_of_identity (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {β b : ℝ}
    (hb : 0 ≤ b)
    (hid : b * ∑ a, ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2) =
      ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀))
    (hpt : ∀ U : Link4D N → carrierRange L,
      ∑ a, linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2 ≤
        12 * stapleDeficitRange L e₀ U) :
    6 * (lieDim L : ℝ) * (L.repDim : ℝ) / (12 * (L.repDim : ℝ) * b + (lieDim L : ℝ)) ≤
      ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleDeficitRange L e₀) := by
  have hs := continuous_matrixPlaq L
  have hd : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hk : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  set D := ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleDeficitRange L e₀) with hD
  -- the staple sum is six times the dimension minus the deficit
  have hpoint : ∀ U : Link4D N → carrierRange L,
      stapleSumRange L e₀ U = 6 * (L.repDim : ℝ) - stapleDeficitRange L e₀ U := by
    intro U
    unfold stapleSumRange stapleDeficitRange
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_linkStaplePlaquettes hN e₀, nsmul_eq_mul]
    push_cast
    ring
  have hS : ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀) =
      6 * (L.repDim : ℝ) - D := by
    have hf : stapleSumRange L e₀ =
        fun U ↦ (fun _ : Link4D N → carrierRange L ↦ 6 * (L.repDim : ℝ)) U -
          stapleDeficitRange L e₀ U := funext hpoint
    rw [hf, ymExpect4D_sub (carrierRange L) hs β N continuous_const
      (continuous_stapleDeficitRange L e₀), ymExpect4D_const (carrierRange L) hs β N]
  -- the forces are bounded by the deficit
  have hF : ∑ a, ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (fun U ↦ linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2) ≤ 12 * D := by
    rw [← Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun a U ↦ linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2)
      (fun a _ ↦ (continuous_linkForceAlong L hN e₀ _).pow 2)]
    have h12 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ 12 * stapleDeficitRange L e₀ U) = 12 * D :=
      ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N 12 _
    rw [← h12]
    refine ymExpect4D_mono (carrierRange L) hs β N
      (continuous_finsetSum _ fun a _ ↦ (continuous_linkForceAlong L hN e₀ _).pow 2)
      (continuous_const.mul (continuous_stapleDeficitRange L e₀)) fun U ↦ ?_
    exact hpt U
  rw [hS] at hid
  have hmain : (lieDim L : ℝ) / (L.repDim : ℝ) * (6 * (L.repDim : ℝ) - D) ≤ 12 * b * D := by
    rw [← hid]
    nlinarith [mul_le_mul_of_nonneg_left hF hb]
  rw [div_le_iff₀ (by positivity)]
  have hmul : (lieDim L : ℝ) * (6 * (L.repDim : ℝ) - D) ≤ 12 * b * D * (L.repDim : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hmain hd.le
    have hcancel : (lieDim L : ℝ) / (L.repDim : ℝ) * (6 * (L.repDim : ℝ) - D) *
        (L.repDim : ℝ) = (lieDim L : ℝ) * (6 * (L.repDim : ℝ) - D) := by
      field_simp
    rw [hcancel] at h
    exact h
  nlinarith [hmul]

/-- **KF5, THE FLOOR OF THE DEFICIT OF THE PLAQUETTES OF A LINK.**  On a box with every side at
least two, at every link and every `β ≥ 0`:
`6 k d / (12 d β + k) ≤ E[Σ_{p ∋ e₀} (d - s (U_p))]`. -/
theorem stapleDeficit_floor (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {β : ℝ}
    (hβ : 0 ≤ β) :
    6 * (lieDim L : ℝ) * (L.repDim : ℝ) / (12 * (L.repDim : ℝ) * β + (lieDim L : ℝ)) ≤
      ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleDeficitRange L e₀) :=
  stapleDeficit_floor_of_identity L hN e₀ hβ (force_identity L hN e₀ β)
    (sum_linkForceAlong_sq_le L hN e₀)

/-- **KF5, summed over the links.**  Four times the mean of the total deficit is at least the
number of links times the floor: the mean deficit of a plaquette is at least
`k d / (12 d β + k)`. -/
theorem mean_deficit_floor (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β : ℝ} (hβ : 0 ≤ β) :
    (Fintype.card (Link4D N) : ℝ) *
        (6 * (lieDim L : ℝ) * (L.repDim : ℝ) /
          (12 * (L.repDim : ℝ) * β + (lieDim L : ℝ))) ≤
      4 * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ ∑ p : Plaquette4D N,
          ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))) := by
  have hs := continuous_matrixPlaq L
  have hpt : ∀ U : Link4D N → carrierRange L,
      ∑ e₀ : Link4D N, stapleDeficitRange L e₀ U =
        4 * ∑ p : Plaquette4D N,
          ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p)) := fun U ↦
    LinkForceSchwingerDyson4D.sum_staple_eq_four_mul hN
      (fun p ↦ (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))
  have hsum : ∑ e₀ : Link4D N,
      ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleDeficitRange L e₀) =
        4 * ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ ∑ p : Plaquette4D N,
            ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))) := by
    rw [← Peristrophe.ymExpect4D_sum hs β Finset.univ (fun e₀ ↦ stapleDeficitRange L e₀)
      (fun e₀ _ ↦ continuous_stapleDeficitRange L e₀)]
    have hf : (fun U : Link4D N → carrierRange L ↦ ∑ e₀ : Link4D N, stapleDeficitRange L e₀ U) =
        fun U ↦ 4 * ∑ p : Plaquette4D N,
          ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p)) := funext hpt
    rw [hf]
    exact ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N 4 _
  rw [← hsum]
  calc (Fintype.card (Link4D N) : ℝ) *
        (6 * (lieDim L : ℝ) * (L.repDim : ℝ) /
          (12 * (L.repDim : ℝ) * β + (lieDim L : ℝ)))
      = ∑ _e₀ : Link4D N, (6 * (lieDim L : ℝ) * (L.repDim : ℝ) /
          (12 * (L.repDim : ℝ) * β + (lieDim L : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ e₀ : Link4D N,
          ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleDeficitRange L e₀) :=
        Finset.sum_le_sum fun e₀ _ ↦ stapleDeficit_floor L hN e₀ hβ

/-! ## 10. The same on the group itself, by the pushforward of Haar -/

/-- **The expectation of the group is the expectation of its matrix range.**  For a continuous
function `F` of the configurations of the range, the Wilson expectation of `G`, in its own
plaquette function, of `F` at the image configuration is the Wilson expectation of the range
of `F`. -/
theorem ymExpect4D_carrierOnto (β : ℝ) {F : (Link4D N → carrierRange L) → ℝ}
    (hF : Continuous F) :
    ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ F (fun e ↦ carrierOnto L (U e))) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β N F := by
  unfold ymExpect4D
  rw [wilsonPartition4D_eq_carrierRange L β N]
  congr 1
  rw [← linkHaar4D_map_carrierOnto L N]
  have hm : Measurable (fun (U : Link4D N → G) (e : Link4D N) ↦ carrierOnto L (U e)) :=
    (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)).measurable
  have hc : Continuous (fun W : Link4D N → carrierRange L ↦
      wilsonBoltzmann4D (matrixPlaq L) β W * F W) :=
    (continuous_wilsonBoltzmann4D (carrierRange L) (continuous_matrixPlaq L) β).mul hF
  rw [MeasureTheory.integral_map hm.aemeasurable
    (by rw [linkHaar4D_map_carrierOnto L N]; exact hc.aestronglyMeasurable)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F (fun e ↦ carrierOnto L (U e)) =
    wilsonBoltzmann4D (matrixPlaq L) β (fun e ↦ carrierOnto L (U e)) *
      F (fun e ↦ carrierOnto L (U e))
  congr 1
  unfold wilsonBoltzmann4D wilsonAction4D
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_carrierOnto L U p]
  rfl

/-- **KF5 ON THE GROUP.**  For every simple group of the target, in its own plaquette function,
on every box with every side at least two and at every `β ≥ 0`: four times the mean of the
total deficit is at least the number of links times `6 k d / (12 d β + k)`. -/
theorem simple_mean_deficit_floor (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β : ℝ} (hβ : 0 ≤ β) :
    (Fintype.card (Link4D N) : ℝ) *
        (6 * (lieDim L : ℝ) * (L.repDim : ℝ) /
          (12 * (L.repDim : ℝ) * β + (lieDim L : ℝ))) ≤
      4 * ymExpect4D G L.carrier.wilsonPlaq β N
        (fun U ↦ ∑ p : Plaquette4D N,
          ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) := by
  have hF : Continuous (fun W : Link4D N → carrierRange L ↦ ∑ p : Plaquette4D N,
      ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D W p))) :=
    continuous_finsetSum _ fun p _ ↦ continuous_const.sub
      ((continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D (carrierRange L) p))
  have hT := ymExpect4D_carrierOnto L (N := N) β hF
  have hfun : (fun U : Link4D N → G ↦ ∑ p : Plaquette4D N,
      ((L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) =
      fun U ↦ (fun W : Link4D N → carrierRange L ↦ ∑ p : Plaquette4D N,
        ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D W p)))
          (fun e ↦ carrierOnto L (U e)) := by
    funext U
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_carrierOnto L U p]
    rfl
  rw [hfun, hT]
  exact mean_deficit_floor L hN hβ

end Lattice

end

end Aperanton.KillingBasisForceIdentity4D

#print axioms Aperanton.KillingBasisForceIdentity4D.hasDerivAt_re_trace_mul_exp
#print axioms Aperanton.KillingBasisForceIdentity4D.sqSum_canonical_eq
#print axioms Aperanton.KillingBasisForceIdentity4D.class_shape
#print axioms Aperanton.KillingBasisForceIdentity4D.force_identity_along
#print axioms Aperanton.KillingBasisForceIdentity4D.force_identity
#print axioms Aperanton.KillingBasisForceIdentity4D.sum_linkForceAlong_sq_le
#print axioms Aperanton.KillingBasisForceIdentity4D.stapleDeficit_floor_of_identity
#print axioms Aperanton.KillingBasisForceIdentity4D.stapleDeficit_floor
#print axioms Aperanton.KillingBasisForceIdentity4D.mean_deficit_floor
#print axioms Aperanton.KillingBasisForceIdentity4D.ymExpect4D_carrierOnto
#print axioms Aperanton.KillingBasisForceIdentity4D.simple_mean_deficit_floor
