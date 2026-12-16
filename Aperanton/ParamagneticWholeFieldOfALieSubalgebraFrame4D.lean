/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.GeneralSimpleLieParaSplit4D

/-!
# The paramagnetic matrix of the whole field in the frame of any Lie subalgebra

Namespace `Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D`. Root 1332
(`ExactCurvedWilsonHessianAndParamagneticSplit4D`) states the sum of the squares of the entries
of the paramagnetic matrix of the whole field, and its bound under a determinant, for a frame
of all traceless skew-Hermitian `d × d` matrices (`ColorFrame`). Root 1343
(`GeneralSimpleLieParaSplit4D`) states the sum over the pairs of positions of one plaquette for
the frame `F : LieSubalgebraFrame d m c_R` of any Lie subalgebra of skew-Hermitian matrices.
This module joins the two: the statements of root 1332 for the frame `F`.

A unitary matrix `V` *keeps the span* of `F` (`KeepsSpan F V`) when `V (F.T i) Vᴴ` lies in the
real span of the generators `F.T a`, for every `i`. `projLie F S = ∑ c, ⟨F.T c, S⟩ • F.T c` is
the part of `S` along the generators, and `S_p` is `unitarySinPart` of the holonomy of the
plaquette `p`.

## What it proves
* `keepsSpan_mul`, `isOrthBasisOf_neg`, `plaqFrame_isOrthBasisOf`: a product of matrices that
  keep the span keeps it; the negative of an orthonormal basis of the span is one; and if every
  matrix `U e` of a field on the links and its inverse keep the span, the generators
  transported to the base point of a plaquette from each of its four positions are an
  orthonormal basis of the span (`IsOrthBasisOf F`).
* `plaqHessPara_sq_sum_general`: on a torus with every period at least `2`, if the four
  transported frames of the plaquette `p` are orthonormal bases of the span, the sum of the
  squares of the entries of the paramagnetic matrix of `p` is
  `3 c_R * frobNormSqC (projLie F S_p)`.
* `wilsonHessMatPara_sq_sum_general`: on a torus with every period at least `3`, under the same
  hypothesis at every plaquette, the sum of the squares of the entries of the paramagnetic
  matrix of the whole field is `3 c_R * ∑ p, frobNormSqC (projLie F S_p)`.
* `wilsonHessMatPara_logDet_le_general`: under the same hypothesis, for every symmetric matrix
  `B` such that the forms of `B` and of `B` plus the paramagnetic matrix lie between `c > 0`
  and `Λ` times the sum of the squares: half the rise of the logarithm of the determinant from
  `B` to `B` plus the paramagnetic matrix is at most half the trace of `B⁻¹` times the
  paramagnetic matrix, less `3 c_R / (4 Λ²)` times `∑ p, frobNormSqC (projLie F S_p)`.
* `wilsonHessMatPara_sq_sum_of_keepsSpan`, `wilsonHessMatPara_logDet_le_of_keepsSpan`: the two
  statements for a field every matrix of which, with its inverse, keeps the span.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D

open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticBlocks
open Aperanton.ParamagneticWholeField
open Aperanton.GeneralSimpleLieParaSplit4D

noncomputable section

variable {N : Fin 4 → ℕ} {d m : ℕ} {c_R : ℝ}

/-! ## Section 1. Matrices that keep the span of the frame -/

/-- A unitary matrix keeps the span of the frame: its conjugation carries every generator into
    the real span of the generators. -/
def KeepsSpan (F : LieSubalgebraFrame d m c_R) (V : Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∀ i : Fin m, ∃ v : Fin m → ℝ, V.1 * F.T i * V.1ᴴ = ∑ a : Fin m, (v a : ℂ) • F.T a

/-- A product of two matrices that keep the span keeps the span. -/
theorem keepsSpan_mul (F : LieSubalgebraFrame d m c_R) {V W : Matrix.unitaryGroup (Fin d) ℂ}
    (hV : KeepsSpan F V) (hW : KeepsSpan F W) : KeepsSpan F (V * W) := by
  intro i
  obtain ⟨w, hw⟩ := hW i
  choose v hv using hV
  refine ⟨fun b ↦ ∑ a, w a * v a b, ?_⟩
  have hmul : (V * W).1 * F.T i * ((V * W).1)ᴴ = V.1 * (W.1 * F.T i * W.1ᴴ) * V.1ᴴ := by
    rw [show (V * W).1 = V.1 * W.1 from rfl, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  calc (V * W).1 * F.T i * ((V * W).1)ᴴ
      = V.1 * (W.1 * F.T i * W.1ᴴ) * V.1ᴴ := hmul
    _ = ∑ a, (w a : ℂ) • (V.1 * F.T a * V.1ᴴ) := by
        rw [hw, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ a, (w a : ℂ) • ∑ b, (v a b : ℂ) • F.T b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hv a]
    _ = ∑ b, ((∑ a, w a * v a b : ℝ) : ℂ) • F.T b := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Complex.ofReal_mul]

/-- The negative of an orthonormal basis of the span is an orthonormal basis of the span. -/
theorem isOrthBasisOf_neg (F : LieSubalgebraFrame d m c_R)
    {X : Fin m → Matrix (Fin d) (Fin d) ℂ} (hX : IsOrthBasisOf F X) :
    IsOrthBasisOf F (fun i ↦ -X i) := by
  obtain ⟨O, h1, h2, h3⟩ := hX
  refine ⟨-O, ?_, ?_, fun i ↦ ?_⟩
  · rw [Matrix.transpose_neg, neg_mul_neg, h1]
  · rw [Matrix.transpose_neg, neg_mul_neg, h2]
  · change -X i = _
    rw [h3 i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.neg_apply, Complex.ofReal_neg, neg_smul]

/-- If every matrix of a field on the links and its inverse keep the span, the generators
    transported to the base point of a plaquette from each of its four positions are an
    orthonormal basis of the span. -/
theorem plaqFrame_isOrthBasisOf (F : LieSubalgebraFrame d m c_R)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUinv : ∀ e, KeepsSpan F (U e)⁻¹)
    (p : Plaquette4D N) (k : Fin 4) : IsOrthBasisOf F (plaqFrame U F.T p k) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  fin_cases k
  · exact isOrthBasisOf_conj_unitary F (U (x, μ)) (hU (x, μ))
  · exact isOrthBasisOf_conj_unitary F (U (x, μ) * U (shiftSite4D x μ, ν))
      (keepsSpan_mul F (hU _) (hU _))
  · exact isOrthBasisOf_neg F (isOrthBasisOf_conj_unitary F
      (U (x, μ) * U (shiftSite4D x μ, ν)) (keepsSpan_mul F (hU _) (hU _)))
  · exact isOrthBasisOf_neg F (isOrthBasisOf_conj_unitary F
      (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹)
      (keepsSpan_mul F (keepsSpan_mul F (hU _) (hU _)) (hUinv _)))

/-! ## Section 2. The sum of the squares of the entries -/

/-- **The paramagnetic matrix of one plaquette in the frame of a Lie subalgebra.** On a torus
    with every period at least `2`, if the four transported frames of the plaquette `p` are
    orthonormal bases of the span of `F`, the sum of the squares of the entries of the
    paramagnetic matrix of `p` is `3 c_R` times the square of the norm of the part of
    `unitarySinPart` of its holonomy along the generators. -/
theorem plaqHessPara_sq_sum_general [∀ μ, NeZero (N μ)] (hN : ∀ μ, 2 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) (hframe : ∀ k : Fin 4, IsOrthBasisOf F (plaqFrame U F.T p k)) :
    ∑ i, ∑ j, (plaqHessPara U F.T p i j) ^ 2 =
      3 * c_R * frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
  classical
  have hinj := plaqLink_injective hN p
  -- the blocks at two positions
  have hblock : ∀ a b : Fin 4, ∑ c, ∑ c',
      (wilsonPlaqBilinPara U p (basisLinkSkewField F.T (plaqLink p a, c))
        (basisLinkSkewField F.T (plaqLink p b, c'))) ^ 2 =
      if a = b then 0 else
        c_R / 4 * frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [para_entry hN, ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a), zero_mul]
      exact zero_pow two_ne_zero
    · have hmb : ∑ c, ∑ c', ((1 / 2 : ℝ) * frobInner
          (plaqFrame U F.T p a c * plaqFrame U F.T p b c' -
            plaqFrame U F.T p b c' * plaqFrame U F.T p a c)
          (unitarySinPart (plaquetteHolonomy4D U p).1)) ^ 2 =
          c_R / 4 * frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) :=
        mixed_block_general F (hframe a) (hframe b) (unitarySinPart (plaquetteHolonomy4D U p).1)
      rw [ite_eq_right hab, ← hmb]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [para_entry hN, mul_pow]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [ite_eq_left h, one_pow, one_mul]
      · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, neg_one_sq, one_mul]
  -- the sum over the links is the sum over the positions
  have hsum : ∑ i, ∑ j, (plaqHessPara U F.T p i j) ^ 2 =
      ∑ e, ∑ e', ∑ c, ∑ c', (wilsonPlaqBilinPara U p (basisLinkSkewField F.T (e, c))
        (basisLinkSkewField F.T (e', c'))) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_congr rfl fun c _ ↦ Fintype.sum_prod_type
      (fun j : Link4D N × Fin m ↦ (plaqHessPara U F.T p (e, c) j) ^ 2)]
    exact Finset.sum_comm
  rw [hsum, sum_links_eq_sum_positions hinj _ fun e he ↦
    Finset.sum_eq_zero fun e' _ ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
      rw [para_eq_zero_of_not_link U F.T p he]
      exact zero_pow two_ne_zero]
  have hinner : ∀ a : Fin 4, ∑ e', ∑ c, ∑ c',
      (wilsonPlaqBilinPara U p (basisLinkSkewField F.T (plaqLink p a, c))
        (basisLinkSkewField F.T (e', c'))) ^ 2 =
      ∑ b, if a = b then 0 else
        c_R / 4 * frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
    intro a
    rw [sum_links_eq_sum_positions hinj _ fun e' he' ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
        rw [wilsonPlaqBilinPara_comm, para_eq_zero_of_not_link U F.T p he']
        exact zero_pow two_ne_zero]
    exact Finset.sum_congr rfl fun b _ ↦ hblock a b
  simp_rw [hinner]
  simp only [Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte]
  ring

/-- **The paramagnetic matrix of the whole field in the frame of a Lie subalgebra.** On a torus
    with every period at least `3`, if at every plaquette the four transported frames are
    orthonormal bases of the span of `F`, the sum of the squares of the entries of the
    paramagnetic matrix is `3 c_R` times the sum, over the plaquettes, of the square of the norm
    of the part of `unitarySinPart` of the holonomy along the generators. -/
theorem wilsonHessMatPara_sq_sum_general [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hframe : ∀ (p : Plaquette4D N) (k : Fin 4), IsOrthBasisOf F (plaqFrame U F.T p k)) :
    ∑ i, ∑ j, (wilsonHessMatPara U F.T i j) ^ 2 =
      3 * c_R * ∑ p : Plaquette4D N,
        frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
  have hN2 : ∀ μ, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (hN μ)
  have hdisj : ∀ (i j : Link4D N × Fin m) (p q : Plaquette4D N), p ≠ q →
      plaqHessPara U F.T p i j * plaqHessPara U F.T q i j = 0 := by
    intro i j p q hpq
    by_contra hne
    obtain ⟨a, b, hab, h1, h2⟩ :=
      exists_positions_of_ne_zero hN2 U F.T p (left_ne_zero_of_mul hne)
    obtain ⟨a', b', -, h1', h2'⟩ :=
      exists_positions_of_ne_zero hN2 U F.T q (right_ne_zero_of_mul hne)
    exact hpq (plaq_eq_of_two_links hN hab (h1.trans h1'.symm) (h2.trans h2'.symm))
  have hsq : ∀ i j : Link4D N × Fin m, (wilsonHessMatPara U F.T i j) ^ 2 =
      ∑ p, (plaqHessPara U F.T p i j) ^ 2 := by
    intro i j
    rw [wilsonHessMatPara_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun q _ hq ↦ hdisj i j p q (Ne.symm hq))
      (fun h ↦ absurd (Finset.mem_univ p) h), sq]
  simp_rw [hsq]
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun p _ ↦
    plaqHessPara_sq_sum_general hN2 F U p (hframe p)]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

/-! ## Section 3. Under a determinant -/

/-- **The paramagnetic channel under the determinant, in the frame of a Lie subalgebra.** On a
    torus with every period at least `3`, if at every plaquette the four transported frames are
    orthonormal bases of the span of `F`, and `B` is a symmetric matrix such that the forms of
    `B` and of `B` plus the paramagnetic matrix lie between `c > 0` and `Λ` times the sum of the
    squares: half the rise of the logarithm of the determinant, from `B` to `B` plus the
    paramagnetic matrix, is at most half the trace of `B⁻¹` times the paramagnetic matrix, less
    `3 c_R / (4 Λ ^ 2)` times the sum, over the plaquettes, of the square of the norm of the
    part of `unitarySinPart` of the holonomy along the generators. -/
theorem wilsonHessMatPara_logDet_le_general [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hframe : ∀ (p : Plaquette4D N) (k : Fin 4), IsOrthBasisOf F (plaqFrame U F.T p k))
    {B : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hB : B.IsSymm)
    {c Λ : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : Link4D N × Fin m → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (B.mulVec v))
    (hco₁ : ∀ v : Link4D N × Fin m → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((B + wilsonHessMatPara U F.T).mulVec v))
    (hle₀ : ∀ v : Link4D N × Fin m → ℝ, dotProduct v (B.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((B + wilsonHessMatPara U F.T).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2) :
    (1 / 2 : ℝ) * (Real.log (B + wilsonHessMatPara U F.T).det - Real.log B.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (B⁻¹ * wilsonHessMatPara U F.T) -
        3 * c_R / (4 * Λ ^ 2) * ∑ p : Plaquette4D N,
          frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
  have hPsymm : (wilsonHessMatPara U F.T).IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    change ∑ p, wilsonPlaqBilinPara U p (basisLinkSkewField F.T j) (basisLinkSkewField F.T i) =
      ∑ p, wilsonPlaqBilinPara U p (basisLinkSkewField F.T i) (basisLinkSkewField F.T j)
    exact Finset.sum_congr rfl fun p _ ↦ wilsonPlaqBilinPara_comm U p _ _
  have h := logDet_add_le_trace_sub_sq hB hPsymm hc hco₀ hco₁ hle₀ hle₁
  rw [wilsonHessMatPara_sq_sum_general hN F U hframe] at h
  have h4 : 3 * c_R * (∑ p : Plaquette4D N,
        frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1))) / (4 * Λ ^ 2) =
      3 * c_R / (4 * Λ ^ 2) * ∑ p : Plaquette4D N,
        frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
    ring
  rw [h4] at h
  exact h

/-! ## Section 4. For a field that keeps the span -/

/-- The sum of the squares of the entries of the paramagnetic matrix of the whole field, for a
    field every matrix of which, with its inverse, keeps the span of `F`. -/
theorem wilsonHessMatPara_sq_sum_of_keepsSpan [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUinv : ∀ e, KeepsSpan F (U e)⁻¹) :
    ∑ i, ∑ j, (wilsonHessMatPara U F.T i j) ^ 2 =
      3 * c_R * ∑ p : Plaquette4D N,
        frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) :=
  wilsonHessMatPara_sq_sum_general hN F U fun p k ↦ plaqFrame_isOrthBasisOf F U hU hUinv p k

/-- The bound under a determinant, for a field every matrix of which, with its inverse, keeps
    the span of `F`. -/
theorem wilsonHessMatPara_logDet_le_of_keepsSpan [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUinv : ∀ e, KeepsSpan F (U e)⁻¹)
    {B : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hB : B.IsSymm)
    {c Λ : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : Link4D N × Fin m → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (B.mulVec v))
    (hco₁ : ∀ v : Link4D N × Fin m → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((B + wilsonHessMatPara U F.T).mulVec v))
    (hle₀ : ∀ v : Link4D N × Fin m → ℝ, dotProduct v (B.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((B + wilsonHessMatPara U F.T).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2) :
    (1 / 2 : ℝ) * (Real.log (B + wilsonHessMatPara U F.T).det - Real.log B.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (B⁻¹ * wilsonHessMatPara U F.T) -
        3 * c_R / (4 * Λ ^ 2) * ∑ p : Plaquette4D N,
          frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1)) :=
  wilsonHessMatPara_logDet_le_general hN F U
    (fun p k ↦ plaqFrame_isOrthBasisOf F U hU hUinv p k) hB hc hco₀ hco₁ hle₀ hle₁

end

end Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D
