/-
  Aperanton/LayerReflectionChar4D.lean

  THE FOUR-LINK EXPANSION OF A CHARACTER, AND INPUT 4 FOR IT

  The Clay spec page, section 107, rows LX1 to LX4 (staked alone, 2da8a2c36b, 2026-11-19
  07:34 EST, before any line of this file).  For the record's 5.1 (ii) and nothing else: input 4
  of Claim F of the slope page, for the weight the kernel uses (the real part of the character of
  a continuous unitary representation, not divided by its dimension).

  WHAT IT PROVES.
    LX1  `re_mul4`: `Re (z₁ z₂ conj z₃ conj z₄)` is the sum over the sixteen choices of a real or
         an imaginary part of each of the four numbers of `charLam4` times the product of the
         four parts.  `charLam4` is `+1` at six patterns, `-1` at two, `0` at the eight patterns
         with an odd number of imaginary parts.
    LX2  `trace_four`: `tr (A B Cᴴ Dᴴ) = Σ_i Σ_l Σ_k Σ_j A_ij B_jk conj C_lk conj D_il`.
    LX3  `charPlaq_plaq4`: the real part of the character at `u₀ u₁ u₂⁻¹ u₃⁻¹` is a combination
         of products of one feature of each of the four elements, the features being those of
         `LayerReflectionConfig4D.charFeat`; the family of feature indices `charIdx` is
         injective, and the sum of the squares of the coefficients is `8 d⁴`.
    LX4  `layer_refl_plaq_cov_sq_le_char`: (iii) of the slope page's 77.4 for the character,
         with the constant `G₁ = 8 d⁴ · shiftConst 4 β (4 d) · exp (4 d β)`.

  WHAT IT REFUSES.  The count `8 d⁴` is the count of this expansion, in the kernel's
  normalisation; it is not claimed to be the least constant.  The inequality is for `0 < β`: at
  `β = 0` it is false, and its constant grows like `β⁻⁴`.  It takes no gap, no cold box and no
  limit as a hypothesis, and it shortens no statement of the record's 5.1.
-/
import Aperanton.LayerReflectionConfig4D

set_option linter.style.header false
set_option linter.style.setOption false

namespace Aperanton.LayerReflectionChar4D

open Aperanton.LatticeGaugeModel4D Aperanton.PositiveFormShift
open Aperanton.LayerReflectionConfig4D

noncomputable section

/-! ## Part 1. The real part of a product of four complex numbers (LX1) -/

/-- The real (`false`) or the imaginary (`true`) part of a complex number. -/
def cpart (t : Bool) (z : ℂ) : ℝ := bif t then z.im else z.re

/-- The coefficient of a pattern of four parts in `Re (z₁ z₂ conj z₃ conj z₄)`. -/
def charLam4 (T : Bool × Bool × Bool × Bool) : ℝ :=
  bif T.1 then
    (bif T.2.1 then
      (bif T.2.2.1 then (bif T.2.2.2 then 1 else 0) else (bif T.2.2.2 then 0 else -1))
    else
      (bif T.2.2.1 then (bif T.2.2.2 then 0 else 1) else (bif T.2.2.2 then 1 else 0)))
  else
    (bif T.2.1 then
      (bif T.2.2.1 then (bif T.2.2.2 then 0 else 1) else (bif T.2.2.2 then 1 else 0))
    else
      (bif T.2.2.1 then (bif T.2.2.2 then -1 else 0) else (bif T.2.2.2 then 0 else 1)))

/-- **LX1.** The real part of `z₁ z₂ conj z₃ conj z₄` on the sixteen patterns of parts. -/
theorem re_mul4 (z₁ z₂ z₃ z₄ : ℂ) :
    (z₁ * z₂ * star z₃ * star z₄).re =
      ∑ T : Bool × Bool × Bool × Bool,
        charLam4 T * (cpart T.1 z₁ * cpart T.2.1 z₂ * cpart T.2.2.1 z₃ * cpart T.2.2.2 z₄) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, charLam4, cpart, Bool.cond_true,
    Bool.cond_false, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The sum of the squares of the sixteen coefficients. -/
lemma sum_charLam4_sq : ∑ T : Bool × Bool × Bool × Bool, charLam4 T ^ 2 = 8 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, charLam4, Bool.cond_true, Bool.cond_false]
  norm_num

/-! ## Part 2. The trace of a product of four matrices (LX2) -/

/-- **LX2.** The trace of `A B Cᴴ Dᴴ` on its entries.  (The conjugate transpose is written by
its name: its postfix notation is scoped to `Matrix`, which this module does not open.) -/
theorem trace_four {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) :
    (A * B * C.conjTranspose * D.conjTranspose).trace =
      ∑ i, ∑ l, ∑ k, ∑ j, A i j * B j k * star (C l k) * star (D i l) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]

/-- A sum over four indices as four sums. -/
lemma sum_fin4 {d : ℕ} (g : Fin d × Fin d × Fin d × Fin d → ℝ) :
    ∑ x, g x = ∑ i, ∑ l, ∑ k, ∑ j, g (i, l, k, j) := by
  simp only [Fintype.sum_prod_type]

/-! ## Part 3. The four-link expansion of a character (LX3) -/

/-- The feature index of each of the four elements, for an index `((i, l, k, j), T)` of the
expansion: the entries `(i, j)`, `(j, k)`, `(l, k)`, `(i, l)` and the four choices of `T`. -/
def charIdx {d : ℕ} (a : (Fin d × Fin d × Fin d × Fin d) × (Bool × Bool × Bool × Bool)) :
    Fin 4 → (Fin d × Fin d) × Bool :=
  ![((a.1.1, a.1.2.2.2), a.2.1), ((a.1.2.2.2, a.1.2.2.1), a.2.2.1),
    ((a.1.2.1, a.1.2.2.1), a.2.2.2.1), ((a.1.1, a.1.2.1), a.2.2.2.2)]

/-- The family of feature indices is injective. -/
lemma charIdx_injective {d : ℕ} : Function.Injective (charIdx (d := d)) := by
  rintro ⟨⟨i, l, k, j⟩, ⟨t₁, t₂, t₃, t₄⟩⟩ ⟨⟨i', l', k', j'⟩, ⟨s₁, s₂, s₃, s₄⟩⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have e0 : (((i, j), t₁) : (Fin d × Fin d) × Bool) = ((i', j'), s₁) := h0
  have e1 : (((j, k), t₂) : (Fin d × Fin d) × Bool) = ((j', k'), s₂) := h1
  have e2 : (((l, k), t₃) : (Fin d × Fin d) × Bool) = ((l', k'), s₃) := h2
  have e3 : (((i, l), t₄) : (Fin d × Fin d) × Bool) = ((i', l'), s₄) := h3
  simp only [Prod.mk.injEq] at e0 e1 e2 e3
  obtain ⟨⟨hi, hj⟩, ht1⟩ := e0
  obtain ⟨⟨-, hk⟩, ht2⟩ := e1
  obtain ⟨⟨hl, -⟩, ht3⟩ := e2
  obtain ⟨-, ht4⟩ := e3
  subst hi hj hk hl ht1 ht2 ht3 ht4
  rfl

/-- **LX3.** The real part of the character at `u₀ u₁ u₂⁻¹ u₃⁻¹` is a combination of products of
one feature of each of the four elements. -/
theorem charPlaq_plaq4 {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (u : Fin 4 → G) :
    charPlaq G R (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) =
      ∑ a : (Fin d × Fin d × Fin d × Fin d) × (Bool × Bool × Bool × Bool),
        charLam4 a.2 * ∏ n : Fin 4, charFeat R (charIdx a n) (u n) := by
  have hL : charPlaq G R (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) =
      ∑ i, ∑ l, ∑ k, ∑ j,
        (R.ρ (u 0) i j * R.ρ (u 1) j k * star (R.ρ (u 2) l k) * star (R.ρ (u 3) i l)).re := by
    unfold charPlaq ContUnitaryRep.char
    rw [R.ρ_mul, R.ρ_mul, R.ρ_mul, R.ρ_inv, R.ρ_inv, trace_four]
    simp only [Complex.re_sum]
  rw [hL, Fintype.sum_prod_type, sum_fin4]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [re_mul4]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Fin.prod_univ_four]
  rfl

/-- **LX3.** The sum of the squares of the coefficients of the expansion is `8 d⁴`. -/
theorem sum_charLam_sq (d : ℕ) :
    ∑ a : (Fin d × Fin d × Fin d × Fin d) × (Bool × Bool × Bool × Bool), charLam4 a.2 ^ 2 =
      8 * (d : ℝ) ^ 4 := by
  have h1 : ∑ a : (Fin d × Fin d × Fin d × Fin d) × (Bool × Bool × Bool × Bool),
      charLam4 a.2 ^ 2 = ∑ _x : Fin d × Fin d × Fin d × Fin d, (8 : ℝ) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ sum_charLam4_sq
  have hcard : Fintype.card (Fin d × Fin d × Fin d × Fin d) = d * (d * (d * d)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  rw [h1, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  ring

/-! ## Part 4. Input 4 for a character (LX4) -/

/-- **(iii) of the slope page's 77.4 for a character, input 4 of Claim F.**  On a box
`N = cons4 (2 (m + 1)) Ms` with `0 < m` and every side of space at least two, for the real part
of the character of a continuous unitary representation of dimension `d`, `0 < β`, a plaquette
`p` of space based at the time `0` and a continuous function `F` of the configuration that reads
the half and is invariant at the two ends: the square of the covariance of `F` with the
plaquette is at most `8 d⁴ · shiftConst 4 β (4 d) · exp (4 d β)` times the reflected variance of
`F`.  The constant is free of the box. -/
theorem layer_refl_plaq_cov_sq_le_char {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Ms : Fin 3 → ℕ} {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m)
    (h2 : ∀ μ : Fin 4, μ ≠ 0 → 2 ≤ N μ) {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (p : Plaquette4D N) (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    (ymExpect4D G (charPlaq G R) β N (fun U ↦ F U * charPlaq G R (plaquetteHolonomy4D U p)) -
        ymExpect4D G (charPlaq G R) β N F *
          ymExpect4D G (charPlaq G R) β N
            (fun U ↦ charPlaq G R (plaquetteHolonomy4D U p))) ^ 2 ≤
      (8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) * Real.exp (β * (4 * (d : ℝ)))) *
        (ymExpect4D G (charPlaq G R) β N (fun U ↦ F (layerRefl U) * F U) -
          ymExpect4D G (charPlaq G R) β N F ^ 2) := by
  have h := layer_refl_plaq_cov_sq_le hN hm h2 (continuous_charPlaq G R) (charPlaq_conj G R)
    (continuous_charFeat R) (charPlaq_feat R) (abs_charPlaq_le_dim G R) hβ charIdx_injective
    (fun a ↦ charLam4 a.2) (charPlaq_plaq4 R) p hp0 hp1 hF hFs hFg
  simpa only [sum_charLam_sq] using h

end

end Aperanton.LayerReflectionChar4D

#print axioms Aperanton.LayerReflectionChar4D.re_mul4
#print axioms Aperanton.LayerReflectionChar4D.trace_four
#print axioms Aperanton.LayerReflectionChar4D.charIdx_injective
#print axioms Aperanton.LayerReflectionChar4D.charPlaq_plaq4
#print axioms Aperanton.LayerReflectionChar4D.sum_charLam_sq
#print axioms Aperanton.LayerReflectionChar4D.layer_refl_plaq_cov_sq_le_char
