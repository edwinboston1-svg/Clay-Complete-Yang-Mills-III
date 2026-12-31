/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D

/-!
# Every level of an odd class stands twice, and the bar seven fiftieths of a box
(`Aperanton.EveryLevelOfAnOddClassStandsTwiceAndTheBarSevenFiftieths4D`)

A box of four dimensions is doubled in every direction. The levels of a slice with doubled sides
carry signs under the half turns of these sides (root 2459, `box_levels`). A QUARTER turn of a
doubled side commutes with the transfer matrix, and its square is the half turn; on a class whose
sign under that half turn is `-` the square is `-1`, and a real matrix whose square is `-1` has no
real direction of its own: every level of such a class stands at least twice.

1. `two_mul_level_le_sum`, `trace_mul_self_le_half_sq`: for a positive semidefinite real matrix `Y`
   and a real matrix `J` that commutes with it and has `J * J * Y = -Y`, twice any eigenvalue of `Y`
   is at most the trace, and `tr (Y * Y) ≤ (tr Y)² / 2`.
2. `box_pairs`: for every compact group, every representation, every `β ≥ 0`, every cut-off degree
   and every slice, the sum of the squares of the levels of a class that is odd under the half turn
   of a side with an even half is at most half the square of their sum.
3. `one_step_pairs`, `law_of_levels_pairs`: one doubling of a side, and the three doublings, when
   the odd classes have this property.
4. `swapDefect4D_double_le_pairs`: for every compact group, every representation, every `β` and
   every side `N`, a comparison under `7/50` is at most `71/10` times its square after one doubling
   in every direction. The law on file (`swapDefect4D_double_le`) has `21/200` and `19/2`.
5. `kept_squares_pairs`, `forgets_of_lt_seven_fiftieths`, `cold_of_lt_seven_fiftieths`,
   `nothing_or_seven_fiftieths`, `unboundedCold_iff_seven_fiftieths`: a box under `7/50` forgets,
   and after twelve doublings it keeps at most `1/80`; what the boxes of a setting keep goes to
   nothing, or no box keeps less than `7/50`; boxes at the bar `1/80` at settings beyond every
   bound exist exactly if boxes under `7/50` do.

THE PROOF. (1) In the frame of the eigenvectors of `Y` the matrix `K` of `J` has entries only
between equal levels. If the level `μ i > 0` stood once, the entry `i i` of `K * K` would be
`(K i i)²`, and it is `-1`. (2) `Y` is the power of the transfer matrix on the class, `J` the
quarter turn. (3) The class of a pattern `e ≠ 0` has the sum `S_e` and squares with the sum at most
`S_e² / 2`; the top has the signs `+`, since a top in another class would make the sum of the levels
more than `3.7` times the top; what lies under the top in the class of the signs `+` has squares
with the sum at most `S_0²`; and `Σ S_e²`, `S_0` are the mean square and the mean of the totals of
the half turns.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. At `A = 7/50` the levels of the slice with no
side doubled have a sum at most `1.07562` times the top; the three doublings give the squares under
the top at most `0.0105`, `0.0231`, `0.0710` times its square, and the next comparison is at most
`0.1392`, under `7/50`.

THE CONTROLS. The comparison `log 2` of two equal states is kept by every doubling, so no bar passes
`log 2 = 0.693`; without the pairs the three doublings at `A = 7/50` give `0.276`, above the bar.

THE FIELD IT WORKS TOWARDS. The cold boxes of the cold schedule, the first premise of the end
statement of SU(2): at every coupling it is enough that one box keeps less than `7/50`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.BarSevenFiftieths4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D

noncomputable section

/-! ## A real matrix whose square is minus one has no level that stands once -/

section Pairs

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the frame of the eigenvectors of a real symmetric matrix -/
theorem frame_of_hermitian {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Y = U * Matrix.diagonal hY.eigenvalues * Uᵀ := by
  have hT : ((hY.eigenvectorUnitary : Matrix ι ι ℝ))ᴴ = ((hY.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  refine ⟨(hY.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, ?_⟩
  · rw [← hT]
    exact (Unitary.mem_iff.mp hY.eigenvectorUnitary.2).1
  · rw [← hT]
    exact (Unitary.mem_iff.mp hY.eigenvectorUnitary.2).2
  · rw [← hT]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hY.spectral_theorem

/-- **NO LEVEL ABOVE ZERO STANDS ONCE.** `Y = U diag μ Uᵀ` with levels `μ ≥ 0`; `J` commutes with
`Y` and `J * J` is `-1` on the range of `Y`: twice any level is at most the sum of the levels. -/
theorem two_mul_level_le_sum {Y U J : Matrix ι ι ℝ} {μ : ι → ℝ} (hUl : Uᵀ * U = 1)
    (hUr : U * Uᵀ = 1) (hμ : ∀ k, 0 ≤ μ k) (hs : Y = U * Matrix.diagonal μ * Uᵀ)
    (hJ : J * Y = Y * J) (hJ2 : J * J * Y = -Y) (i : ι) : 2 * μ i ≤ ∑ k, μ k := by
  obtain ⟨K, hK⟩ : ∃ K : Matrix ι ι ℝ, K = Uᵀ * J * U := ⟨_, rfl⟩
  have hD : Uᵀ * Y * U = Matrix.diagonal μ := by
    rw [hs]
    calc Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal μ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
  have hmid : ∀ A B : Matrix ι ι ℝ, (Uᵀ * A * U) * (Uᵀ * B * U) = Uᵀ * (A * B) * U := by
    intro A B
    calc (Uᵀ * A * U) * (Uᵀ * B * U) = Uᵀ * A * (U * Uᵀ) * B * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (A * B) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hc : K * Matrix.diagonal μ = Matrix.diagonal μ * K := by
    rw [hK, ← hD, hmid, hmid, hJ]
  have hq : K * K * Matrix.diagonal μ = -Matrix.diagonal μ := by
    rw [hK, ← hD, hmid, hmid, hJ2, Matrix.mul_neg, Matrix.neg_mul]
  have hc' : ∀ a b, K a b * μ b = μ a * K a b := by
    intro a b
    have h := congrFun (congrFun hc a) b
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hq' : (∑ b, K i b * K b i) * μ i = -μ i := by
    have h := congrFun (congrFun hq i) i
    rwa [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq] at h
  by_contra hcon
  push Not at hcon
  have h0 : 0 ≤ ∑ k, μ k := Finset.sum_nonneg fun k _ ↦ hμ k
  have hi : 0 < μ i := by linarith
  have hne : ∀ b, b ≠ i → μ b ≠ μ i := by
    intro b hb h
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, b}) (t := Finset.univ) (f := μ)
      (Finset.subset_univ _) (fun k _ _ ↦ hμ k)
    rw [Finset.sum_pair hb.symm, h] at h2
    linarith
  have hz : ∀ b, b ≠ i → K i b = 0 := by
    intro b hb
    have h1 : K i b * (μ b - μ i) = 0 := by rw [mul_sub, hc' i b]; ring
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr (hne b hb))
  have h3 : ∑ b, K i b * K b i = K i i * K i i :=
    Finset.sum_eq_single i (fun b _ hb ↦ by rw [hz b hb, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [h3] at hq'
  linarith [mul_nonneg (mul_self_nonneg (K i i)) hi.le]

omit [DecidableEq ι] in
/-- **THE TRACE OF THE SQUARE IS AT MOST HALF THE SQUARE OF THE TRACE**, for a positive semidefinite
real matrix with a commuting matrix whose square is `-1` on its range. -/
theorem trace_mul_self_le_half_sq {Y J : Matrix ι ι ℝ} (hY : Y.PosSemidef) (hJ : J * Y = Y * J)
    (hJ2 : J * J * Y = -Y) : (Y * Y).trace ≤ 1 / 2 * Y.trace ^ 2 := by
  classical
  obtain ⟨U, hUl, hUr, hs⟩ := frame_of_hermitian hY.isHermitian
  have h0 : ∀ k, 0 ≤ hY.isHermitian.eigenvalues k := fun k ↦ hY.eigenvalues_nonneg k
  have h1 : Y.trace = ∑ k, hY.isHermitian.eigenvalues k := by
    have h := Aperanton.trace_pow_eq_sum_eigenvalues_pow Y hY.isHermitian 1
    simpa only [pow_one] using h
  have h2 : (Y * Y).trace = ∑ k, hY.isHermitian.eigenvalues k ^ 2 := by
    have h := Aperanton.trace_pow_eq_sum_eigenvalues_pow Y hY.isHermitian 2
    rwa [pow_two] at h
  have h3 := two_mul_level_le_sum hUl hUr h0 hs hJ hJ2
  rw [h2, h1]
  obtain ⟨μ, hμ⟩ : ∃ μ : ι → ℝ, μ = hY.isHermitian.eigenvalues := ⟨_, rfl⟩
  rw [← hμ] at h0 h3 ⊢
  calc ∑ k, μ k ^ 2 ≤ ∑ k, μ k * (1 / 2 * ∑ j, μ j) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith [h3 k]) (h0 k)
    _ = 1 / 2 * (∑ k, μ k) ^ 2 := by rw [← Finset.sum_mul]; ring

end Pairs

/-! ## The classes of the patterns of signs -/

section Parts

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] [Fintype ι] in
lemma part_transpose {P : (Fin n → ZMod 2) → Matrix ι ι ℝ} (hPT : ∀ h, (P h)ᵀ = P h)
    (e : Fin n → ZMod 2) : (part P e)ᵀ = part P e := by
  rw [part, transpose_smul, transpose_sum]
  simp_rw [transpose_smul, hPT]

omit [DecidableEq ι] in
lemma part_comm {P : (Fin n → ZMod 2) → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (h : ∀ k, P k * A = A * P k) (e : Fin n → ZMod 2) : part P e * A = A * part P e := by
  rw [part, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

omit [DecidableEq ι] in
lemma mul_part {P : (Fin n → ZMod 2) → Matrix ι ι ℝ} (hPadd : ∀ h k, P (h + k) = P h * P k)
    (e k : Fin n → ZMod 2) : P k * part P e = ch e k • part P e := by
  have h2' : k + k = 0 := by funext a; exact CharTwo.add_self_eq_zero _
  have h1 : P k * ∑ h : Fin n → ZMod 2, ch e h • P h
      = ch e k • ∑ h : Fin n → ZMod 2, ch e h • P h := by
    rw [Finset.mul_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft k)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have h4 : P k * P (k + h) = P h := by rw [← hPadd, ← add_assoc, h2', zero_add]
    simp only [Equiv.coe_addLeft]
    rw [Matrix.mul_smul, h4, ch_add_right, smul_smul]
  rw [part, Matrix.mul_smul, h1, smul_comm]

omit [DecidableEq ι] in
lemma part_mul_self {P : (Fin n → ZMod 2) → Matrix ι ι ℝ} (hPadd : ∀ h k, P (h + k) = P h * P k)
    (e : Fin n → ZMod 2) : part P e * part P e = part P e := by
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  have cc : ∀ k : Fin n → ZMod 2, ch e k * ch e k = 1 := fun k ↦ by
    have h2' : k + k = 0 := by funext a; exact CharTwo.add_self_eq_zero _
    rw [← ch_add_right, h2', ch_zero_right]
  have h1 : part P e * part P e
      = (2 ^ n : ℝ)⁻¹ • ∑ h : Fin n → ZMod 2, ch e h • (P h * part P e) := by
    conv_lhs => rw [part]
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp_rw [Matrix.smul_mul]
    rfl
  rw [h1]
  simp_rw [mul_part hPadd, smul_smul, cc, one_smul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ h2, one_smul]

omit [DecidableEq ι] in
lemma trace_mul_part (P : (Fin n → ZMod 2) → Matrix ι ι ℝ) (A : Matrix ι ι ℝ)
    (e : Fin n → ZMod 2) :
    (A * part P e).trace = (2 ^ n : ℝ)⁻¹ * ∑ h : Fin n → ZMod 2, ch e h * (A * P h).trace := by
  rw [part, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

omit [DecidableEq ι] in
/-- **THE LEVELS OF AN ODD CLASS, IN TRACES.** `T` positive semidefinite, `P` its half turns, `J` a
turn with the square `P k`; on a class `e` with the sign `-` at `k` the trace of the square is at
most half the square of the trace. -/
theorem trace_sq_part_le {T J : Matrix ι ι ℝ} (hT : T.PosSemidef)
    {P : (Fin n → ZMod 2) → Matrix ι ι ℝ} (hPadd : ∀ h k, P (h + k) = P h * P k)
    (hPT : ∀ h, (P h)ᵀ = P h) (hcomm : ∀ h, P h * T = T * P h) (hJT : J * T = T * J)
    (hJP : ∀ h, P h * J = J * P h) {k : Fin n → ZMod 2} (hJk : J * J = P k)
    {e : Fin n → ZMod 2} (he : ch e k = -1) :
    (T * T * part P e).trace ≤ 1 / 2 * (T * part P e).trace ^ 2 := by
  classical
  have hc := part_comm hcomm e
  have hY : (part P e * T * (part P e)ᴴ).PosSemidef := hT.mul_mul_conjTranspose_same (part P e)
  have hYe : part P e * T * (part P e)ᴴ = T * part P e := by
    rw [conjTranspose_eq_transpose_of_trivial, part_transpose hPT, hc, Matrix.mul_assoc,
      part_mul_self hPadd]
  rw [hYe] at hY
  have h1 : J * (T * part P e) = T * part P e * J := by
    rw [← Matrix.mul_assoc, hJT, Matrix.mul_assoc, ← part_comm hJP e, ← Matrix.mul_assoc]
  have h2 : J * J * (T * part P e) = -(T * part P e) := by
    rw [hJk, ← Matrix.mul_assoc, hcomm k, Matrix.mul_assoc, mul_part hPadd, he, neg_smul, one_smul,
      Matrix.mul_neg]
  have h3 := trace_mul_self_le_half_sq hY h1 h2
  have h4 : T * part P e * (T * part P e) = T * T * part P e := by
    calc T * part P e * (T * part P e) = T * (part P e * T) * part P e := by
          simp only [Matrix.mul_assoc]
      _ = T * T * (part P e * part P e) := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [part_mul_self hPadd]
  rwa [h4] at h3

end Parts

/-! ## The signed sums, class after class -/

section Sums

variable {n : ℕ}

lemma add_eq_zero_iff_same (e f : Fin n → ZMod 2) : e + f = 0 ↔ f = e := by
  have h1 : ∀ g : Fin n → ZMod 2, g + g = 0 := fun g ↦ by
    funext a; exact CharTwo.add_self_eq_zero _
  constructor
  · intro h
    exact add_left_cancel (h.trans (h1 e).symm)
  · intro h
    rw [h]; exact h1 e

/-- The squares of the signed sums, over all half turns. -/
lemma sum_sq_signed (S : (Fin n → ZMod 2) → ℝ) :
    ∑ h : Fin n → ZMod 2, (∑ e, ch e h * S e) ^ 2 = 2 ^ n * ∑ e, S e ^ 2 := by
  calc ∑ h : Fin n → ZMod 2, (∑ e, ch e h * S e) ^ 2
      = ∑ h : Fin n → ZMod 2, ∑ e, ∑ f, S e * S f * ch (e + f) h := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [pow_two, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
        rw [ch_add_left]; ring
    _ = ∑ e, ∑ f, S e * S f * ∑ h : Fin n → ZMod 2, ch (e + f) h := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ e, ∑ f, (if f = e then S e * S f * 2 ^ n else 0) := by
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
        rw [sum_ch]
        by_cases h : f = e
        · rw [ite_eq_left ((add_eq_zero_iff_same e f).mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h1 ↦ h ((add_eq_zero_iff_same e f).mp h1)), ite_eq_right h,
            mul_zero]
    _ = 2 ^ n * ∑ e, S e ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_ite_eq' Finset.univ e, ite_eq_left (Finset.mem_univ e)]
        ring

/-- The signed sums over all half turns leave the class of the signs `+`. -/
lemma sum_signed (S : (Fin n → ZMod 2) → ℝ) :
    ∑ h : Fin n → ZMod 2, ∑ e, ch e h * S e = 2 ^ n * S 0 := by
  rw [Finset.sum_comm]
  have h1 : ∀ e : Fin n → ZMod 2, ∑ h : Fin n → ZMod 2, ch e h * S e
      = if e = 0 then 2 ^ n * S e else 0 := by
    intro e
    rw [← Finset.sum_mul, sum_ch]
    by_cases h : e = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin n → ZMod 2), ite_eq_left (Finset.mem_univ _)]

/-- The levels of one class from the totals of all the half turns. -/
lemma sum_class {J' : Type*} [Fintype J'] (x : (Fin n → ZMod 2) × J' → ℝ) (e : Fin n → ZMod 2) :
    (2 ^ n : ℝ)⁻¹ * ∑ h : Fin n → ZMod 2, ch e h * ∑ j, ch j.1 h * x j = ∑ i, x (e, i) := by
  have h1 : ∀ h : Fin n → ZMod 2, ch e h * ∑ j, ch j.1 h * x j = ∑ j, ch (e + j.1) h * x j := by
    intro h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_add_left]; ring
  have h2 : ∑ h : Fin n → ZMod 2, ∑ j, ch (e + j.1) h * x j = 2 ^ n * ∑ i, x (e, i) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single e]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ h : Fin n → ZMod 2, ch (e + e) h * x (e, i) = 2 ^ n * x (e, i)
      rw [← Finset.sum_mul, sum_ch, ite_eq_left ((add_eq_zero_iff_same e e).mpr rfl)]
    · intro f _ hf
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change ∑ h : Fin n → ZMod 2, ch (e + f) h * x (f, i) = 0
      rw [← Finset.sum_mul, sum_ch, ite_eq_right (fun h ↦ hf ((add_eq_zero_iff_same e f).mp h)),
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ e) h
  have h3 : (2 ^ n : ℝ) ≠ 0 := by positivity
  simp_rw [h1]
  rw [h2, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]

/-- The property of the pairs passes from classes to unions of classes. -/
lemma pairs_of_classes {J' : Type*} [Fintype J'] {m : ℕ} (x : (Fin n → ZMod 2) × J' → ℝ)
    (hx : ∀ j, 0 ≤ x j) (φ : (Fin n → ZMod 2) → Fin m → ZMod 2) (f : Fin m → ZMod 2)
    (h : ∀ e, φ e = f → ∑ i, x (e, i) ^ 2 ≤ 1 / 2 * (∑ i, x (e, i)) ^ 2) :
    ∑ j with φ j.1 = f, x j ^ 2 ≤ 1 / 2 * (∑ j with φ j.1 = f, x j) ^ 2 := by
  have key : ∀ g : (Fin n → ZMod 2) × J' → ℝ,
      ∑ j with φ j.1 = f, g j = ∑ e with φ e = f, ∑ i, g (e, i) := by
    intro g
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : φ e = f
    · rw [ite_eq_left he]
      exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left he
    · rw [ite_eq_right he]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right he
  rw [key, key]
  calc ∑ e with φ e = f, ∑ i, x (e, i) ^ 2
      ≤ ∑ e with φ e = f, 1 / 2 * (∑ i, x (e, i)) ^ 2 :=
        Finset.sum_le_sum fun e he ↦ h e (Finset.mem_filter.mp he).2
    _ = 1 / 2 * ∑ e with φ e = f, (∑ i, x (e, i)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 * (∑ e with φ e = f, ∑ i, x (e, i)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun e _ ↦ Finset.sum_nonneg fun i _ ↦ hx _

/-- **WHAT LIES UNDER THE TOP, CLASS AFTER CLASS.** `w ≥ 0` with the patterns `e`; on every class
but that of the signs `+` the squares have at most half the square of the sum. Then `2 ^ n` times
the sum of the squares is at most half the sum of the squares of the signed sums, plus the square of
their sum over `2 * 2 ^ n`. -/
theorem halves_pairs {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (e : J → Fin n → ZMod 2)
    (hpair : ∀ f : Fin n → ZMod 2, f ≠ 0 →
      ∑ j with e j = f, w j ^ 2 ≤ 1 / 2 * (∑ j with e j = f, w j) ^ 2) :
    (2 : ℝ) ^ n * ∑ j, w j ^ 2
      ≤ (∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * w j) ^ 2) / 2
        + (∑ h : Fin n → ZMod 2, ∑ j, ch (e j) h * w j) ^ 2 / (2 * 2 ^ n) := by
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → ZMod 2) → ℝ, S = fun f ↦ ∑ j with e j = f, w j := ⟨_, rfl⟩
  have hSf : ∀ f, S f = ∑ j with e j = f, w j := fun f ↦ congrFun hS f
  have b1 : ∀ h : Fin n → ZMod 2, ∑ j, ch (e j) h * w j = ∑ f, ch f h * S f := by
    intro h
    rw [← Finset.sum_fiberwise Finset.univ e (fun j ↦ ch (e j) h * w j)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hSf f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  have b2 : ∑ j, w j ^ 2 ≤ 1 / 2 * ∑ f, S f ^ 2 + 1 / 2 * S 0 ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ e (fun j ↦ w j ^ 2)]
    have h1 : ∀ f : Fin n → ZMod 2, ∑ j with e j = f, w j ^ 2
        ≤ 1 / 2 * S f ^ 2 + if f = 0 then 1 / 2 * S f ^ 2 else 0 := by
      intro f
      by_cases hf : f = 0
      · rw [ite_eq_left hf, hSf f]
        have h2 : ∑ j with e j = f, w j ^ 2 ≤ (∑ j with e j = f, w j) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hw j
        linarith
      · rw [ite_eq_right hf, hSf f, add_zero]
        exact hpair f hf
    refine (Finset.sum_le_sum fun f _ ↦ h1 f).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (0 : Fin n → ZMod 2), ite_eq_left (Finset.mem_univ _)]
  simp_rw [b1]
  rw [sum_sq_signed, sum_signed]
  have hK : (0 : ℝ) < 2 ^ n := by positivity
  generalize (2 : ℝ) ^ n = K at hK ⊢
  have h3 : (K * S 0) ^ 2 / (2 * K) = K * S 0 ^ 2 / 2 := by
    rw [div_eq_iff (by positivity)]; ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left b2 hK.le
  linarith [h4, (by ring : K * (1 / 2 * ∑ f, S f ^ 2 + 1 / 2 * S 0 ^ 2)
    = K * (∑ f, S f ^ 2) / 2 + K * S 0 ^ 2 / 2)]

end Sums

/-! ## The numbers of one doubling -/

section Numbers

/-- The two linear bounds of one doubling: for the sum of the levels under the top, and for the
totals of the half turns. -/
lemma linear_parts {a r c R q M : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hq0 : 0 ≤ q) (h1 : 1 + R ≤ (1 + q / 2) * (1 + r * a) ^ 2) :
    R ≤ (2 * r + r ^ 2 * M) * a + (1 + r * M) ^ 2 / 2 * q ∧
    c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2)
      ≤ (c + c ^ 2 * M ^ 2 / 2) * M * a + (1 + c * M ^ 2) / 2 * q := by
  have hM : 0 ≤ M := ha0.trans haM
  have ha2 : a ^ 2 ≤ M * a := by rw [pow_two]; exact mul_le_mul_of_nonneg_right haM ha0
  constructor
  · have b1 : (1 + r * a) ^ 2 - 1 ≤ (2 * r + r ^ 2 * M) * a := by
      have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg r)
      linarith [this, (by ring : (1 + r * a) ^ 2 - 1 = 2 * r * a + r ^ 2 * a ^ 2),
        (by ring : (2 * r + r ^ 2 * M) * a = 2 * r * a + r ^ 2 * (M * a))]
    have b2 : (1 + r * a) ^ 2 / 2 ≤ (1 + r * M) ^ 2 / 2 := by gcongr
    have := mul_le_mul_of_nonneg_right b2 hq0
    linarith [this, (by ring : (1 + q / 2) * (1 + r * a) ^ 2
      = (1 + r * a) ^ 2 + (1 + r * a) ^ 2 / 2 * q)]
  · have b3 : c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 ≤ (c + c ^ 2 * M ^ 2 / 2) * M * a := by
      have h5 : a ^ 4 ≤ M ^ 3 * a := by
        calc a ^ 4 = a ^ 3 * a := by ring
          _ ≤ M ^ 3 * a := by gcongr
      have h6 := mul_le_mul_of_nonneg_left ha2 hc
      have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg c)
      linarith [h6, h7, (by ring : (c * a ^ 2) ^ 2 / 2 = c ^ 2 * a ^ 4 / 2),
        (by ring : (c + c ^ 2 * M ^ 2 / 2) * M * a = c * (M * a) + c ^ 2 * (M ^ 3 * a) / 2)]
    have b4 : (1 + c * a ^ 2) / 2 ≤ (1 + c * M ^ 2) / 2 := by gcongr
    have := mul_le_mul_of_nonneg_right b4 hq0
    linarith [this, (by ring : q / 2 * (1 + c * a ^ 2) = (1 + c * a ^ 2) / 2 * q)]

/-- The sum of the levels under the top is at most the first bound of the step. -/
lemma first_bound {a r R q M Q : ℝ} (hr : 0 ≤ r) (ha0 : 0 ≤ a) (haM : a ≤ M) (hR0 : 0 ≤ R)
    (hqR : q ≤ R) (h1 : (1 + R) ^ 2 ≤ (1 + q) * (1 + r * a) ^ 4) (g2 : (1 + r * M) ^ 4 - 1 ≤ Q) :
    R ≤ Q := by
  have h4 : (1 + r * a) ^ 4 ≤ (1 + r * M) ^ 4 := by gcongr
  linarith [reach' hR0 hqR h1]

/-- With the first bound for the sum of the levels in the place of the sum, the sum of the squares
under the top is at most `P`. -/
lemma second_bound {N a c R q M Q P A1 B1 α β γ : ℝ} (hN : 1 ≤ N) (hc : 0 ≤ c) (ha0 : 0 ≤ a)
    (haM : a ≤ M) (hR0 : 0 ≤ R) (hRQ : R ≤ Q) (hq0 : 0 ≤ q) (hqQ : q ≤ Q)
    (h2 : N * q ≤ (R ^ 2 + (N - 1) *
        (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2)) ^ 2) / 2
      + (R + (N - 1) * (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2))) ^ 2 / (2 * N))
    (dA1 : A1 = (c + c ^ 2 * M ^ 2 / 2) * M) (dB1 : B1 = (1 + c * M ^ 2) / 2)
    (dα : α = ((N - 1) * B1 ^ 2 / 2 + ((N - 1) * B1) ^ 2 / (2 * N)) / N)
    (dβ : β = ((N - 1) * (A1 * M * B1) + (Q + (N - 1) * (A1 * M)) * ((N - 1) * B1) / N) / N)
    (dγ : γ = ((Q ^ 2 + (N - 1) * (A1 * M) ^ 2) / 2 + (Q + (N - 1) * (A1 * M)) ^ 2 / (2 * N)) / N)
    (g5 : α * Q ^ 2 + β * Q + γ < Q) (g6 : α * P ^ 2 + β * P + γ ≤ P) : q ≤ P := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 ≤ N - 1 := by linarith
  have hM : 0 ≤ M := ha0.trans haM
  have hB1 : 0 ≤ B1 := by rw [dB1]; positivity
  have hA1 : 0 ≤ A1 := by rw [dA1]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have e5 : m ≤ A1 * M + B1 * q := by
    have h := (linear_parts (r := 0) (R := 0) le_rfl hc ha0 haM hq0
      (by simp only [zero_mul, add_zero, one_pow, mul_one]; linarith)).2
    rw [← hm, ← dA1, ← dB1] at h
    have h3 : A1 * a ≤ A1 * M := mul_le_mul_of_nonneg_left haM hA1
    linarith
  rw [← hm] at h2
  have s4 : N * q ≤ (Q ^ 2 + (N - 1) * (A1 * M + B1 * q) ^ 2) / 2
      + (Q + (N - 1) * (A1 * M + B1 * q)) ^ 2 / (2 * N) := h2.trans (by gcongr)
  have hα : 0 ≤ α := by rw [dα]; positivity
  refine small_branch hα hqQ ?_ g5 g6
  have s5 : α * q ^ 2 + β * q + γ = ((Q ^ 2 + (N - 1) * (A1 * M + B1 * q) ^ 2) / 2
      + (Q + (N - 1) * (A1 * M + B1 * q)) ^ 2 / (2 * N)) / N := by rw [dα, dβ, dγ]; ring
  rw [s5, le_div_iff₀ hN0]
  linarith

/-- One doubling of a side of the slice, in numbers, when every level of an odd class stands
twice. -/
lemma num_step_pairs {N a r c rr cc Q R q M A0 B0 A1 B1 α β γ : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (ha0 : 0 ≤ a) (haM : a ≤ M) (hR0 : 0 ≤ R) (hq0 : 0 ≤ q) (hqQ : q ≤ Q)
    (h1 : (1 + R) ^ 2 ≤ (1 + q) * (1 + r * a) ^ 4)
    (h2 : N * q ≤ (R ^ 2 + (N - 1) *
        (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2)) ^ 2) / 2
      + (R + (N - 1) * (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2))) ^ 2 / (2 * N))
    (dA0 : A0 = 2 * r + r ^ 2 * M) (dB0 : B0 = (1 + r * M) ^ 2 / 2)
    (dA1 : A1 = (c + c ^ 2 * M ^ 2 / 2) * M) (dB1 : B1 = (1 + c * M ^ 2) / 2)
    (dα : α = ((B0 ^ 2 + (N - 1) * B1 ^ 2) / 2 + (B0 + (N - 1) * B1) ^ 2 / (2 * N)) / N)
    (dβ : β = (A0 * B0 + (N - 1) * (A1 * B1)
      + (A0 + (N - 1) * A1) * (B0 + (N - 1) * B1) / N) / N)
    (dγ : γ = ((A0 ^ 2 + (N - 1) * A1 ^ 2) / 2 + (A0 + (N - 1) * A1) ^ 2 / (2 * N)) / N)
    (g1 : α * cc ^ 2 * M ^ 2 + β * cc * M + γ ≤ cc)
    (g3 : α * Q ^ 2 + β * M * Q + γ * M ^ 2 < Q)
    (g4 : A0 + B0 * cc * M ≤ rr) (hcc : 0 ≤ cc) :
    q ≤ cc * a ^ 2 ∧ R ≤ rr * a := by
  have hM : 0 ≤ M := ha0.trans haM
  have hN0 : 0 < N := by linarith
  have hN1 : 0 ≤ N - 1 := by linarith
  have hQ0 : 0 ≤ Q := hq0.trans hqQ
  obtain ⟨e4, e5⟩ := linear_parts hr hc ha0 haM hq0 (reach hq0 h1)
  obtain ⟨m, hm⟩ : ∃ m, m = c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hA0 : 0 ≤ A0 := by rw [dA0]; positivity
  have hB0 : 0 ≤ B0 := by rw [dB0]; positivity
  have hA1 : 0 ≤ A1 := by rw [dA1]; positivity
  have hB1 : 0 ≤ B1 := by rw [dB1]; positivity
  rw [← dA0, ← dB0] at e4
  rw [← hm, ← dA1, ← dB1] at e5
  rw [← hm] at h2
  clear dA0 dB0 dA1 dB1 h1 hm
  have s4 : N * q ≤ ((A0 * a + B0 * q) ^ 2 + (N - 1) * (A1 * a + B1 * q) ^ 2) / 2
      + (A0 * a + B0 * q + (N - 1) * (A1 * a + B1 * q)) ^ 2 / (2 * N) := h2.trans (by gcongr)
  have e7 : q ≤ α * q ^ 2 + β * a * q + γ * a ^ 2 := by
    have s5 : α * q ^ 2 + β * a * q + γ * a ^ 2
        = (((A0 * a + B0 * q) ^ 2 + (N - 1) * (A1 * a + B1 * q) ^ 2) / 2
          + (A0 * a + B0 * q + (N - 1) * (A1 * a + B1 * q)) ^ 2 / (2 * N)) / N := by
      rw [dα, dβ, dγ]; ring
    rw [s5, le_div_iff₀ hN0]
    linarith
  have pα : 0 ≤ α := by rw [dα]; positivity
  have pβ : 0 ≤ β := by rw [dβ]; positivity
  have pγ : 0 ≤ γ := by rw [dγ]; positivity
  clear dα dβ dγ s4 h2
  have r1 : q ≤ cc * a ^ 2 := by
    refine small_branch pα hqQ e7 ?_ ?_
    · have t1 : β * a * Q ≤ β * M * Q := by gcongr
      have t2 : γ * a ^ 2 ≤ γ * M ^ 2 := by gcongr
      linarith
    · have t3 : α * (cc * a ^ 2) ^ 2 + β * a * (cc * a ^ 2) + γ * a ^ 2
          = (α * cc ^ 2 * a ^ 2 + β * cc * a + γ) * a ^ 2 := by ring
      rw [t3]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ g1) (sq_nonneg a)
      have t4 : α * cc ^ 2 * a ^ 2 ≤ α * cc ^ 2 * M ^ 2 := by gcongr
      have t5 : β * cc * a ≤ β * cc * M := by gcongr
      linarith
  refine ⟨r1, e4.trans ?_⟩
  have t6 : B0 * q ≤ B0 * cc * M * a := by
    calc B0 * q ≤ B0 * (cc * a ^ 2) := mul_le_mul_of_nonneg_left r1 hB0
      _ = B0 * cc * a * a := by ring
      _ ≤ B0 * cc * M * a := by gcongr
  have t7 : (A0 + B0 * cc * M) * a ≤ rr * a := mul_le_mul_of_nonneg_right g4 ha0
  linarith [t6, t7, (by ring : (A0 + B0 * cc * M) * a = A0 * a + B0 * cc * M * a)]

/-- What a comparison at most `7/50` says about the levels of the first slice. -/
lemma start_pairs {a q A : ℝ} (ha0 : 0 ≤ a) (hq0 : 0 ≤ q) (hqa : q ≤ a) (hqa2 : q ≤ a ^ 2)
    (hA : A = 2 * Real.log (1 + a) - Real.log (1 + q)) (hA1 : A ≤ 7 / 50) :
    a ≤ 7562 / 100000 ∧ 2 * a - 2 * a ^ 2 ≤ A := by
  have h1 : 2 * a / (a + 2) ≤ Real.log (1 + a) := Real.le_log_one_add_of_nonneg ha0
  have h2 : Real.log (1 + q) ≤ Real.log (1 + a) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith); linarith
  have h4 : a ≤ 151 / 1000 := by
    have h5 : 2 * a / (a + 2) ≤ 7 / 50 := by linarith
    rw [div_le_iff₀ (by linarith)] at h5; linarith
  have h6 : 4 * a / (a + 2) - a ^ 2 ≤ A := by
    have : 4 * a / (a + 2) = 2 * (2 * a / (a + 2)) := by ring
    rw [this, hA]; linarith
  have h7 : a ≤ 7562 / 100000 := by
    have h8 : 4 * a / (a + 2) ≤ 7 / 50 + a ^ 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h8
    by_contra hcon; push Not at hcon
    have s : 0 ≤ a - 7562 / 100000 := by linarith
    have w : 0 ≤ 151 / 1000 - a := by linarith
    nlinarith [mul_nonneg s w, mul_nonneg (mul_nonneg s w) ha0]
  refine ⟨h7, le_trans ?_ h6⟩
  have h9 : 2 * a - a ^ 2 ≤ 4 * a / (a + 2) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg ha0 3]
  linarith

/-- The doubling of the time, in numbers. -/
theorem last_numbers {a A q : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ 7562 / 100000) (hq0 : 0 ≤ q)
    (hq : q ≤ 12413 / 1000 * a ^ 2) (hA : 2 * a - 2 * a ^ 2 ≤ A) :
    2 * Real.log (1 + q) ≤ 71 / 10 * A ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 12413 / 1000 * a ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h5 : 0 < 1 + u := by linarith
  have h1 : Real.log (1 + q) ≤ Real.log (1 + u) := Real.log_le_log (by linarith) (by linarith)
  have h2 : 2 * Real.log (1 + u) ≤ (1 + u) - (1 + u)⁻¹ := by
    have h3 := Real.self_le_sinh_iff.mpr (Real.log_nonneg (show (1 : ℝ) ≤ 1 + u by linarith))
    rw [Real.sinh_log h5] at h3
    linarith
  have hs : 0 ≤ 7562 / 100000 - a := by linarith
  have h7 : 0 ≤ 284 / 10 * (1 - a) ^ 2 * (1 + 12413 / 1000 * a ^ 2) - 24826 / 1000
      - (12413 / 1000) ^ 2 * a ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg a) hs, sq_nonneg (a ^ 2), sq_nonneg (7562 / 100000 - a)]
  have h4 : (1 + u) - (1 + u)⁻¹ ≤ 71 / 10 * (2 * a - 2 * a ^ 2) ^ 2 := by
    have h6 : (1 + u) - (1 + u)⁻¹ = u * (2 + u) / (1 + u) := by
      rw [eq_div_iff h5.ne', sub_mul, inv_mul_cancel₀ h5.ne']; ring
    rw [h6, div_le_iff₀ h5, hu]
    have h8 : 71 / 10 * (2 * a - 2 * a ^ 2) ^ 2 * (1 + 12413 / 1000 * a ^ 2)
        - 12413 / 1000 * a ^ 2 * (2 + 12413 / 1000 * a ^ 2)
        = a ^ 2 * (284 / 10 * (1 - a) ^ 2 * (1 + 12413 / 1000 * a ^ 2) - 24826 / 1000
          - (12413 / 1000) ^ 2 * a ^ 2) := by ring
    linarith [mul_nonneg (sq_nonneg a) h7]
  have h9 : 0 ≤ 2 * a - 2 * a ^ 2 := by nlinarith
  have h10 : (2 * a - 2 * a ^ 2) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ h9 hA 2
  linarith

end Numbers

/-! ## One doubling of a side -/

section Step

set_option maxHeartbeats 1600000 in
-- one long estimate, kept in one piece: more steps than the default allows
/-- **ONE DOUBLING OF ONE SIDE, WITH THE ODD LEVELS IN PAIRS.** `y`: the levels of the smaller
slice, `x`: those of the slice with one side doubled, each with its signs under the half turns;
on every class but that of the signs `+` the squares have at most half the square of the sum. -/
theorem one_step_pairs {J J' : Type*} [Fintype J] [Fintype J'] {n : ℕ} (x : J → ℝ) (y : J' → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i) (e : J → Fin n → ZMod 2)
    (hsq : ∑ j, x j ^ 2 = ∑ i, y i ^ 4) (hlin : ∑ j, x j ≤ (∑ i, y i) ^ 2)
    (hskew : ∀ h : Fin n → ZMod 2, h ≠ 0 → ∃ s : J' → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * y i ^ 2 ∧ ∑ j, ch (e j) h * x j = ∑ i, s i * y i ^ 2)
    (hpair : ∀ f : Fin n → ZMod 2, f ≠ 0 →
      ∑ j with e j = f, x j ^ 2 ≤ 1 / 2 * (∑ j with e j = f, x j) ^ 2)
    (i0 : J') (hpos : 0 < y i0) {ρ κ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∑ i, y i ≤ y i0 * (1 + ρ)) (hκ : ∑ i, y i ^ 2 ≤ y i0 ^ 2 * (1 + κ))
    (hκ1 : κ ≤ 1 / 20) (hρ4 : (1 + ρ) ^ 4 ≤ 37 / 10) :
    ∃ j0, 0 < x j0 ∧ ∃ R q : ℝ, ∑ j, x j = x j0 * (1 + R) ∧
      ∑ j, x j ^ 2 = x j0 ^ 2 * (1 + q) ∧ 0 ≤ R ∧ 0 ≤ q ∧ q ≤ R ∧
      (1 + R) ^ 2 ≤ (1 + q) * (1 + ρ) ^ 4 ∧
      2 ^ n * q ≤ (R ^ 2 + (2 ^ n - 1) * (κ + κ ^ 2 / 2 + q / 2 * (1 + κ)) ^ 2) / 2
        + (R + (2 ^ n - 1) * (κ + κ ^ 2 / 2 + q / 2 * (1 + κ))) ^ 2 / (2 * 2 ^ n) := by
  classical
  -- what lies under the top of the smaller slice
  set L := y i0 ^ 2 with hL
  have hL0 : 0 < L := by positivity
  have uy : ∑ i ∈ univ.erase i0, y i ^ 2 ≤ L * κ := by
    have := under_top (fun i => y i ^ 2) i0
    nlinarith
  have uy0 : 0 ≤ ∑ i ∈ univ.erase i0, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hκ0 : 0 ≤ κ := by
    by_contra hneg; push Not at hneg
    have : L * κ < 0 := mul_neg_of_pos_of_neg hL0 hneg
    linarith
  have uy4 : ∑ i, y i ^ 4 ≤ L ^ 2 * (1 + κ ^ 2) := by
    have h1 := under_top (fun i => y i ^ 4) i0
    have h2 : ∑ i ∈ univ.erase i0, y i ^ 4 ≤ (∑ i ∈ univ.erase i0, y i ^ 2) ^ 2 := by
      have h3 := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ.erase i0) (f := fun i => y i ^ 2)
        (fun i _ => sq_nonneg _)
      refine le_trans (le_of_eq ?_) h3
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (∑ i ∈ univ.erase i0, y i ^ 2) ^ 2 ≤ (L * κ) ^ 2 := by gcongr
    have h5 : y i0 ^ 4 = L ^ 2 := by rw [hL]; ring
    rw [h1, h5]; nlinarith
  have uy4' : L ^ 2 ≤ ∑ i, y i ^ 4 := by
    have h5 : y i0 ^ 4 = L ^ 2 := by rw [hL]; ring
    rw [← h5]
    exact Finset.single_le_sum (f := fun i => y i ^ 4) (fun i _ => by positivity) (mem_univ i0)
  -- the top of the larger slice
  have hsum2 : 0 < ∑ j, x j ^ 2 := by rw [hsq]; exact lt_of_lt_of_le (by positivity) uy4'
  have hne : (univ : Finset J).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hsum2; simp at hsum2
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image univ x hne
  have hl0 : 0 < x j0 := by
    rcases (hx j0).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ∑ j, x j ^ 2 = 0 := Finset.sum_eq_zero fun j hj => by
        have h1 : x j = 0 := le_antisymm (by rw [h]; exact hj0 j hj) (hx j)
        rw [h1]; ring
      linarith
  set l := x j0 with hl
  refine ⟨j0, hl0, (∑ j, x j) / l - 1, (∑ j, x j ^ 2) / l ^ 2 - 1, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  set R := (∑ j, x j) / l - 1 with hR
  set q := (∑ j, x j ^ 2) / l ^ 2 - 1 with hq
  have sR : ∑ j, x j = l * (1 + R) := by rw [hR]; field_simp; ring
  have sq2 : ∑ j, x j ^ 2 = l ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have tR : ∑ j ∈ univ.erase j0, x j = l * R := by
    have := under_top x j0; rw [sR] at this; linarith
  have tq : ∑ j ∈ univ.erase j0, x j ^ 2 = l ^ 2 * q := by
    have := under_top (fun j => x j ^ 2) j0; rw [sq2] at this; linarith
  have hR0 : 0 ≤ R := by
    have h1 : 0 ≤ l * R := by rw [← tR]; exact Finset.sum_nonneg fun j _ => hx j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ l ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqR : q ≤ R := by
    have h1 : l ^ 2 * q ≤ l * (l * R) := by
      rw [← tq, ← tR, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hj0 j (mem_univ j)) (hx j)
    have h2 : l ^ 2 * q ≤ l ^ 2 * R := by linarith [(by ring : l * (l * R) = l ^ 2 * R)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- the two tops against each other
  have k1 : L ^ 2 ≤ l ^ 2 * (1 + q) := by rw [← sq2, hsq]; exact uy4'
  have k2 : l ^ 2 ≤ L ^ 2 * (1 + κ ^ 2) := by
    have h1 : l ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j0)
    rw [hsq] at h1; exact h1.trans uy4
  have k3 : l * (1 + R) ≤ L * (1 + ρ) ^ 2 := by
    rw [← sR]
    refine hlin.trans ?_
    calc (∑ i, y i) ^ 2 ≤ (y i0 * (1 + ρ)) ^ 2 := by
          have : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
          gcongr
      _ = L * (1 + ρ) ^ 2 := by rw [hL]; ring
  have k4 : (1 + R) ^ 2 ≤ (1 + q) * (1 + ρ) ^ 4 := by
    have h1 : l ^ 2 * (1 + R) ^ 2 ≤ l ^ 2 * ((1 + q) * (1 + ρ) ^ 4) := by
      calc l ^ 2 * (1 + R) ^ 2 = (l * (1 + R)) ^ 2 := by ring
        _ ≤ (L * (1 + ρ) ^ 2) ^ 2 := by gcongr
        _ = L ^ 2 * (1 + ρ) ^ 4 := by ring
        _ ≤ l ^ 2 * (1 + q) * (1 + ρ) ^ 4 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have k5 : 1 + R ≤ 37 / 10 := (reach' hR0 hqR k4).trans hρ4
  have k6 : L ≤ l * (1 + q / 2) := by
    have h1 : L ^ 2 ≤ (l * (1 + q / 2)) ^ 2 := by
      calc L ^ 2 ≤ l ^ 2 * (1 + q) := k1
        _ ≤ l ^ 2 * (1 + q / 2) ^ 2 := by gcongr; nlinarith [sq_nonneg q]
        _ = _ := by ring
    exact le_of_sq_le_sq h1 (by positivity)
  have k7 : l * (1 - κ ^ 2 / 2) ≤ L := by
    have h0 : (1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2) ≤ 1 := by
      have : (1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2) = 1 - κ ^ 4 * (3 / 4 - κ ^ 2 / 4) := by ring
      rw [this]
      have h3 : κ ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ κ ^ 4 * (3 / 4 - κ ^ 2 / 4) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h1 : (l * (1 - κ ^ 2 / 2)) ^ 2 ≤ L ^ 2 := by
      calc (l * (1 - κ ^ 2 / 2)) ^ 2 = l ^ 2 * (1 - κ ^ 2 / 2) ^ 2 := by ring
        _ ≤ L ^ 2 * (1 + κ ^ 2) * (1 - κ ^ 2 / 2) ^ 2 := by gcongr
        _ = L ^ 2 * ((1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2)) := by ring
        _ ≤ L ^ 2 * 1 := by gcongr
        _ = L ^ 2 := by ring
    exact le_of_sq_le_sq h1 hL0.le
  -- a box with a half turn weighs almost what the vacuum weighs
  have sk : ∀ h : Fin n → ZMod 2, h ≠ 0 →
      L * (1 - κ) ≤ ∑ j, ch (e j) h * x j ∧ ∑ j, ch (e j) h * x j ≤ L * (1 + κ) := by
    intro h hh
    obtain ⟨s, hs, hs0, hsE⟩ := hskew h hh
    have h1 := under_top (fun i => s i * y i ^ 2) i0
    have h2 : |∑ i ∈ univ.erase i0, s i * y i ^ 2| ≤ L * κ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) uy)
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hs i with h3 | h3 <;> rw [h3] <;> simp
    obtain ⟨h4, h5⟩ := abs_le.mp h2
    rw [hsE]
    rcases hs i0 with h3 | h3
    · rw [h3, one_mul, ← hL] at h1
      constructor <;> nlinarith
    · exfalso
      rw [h3, ← hL] at h1
      nlinarith
  -- the top has the signs `+`: a top in an odd class would stand twice
  have hvac0 : e j0 = 0 := by
    by_contra hne0
    obtain ⟨h, hh⟩ : ∃ h : Fin n → ZMod 2, ch (e j0) h = -1 := by
      by_contra hall
      push Not at hall
      have h1 : ∀ h : Fin n → ZMod 2, ch (e j0) h = 1 := fun h ↦
        (ch_eq (e j0) h).resolve_right (hall h)
      have h2 := sum_ch (e j0)
      rw [ite_eq_right hne0] at h2
      simp_rw [h1] at h2
      have h3 : (0 : ℝ) < ∑ _h : Fin n → ZMod 2, (1 : ℝ) :=
        Finset.sum_pos (fun _ _ ↦ one_pos) Finset.univ_nonempty
      exact h3.ne' h2
    have hh0 : h ≠ 0 := by
      intro h1
      rw [h1, ch_zero_right] at hh
      norm_num at hh
    obtain ⟨C, hC⟩ : ∃ C, C = ∑ j with e j = e j0, x j := ⟨_, rfl⟩
    have hC0 : 0 ≤ C := by rw [hC]; exact Finset.sum_nonneg fun j _ ↦ hx j
    have c1 : l ^ 2 ≤ 1 / 2 * C ^ 2 := by
      rw [hC]
      refine le_trans ?_ (hpair (e j0) hne0)
      exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨mem_univ j0, rfl⟩)
    have c2 : 7 / 5 * l ≤ C := by
      by_contra hcon
      push Not at hcon
      have hcon1 := hcon.le
      have h1 : C ^ 2 ≤ (7 / 5 * l) ^ 2 := by gcongr
      have h2 : 0 < l ^ 2 := by positivity
      linarith [(by ring : (7 / 5 * l) ^ 2 = 49 / 25 * l ^ 2)]
    have c3 : ∑ j, ch (e j) h * x j ≤ l * (1 + R) - 2 * C := by
      have h1 : 2 * C = ∑ j with e j = e j0, (x j - ch (e j) h * x j) := by
        rw [hC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2, hh]; ring
      have h2 : ∑ j with e j = e j0, (x j - ch (e j) h * x j)
          ≤ ∑ j, (x j - ch (e j) h * x j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ ?_
        rcases ch_eq (e j) h with h4 | h4 <;> rw [h4] <;> linarith [hx j]
      rw [← h1, Finset.sum_sub_distrib, sR] at h2
      linarith
    have h5 := (sk h hh0).1
    have h6 : l * (1 - κ ^ 2 / 2) * (1 - κ) ≤ L * (1 - κ) :=
      mul_le_mul_of_nonneg_right k7 (by linarith)
    have h7 : l * ((1 - κ ^ 2 / 2) * (1 - κ) + 14 / 5) ≤ l * (1 + R) := by
      linarith [(by ring : l * ((1 - κ ^ 2 / 2) * (1 - κ) + 14 / 5)
        = l * (1 - κ ^ 2 / 2) * (1 - κ) + 2 * (7 / 5 * l))]
    have h8 := le_of_mul_le_mul_left h7 hl0
    have h9 : 1 - κ - κ ^ 2 / 2 ≤ (1 - κ ^ 2 / 2) * (1 - κ) := by
      linarith [pow_nonneg hκ0 3, (by ring : (1 - κ ^ 2 / 2) * (1 - κ)
        = 1 - κ - κ ^ 2 / 2 + κ ^ 3 / 2)]
    have h10 : κ ^ 2 ≤ 1 / 400 := by nlinarith
    linarith
  have hvac : ∀ h : Fin n → ZMod 2, ch (e j0) h = 1 := fun h ↦ by
    rw [hvac0, ch_symm, ch_zero_right]
  refine ⟨hR0, hq0, hqR, k4, ?_⟩
  -- the classes, for what lies under the top
  set m := κ + κ ^ 2 / 2 + q / 2 * (1 + κ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨w, hw⟩ : ∃ w : J → ℝ, w = fun j ↦ if j = j0 then 0 else x j := ⟨_, rfl⟩
  have hwj : ∀ j, w j = if j = j0 then 0 else x j := fun j ↦ congrFun hw j
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ by
    rw [hwj]; split_ifs; exacts [le_rfl, hx j]
  have hwne : ∀ j, j ≠ j0 → w j = x j := fun j hj ↦ by rw [hwj, ite_eq_right hj]
  have hwtop : w j0 = 0 := by rw [hwj, ite_eq_left rfl]
  have hwp : ∀ f : Fin n → ZMod 2, f ≠ 0 →
      ∑ j with e j = f, w j ^ 2 ≤ 1 / 2 * (∑ j with e j = f, w j) ^ 2 := by
    intro f hf
    have h1 : ∀ j ∈ Finset.univ.filter (fun j ↦ e j = f), w j = x j := by
      intro j hj
      refine hwne j fun h ↦ ?_
      rw [h] at hj
      exact hf ((Finset.mem_filter.mp hj).2.symm.trans hvac0)
    have h2 : ∑ j with e j = f, w j ^ 2 = ∑ j with e j = f, x j ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]
    have h3 : ∑ j with e j = f, w j = ∑ j with e j = f, x j := Finset.sum_congr rfl h1
    rw [h2, h3]
    exact hpair f hf
  have a1 : ∑ j, w j ^ 2 = l ^ 2 * q := by
    have h1 : ∑ j, w j ^ 2 = w j0 ^ 2 + ∑ j ∈ univ.erase j0, w j ^ 2 :=
      under_top (fun j ↦ w j ^ 2) j0
    have h2 : ∑ j ∈ univ.erase j0, w j ^ 2 = ∑ j ∈ univ.erase j0, x j ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hwne j (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, tq, hwtop]; ring
  have a2 : ∀ h : Fin n → ZMod 2, ∑ j, ch (e j) h * w j = ∑ j, ch (e j) h * x j - l := by
    intro h
    have h1 : ∑ j, ch (e j) h * w j
        = ch (e j0) h * w j0 + ∑ j ∈ univ.erase j0, ch (e j) h * w j :=
      under_top (fun j ↦ ch (e j) h * w j) j0
    have h2 : ∑ j, ch (e j) h * x j
        = ch (e j0) h * x j0 + ∑ j ∈ univ.erase j0, ch (e j) h * x j :=
      under_top (fun j ↦ ch (e j) h * x j) j0
    have h3 : ∑ j ∈ univ.erase j0, ch (e j) h * w j = ∑ j ∈ univ.erase j0, ch (e j) h * x j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hwne j (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, h3, hwtop, hvac h, ← hl]; ring
  have a3 : ∀ h : Fin n → ZMod 2, h ≠ 0 →
      -(l * m) ≤ ∑ j, ch (e j) h * x j - l ∧ ∑ j, ch (e j) h * x j - l ≤ l * m := by
    intro h hne0
    obtain ⟨h1, h2⟩ := sk h hne0
    constructor
    · have h6 : l * (1 - κ ^ 2 / 2) * (1 - κ) ≤ L * (1 - κ) :=
        mul_le_mul_of_nonneg_right k7 (by linarith)
      have h7 : l * (1 - κ ^ 2 / 2) * (1 - κ) - l = -(l * (κ + κ ^ 2 / 2 - κ ^ 3 / 2)) := by ring
      have h8 : l * (κ + κ ^ 2 / 2 - κ ^ 3 / 2) ≤ l * m := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        have : 0 ≤ q / 2 * (1 + κ) := by positivity
        have : 0 ≤ κ ^ 3 := by positivity
        rw [hm]; linarith
      linarith
    · have h6 : L * (1 + κ) ≤ l * (1 + q / 2) * (1 + κ) := by gcongr
      have h7 : l * (1 + q / 2) * (1 + κ) - l = l * (κ + q / 2 * (1 + κ)) := by ring
      have h8 : l * (κ + q / 2 * (1 + κ)) ≤ l * m := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        rw [hm]; linarith [sq_nonneg κ]
      linarith
  have h0 : ∑ j, ch (e j) (0 : Fin n → ZMod 2) * x j - l = l * R := by
    simp_rw [ch_zero_right, one_mul]; rw [sR]; ring
  have hcard : ((univ.erase (0 : Fin n → ZMod 2)).card : ℝ) = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast; ring
  have hK1 : (0 : ℝ) ≤ 2 ^ n - 1 := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have a4 : ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j - l) ^ 2
      ≤ l ^ 2 * (R ^ 2 + (2 ^ n - 1) * m ^ 2) := by
    have h1 : ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j - l) ^ 2
        = (∑ j, ch (e j) (0 : Fin n → ZMod 2) * x j - l) ^ 2
          + ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), (∑ j, ch (e j) h * x j - l) ^ 2 :=
      under_top (fun h : Fin n → ZMod 2 ↦ (∑ j, ch (e j) h * x j - l) ^ 2) 0
    have h2 : ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), (∑ j, ch (e j) h * x j - l) ^ 2
        ≤ ∑ _h ∈ univ.erase (0 : Fin n → ZMod 2), (l * m) ^ 2 :=
      Finset.sum_le_sum fun h hh ↦
        sq_le_sq' (a3 h (Finset.ne_of_mem_erase hh)).1 (a3 h (Finset.ne_of_mem_erase hh)).2
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h2
    rw [h1, h0]
    linarith [(by ring : l ^ 2 * (R ^ 2 + (2 ^ n - 1) * m ^ 2)
      = (l * R) ^ 2 + (2 ^ n - 1) * (l * m) ^ 2)]
  have a5 : (∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j - l)) ^ 2
      ≤ (l * (R + (2 ^ n - 1) * m)) ^ 2 := by
    have h1 : ∑ h : Fin n → ZMod 2, (∑ j, ch (e j) h * x j - l)
        = (∑ j, ch (e j) (0 : Fin n → ZMod 2) * x j - l)
          + ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), (∑ j, ch (e j) h * x j - l) :=
      under_top (fun h : Fin n → ZMod 2 ↦ ∑ j, ch (e j) h * x j - l) 0
    have h2 : ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), (∑ j, ch (e j) h * x j - l)
        ≤ ∑ _h ∈ univ.erase (0 : Fin n → ZMod 2), l * m :=
      Finset.sum_le_sum fun h hh ↦ (a3 h (Finset.ne_of_mem_erase hh)).2
    have h3 : ∑ _h ∈ univ.erase (0 : Fin n → ZMod 2), -(l * m)
        ≤ ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), (∑ j, ch (e j) h * x j - l) :=
      Finset.sum_le_sum fun h hh ↦ (a3 h (Finset.ne_of_mem_erase hh)).1
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h2 h3
    have h4 : 0 ≤ l * R := mul_nonneg hl0.le hR0
    have h5 : l * (R + (2 ^ n - 1) * m) = l * R + (2 ^ n - 1) * (l * m) := by ring
    rw [h1, h0, h5]
    exact sq_le_sq' (by linarith) (by linarith)
  have a6 := halves_pairs w hw0 e hwp
  simp_rw [a2] at a6
  rw [a1] at a6
  have a7 : l ^ 2 * (2 ^ n * q) ≤ l ^ 2 * ((R ^ 2 + (2 ^ n - 1) * m ^ 2) / 2
      + (R + (2 ^ n - 1) * m) ^ 2 / (2 * 2 ^ n)) := by
    calc l ^ 2 * (2 ^ n * q) = 2 ^ n * (l ^ 2 * q) := by ring
      _ ≤ _ := a6
      _ ≤ l ^ 2 * (R ^ 2 + (2 ^ n - 1) * m ^ 2) / 2
          + (l * (R + (2 ^ n - 1) * m)) ^ 2 / (2 * 2 ^ n) :=
        add_le_add (div_le_div_of_nonneg_right a4 (by norm_num))
          (div_le_div_of_nonneg_right a5 (by positivity))
      _ = _ := by ring
  exact le_of_mul_le_mul_left a7 (by positivity)

end Step

/-! ## Three doublings of the slice, and the doubling of the time -/

section Law

set_option maxHeartbeats 1600000 in
-- three doublings with their numbers in one piece: more steps than the default allows
/-- **THE DOUBLING LAW WITH THE ODD LEVELS IN PAIRS, FOR LEVELS.** `x0`: the levels of the slice
whose sides are all short, `x1`, `x2`, `x3`: those of the slices with one, two and three sides
doubled. -/
theorem law_of_levels_pairs {J0 J1 J2 J3 : Type*} [Fintype J0] [Fintype J1] [Fintype J2]
    [Fintype J3] (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ) (x3 : J3 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j) (p3 : ∀ j, 0 ≤ x3 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2) (e3 : J3 → Fin 3 → ZMod 2)
    (hpos : 0 < ∑ j, x0 j)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (sq3 : ∑ j, x3 j ^ 2 = ∑ i, x2 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (l3 : ∑ j, x3 j ≤ (∑ i, x2 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    (s3 : ∀ h : Fin 3 → ZMod 2, h ≠ 0 → ∃ s : J2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x2 i ^ 2 ∧ ∑ j, ch (e3 j) h * x3 j = ∑ i, s i * x2 i ^ 2)
    (pr1 : ∀ f : Fin 1 → ZMod 2, f ≠ 0 →
      ∑ j with e1 j = f, x1 j ^ 2 ≤ 1 / 2 * (∑ j with e1 j = f, x1 j) ^ 2)
    (pr2 : ∀ f : Fin 2 → ZMod 2, f ≠ 0 →
      ∑ j with e2 j = f, x2 j ^ 2 ≤ 1 / 2 * (∑ j with e2 j = f, x2 j) ^ 2)
    (pr3 : ∀ f : Fin 3 → ZMod 2, f ≠ 0 →
      ∑ j with e3 j = f, x3 j ^ 2 ≤ 1 / 2 * (∑ j with e3 j = f, x3 j) ^ 2)
    (hA : 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 7 / 50) :
    2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4)
      ≤ 71 / 10 * (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2)) ^ 2 := by
  classical
  set A := 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) with hAdef
  -- the first slice
  have hne : (univ : Finset J0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hpos; simp at hpos
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ x0 hne
  have hl0 : 0 < x0 i0 := by
    by_contra hneg; push Not at hneg
    have : ∑ j, x0 j ≤ 0 := Finset.sum_nonpos fun j hj => (hi0 j hj).trans hneg
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ j, x0 j) / x0 i0 - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, x0 j ^ 2) / x0 i0 ^ 2 - 1 := ⟨_, rfl⟩
  have sa : ∑ j, x0 j = x0 i0 * (1 + a) := by rw [ha]; field_simp; ring
  have sq : ∑ j, x0 j ^ 2 = x0 i0 ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have ta : ∑ j ∈ univ.erase i0, x0 j = x0 i0 * a := by
    have := under_top x0 i0; rw [sa] at this; linarith
  have tq : ∑ j ∈ univ.erase i0, x0 j ^ 2 = x0 i0 ^ 2 * q := by
    have := under_top (fun j => x0 j ^ 2) i0; rw [sq] at this; linarith
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ x0 i0 * a := by rw [← ta]; exact Finset.sum_nonneg fun j _ => p0 j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ x0 i0 ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqa : q ≤ a := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 * (x0 i0 * a) := by
      rw [← tq, ← ta, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (hi0 j (mem_univ j)) (p0 j)
    have h2 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a := by
      linarith [(by ring : x0 i0 * (x0 i0 * a) = x0 i0 ^ 2 * a)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqa2 : q ≤ a ^ 2 := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a ^ 2 := by
      rw [← tq]
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => p0 j).trans (le_of_eq ?_)
      rw [ta]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hAe : A = 2 * Real.log (1 + a) - Real.log (1 + q) := by
    rw [hAdef, sa, sq, Real.log_mul hl0.ne' (by linarith),
      Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast; ring
  obtain ⟨haM, hAa⟩ := start_pairs ha0 hq0 hqa hqa2 hAe hA
  have haM2 : a ^ 2 ≤ (7562 / 100000) ^ 2 := by gcongr
  -- one side
  obtain ⟨j1, hj1, R1, q1, sR1, sq1', hR1, hq1, hqR1, h11, h12⟩ :=
    one_step_pairs x1 x0 p1 p0 e1 sq1 l1 s1 pr1 i0 hl0 (ρ := 1 * a) (κ := 1 * a ^ 2) (by linarith)
      (by rw [sa]; linarith) (by rw [sq]; gcongr; linarith) (by nlinarith)
      (by
        have : (1 + 1 * a) ^ 4 ≤ (1 + 1 * (7562 / 100000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  have f1 : R1 ≤ 34 / 100 := first_bound (r := 1) (M := 7562 / 100000) (by norm_num) ha0 haM hR1
    hqR1 h11 (by norm_num)
  obtain ⟨w1, v1⟩ := num_step_pairs (N := 2 ^ 1) (r := 1) (c := 1) (rr := 2156 / 1000)
    (cc := 1830 / 1000) (Q := 34 / 100) (M := 7562 / 100000) (by norm_num) (by norm_num)
    (by norm_num) ha0 haM hR1 hq1 (hqR1.trans f1) h11 h12 rfl rfl rfl rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- two sides
  obtain ⟨j2, hj2, R2, q2, sR2, sq2', hR2, hq2, hqR2, h21, h22⟩ :=
    one_step_pairs x2 x1 p2 p1 e2 sq2 l2 s2 pr2 j1 hj1 (ρ := 2156 / 1000 * a)
      (κ := 1830 / 1000 * a ^ 2) (by positivity) (by rw [sR1]; gcongr) (by rw [sq1']; gcongr)
      (by nlinarith)
      (by
        have : (1 + 2156 / 1000 * a) ^ 4 ≤ (1 + 2156 / 1000 * (7562 / 100000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  have f2 : R2 ≤ 83 / 100 := first_bound (r := 2156 / 1000) (M := 7562 / 100000) (by norm_num) ha0
    haM hR2 hqR2 h21 (by norm_num)
  obtain ⟨w2, v2⟩ := num_step_pairs (N := 2 ^ 2) (r := 2156 / 1000) (c := 1830 / 1000)
    (rr := 4870 / 1000) (cc := 4030 / 1000) (Q := 83 / 100) (M := 7562 / 100000) (by norm_num)
    (by norm_num) (by norm_num) ha0 haM hR2 hq2 (hqR2.trans f2) h21 h22 rfl rfl rfl rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- three sides
  obtain ⟨j3, hj3, R3, q3, sR3, sq3', hR3, hq3, hqR3, h31, h32⟩ :=
    one_step_pairs x3 x2 p3 p2 e3 sq3 l3 s3 pr3 j2 hj2 (ρ := 4870 / 1000 * a)
      (κ := 4030 / 1000 * a ^ 2) (by positivity) (by rw [sR2]; gcongr) (by rw [sq2']; gcongr)
      (by nlinarith)
      (by
        have : (1 + 4870 / 1000 * a) ^ 4 ≤ (1 + 4870 / 1000 * (7562 / 100000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  have f3 : R3 ≤ 251 / 100 := first_bound (r := 4870 / 1000) (M := 7562 / 100000) (by norm_num) ha0
    haM hR3 hqR3 h31 (by norm_num)
  have g3 : q3 ≤ 1 := second_bound (N := 2 ^ 3) (c := 4030 / 1000) (Q := 251 / 100) (P := 1)
    (M := 7562 / 100000) (by norm_num) (by norm_num) ha0 haM hR3 f3 hq3 (hqR3.trans f3) h32 rfl rfl
    rfl rfl rfl (by norm_num) (by norm_num)
  obtain ⟨w3, v3⟩ := num_step_pairs (N := 2 ^ 3) (r := 4870 / 1000) (c := 4030 / 1000)
    (rr := 12413 / 1000) (cc := 12413 / 1000) (Q := 1) (M := 7562 / 100000) (by norm_num)
    (by norm_num) (by norm_num) ha0 haM hR3 hq3 g3 h31 h32 rfl rfl rfl rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the doubling of the time
  have t1 : (x3 j3 ^ 2) ^ 2 ≤ ∑ j, x3 j ^ 4 := by
    have := Finset.single_le_sum (f := fun j => x3 j ^ 4) (fun j _ => by positivity) (mem_univ j3)
    refine le_trans (le_of_eq ?_) this; ring
  have t2 : 2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 2 * Real.log (1 + q3) := by
    have h1 := Real.log_le_log (by positivity) t1
    rw [Real.log_pow] at h1
    rw [sq3', Real.log_mul (by positivity) (by linarith)]
    push_cast at h1; linarith
  exact t2.trans (last_numbers ha0 haM hq3 w3 hAa)

end Law

/-! ## The pairs of a slice -/

section Slice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The half turns of a slice with the half sides `m`, as matrices on its states. -/
def halfMat (d K : ℕ) (m : Fin 3 → ℕ) [DecidableEq (SliceMode (fun a ↦ 2 * m a) d K)]
    (h : Fin 3 → ZMod 2) :
    Matrix (SliceMode (fun a ↦ 2 * m a) d K) (SliceMode (fun a ↦ 2 * m a) d K) ℝ :=
  turnMat d K (turn (fun a ↦ 2 * m a) (half m h))

/-- The quarter turn of a side whose half is `2 * c`: twice it is the half turn of that side. -/
lemma quarter_add_quarter (m : Fin 3 → ℕ) (i : Fin 3) {c : ℕ} (hi : m i = 2 * c) :
    turn (fun a ↦ 2 * m a) (fun a ↦ if a = i then (c : ℤ) else 0)
      + turn (fun a ↦ 2 * m a) (fun a ↦ if a = i then (c : ℤ) else 0)
      = turn (fun a ↦ 2 * m a) (half m (Pi.single i 1)) := by
  have hq : ∀ a, half m (Pi.single i 1) a
      = (if a = i then (c : ℤ) else 0) + (if a = i then (c : ℤ) else 0) := by
    intro a
    by_cases ha : a = i
    · rw [ha, ite_eq_left rfl]
      have h1 : half m (Pi.single i 1) i = (m i : ℤ) := by
        unfold half
        rw [Pi.single_eq_same]
        exact ite_eq_right (by decide)
      rw [h1, hi]; push_cast; ring
    · rw [ite_eq_right ha, add_zero]
      unfold half
      rw [Pi.single_eq_of_ne ha]
      exact ite_eq_left rfl
  funext a
  change ((if a = i then (c : ℤ) else 0 : ℤ) : ZMod (2 * m a))
      + ((if a = i then (c : ℤ) else 0 : ℤ) : ZMod (2 * m a))
      = ((half m (Pi.single i 1) a : ℤ) : ZMod (2 * m a))
  rw [hq a, Int.cast_add]

/-- **THE LEVELS OF AN ODD CLASS OF A SLICE STAND IN PAIRS.** The slice with the half sides `m`, the
half of the side `i` even; `lam` the levels with their signs. On a class `e` that is odd under the
half turn of the side `i` the squares of the levels, each to the power `L`, have at most half the
square of the sum. -/
theorem box_pairs {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (m : Fin 3 → ℕ)
    [∀ a, NeZero (2 * m a)] (lam : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * m a) d K → ℝ)
    (hlam : ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
      tot G R β K L (fun a ↦ 2 * m a) (half m h) = ∑ j, ch j.1 h * lam j ^ L)
    (L : ℕ) [NeZero L] {i : Fin 3} {c : ℕ} (hi : m i = 2 * c) {e : Fin 3 → ZMod 2}
    (he : e i = 1) :
    ∑ t, (lam (e, t) ^ L) ^ 2 ≤ 1 / 2 * (∑ t, lam (e, t) ^ L) ^ 2 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Matrix (SliceMode (fun a ↦ 2 * m a) d K)
      (SliceMode (fun a ↦ 2 * m a) d K) ℝ, T = gramSlice G (fun a ↦ 2 * m a) R β (K := K) :=
    ⟨_, rfl⟩
  have hTp : T.PosSemidef := by
    rw [hT]
    exact gramSlice_posSemidef G _ R β
  have hPadd : ∀ h k, halfMat d K m (h + k) = halfMat d K m h * halfMat d K m k := fun h k ↦ by
    unfold halfMat
    rw [turn_half_add, turnMat_add]
  have hPT : ∀ h, (halfMat d K m h).transpose = halfMat d K m h := fun h ↦
    turnMat_transpose _ (by
      rw [← turn_half_add]
      have h1 : h + h = 0 := by funext a; exact CharTwo.add_self_eq_zero _
      rw [h1, turn_half_zero])
  have hPc : ∀ h, Commute (halfMat d K m h) T := fun h ↦ by
    rw [hT]
    exact turnMat_comm G _ R β _
  -- the levels of a class as traces
  have hsum : ∀ (L' : ℕ) [NeZero L'],
      ∑ t, lam (e, t) ^ L' = (T ^ L' * part (halfMat d K m) e).trace := by
    intro L' _
    have h1 : ∀ h, (T ^ L' * halfMat d K m h).trace = ∑ j, ch j.1 h * lam j ^ L' := by
      intro h
      rw [← hlam L' h, hT]
      exact (tot_eq_trace_pow G R hβ L' _ (half m h)).symm
    rw [trace_mul_part]
    simp_rw [h1]
    exact (sum_class (fun j ↦ lam j ^ L') e).symm
  -- the quarter turn
  obtain ⟨u, hu⟩ : ∃ u : Site3D (fun a ↦ 2 * m a),
      u + u = turn (fun a ↦ 2 * m a) (half m (Pi.single i 1)) :=
    ⟨_, quarter_add_quarter m i hi⟩
  have hJJ : turnMat d K u * turnMat d K u = halfMat d K m (Pi.single i 1) := by
    unfold halfMat
    rw [← turnMat_add, hu]
  have hJT : Commute (turnMat d K u) T := by
    rw [hT]
    exact turnMat_comm G _ R β u
  have hJP : ∀ h, halfMat d K m h * turnMat d K u = turnMat d K u * halfMat d K m h := fun h ↦ by
    unfold halfMat
    rw [← turnMat_add, ← turnMat_add, add_comm]
  have hch : ch e (Pi.single i 1) = -1 := by
    unfold ch
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, he, mul_one, sg_one]
    · intro a _ ha
      rw [Pi.single_eq_of_ne ha, mul_zero, sg_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h1 := trace_sq_part_le (hTp.pow L) hPadd hPT (fun h ↦ ((hPc h).pow_right L).eq)
    (hJT.pow_right L).eq hJP hJJ hch
  have i2 : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have e1 : ∑ t, (lam (e, t) ^ L) ^ 2 = (T ^ L * T ^ L * part (halfMat d K m) e).trace := by
    rw [← pow_add, ← two_mul, ← hsum (2 * L)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm L 2]
  rw [e1, hsum L]
  exact h1

end Slice

/-! ## The law for boxes, and the bar seven fiftieths -/

section Box

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The law for the waves that are cut off at a degree. -/
theorem tot_law_pairs {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hA : 2 * Real.log (tot G R β K N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 0 N a) 0) ≤ 7 / 50) :
    2 * Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 3 N a) 0)
      - Real.log (tot G R β K (2 * (2 * N)) (fun a ↦ 2 * hs 3 N a) 0)
      ≤ 71 / 10 * (2 * Real.log (tot G R β K N (fun a ↦ 2 * hs 0 N a) 0)
        - Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 0 N a) 0)) ^ 2 := by
  classical
  have key : ∀ k : ℕ, ∃ lam : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * hs k N a) d K → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        tot G R β K L (fun a ↦ 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k ↦ box_levels G K R hβ (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = tot G R β K N (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4 = tot G R β K (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * hs k N a) d K → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := turned_down G R β K N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i ↦ ch i.1 g, fun i ↦ ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact tot_pos G K R hβ _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (ext h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j ↦ pow_nonneg (h0 k j) N
  have pr : ∀ (k : ℕ) (hk1 : k + 1 ≤ 3) (f : Fin (k + 1) → ZMod 2), f ≠ 0 →
      ∑ j with first hk1 j.1 = f, (lam (k + 1) j ^ N) ^ 2
        ≤ 1 / 2 * (∑ j with first hk1 j.1 = f, lam (k + 1) j ^ N) ^ 2 := by
    intro k hk1 f hf
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine pairs_of_classes (fun j ↦ lam (k + 1) j ^ N) (p (k + 1)) (first hk1) f fun e he ↦ ?_
    have h1 : e (Fin.castLE hk1 i) = 1 := by
      have h2 : e (Fin.castLE hk1 i) = f i := congrFun he i
      rcases zmod2_cases (f i) with h3 | h3
      · exact absurd h3 hi
      · exact h2.trans h3
    have h4 : hs (k + 1) N (Fin.castLE hk1 i) = 2 * N := ite_eq_left i.isLt
    exact box_pairs G K R hβ (hs (k + 1) N) (lam (k + 1)) (fun L _ h ↦ hlam (k + 1) L h) N h4 h1
  have main := law_of_levels_pairs (fun j ↦ lam 0 j ^ N) (fun j ↦ lam 1 j ^ N) (fun j ↦ lam 2 j ^ N)
    (fun j ↦ lam 3 j ^ N) (p 0) (p 1) (p 2) (p 3)
    (fun j ↦ first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j ↦ first (by norm_num : 1 + 1 ≤ 3) j.1)
    (fun j ↦ first (by norm_num : 2 + 1 ≤ 3) j.1)
    (by rw [s1]; exact tot_pos G K R hβ _ _ _)
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 0 (by norm_num))
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 1 (by norm_num))
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 2 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 0 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 1 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 2 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (sk 2 (by norm_num) (by norm_num))
    (pr 0 (by norm_num)) (pr 1 (by norm_num)) (pr 2 (by norm_num))
    (by rw [s1, s2]; exact hA)
  rw [s1, s2, s2, s4] at main
  exact main

/-- The law for the comparisons that are cut off at a degree. -/
theorem polyAxis0Defect_law_pairs {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hA : polyAxis0Defect G R β K N (fun _ ↦ 2 * N) ≤ 7 / 50) :
    polyAxis0Defect G R β K (2 * N) (fun _ ↦ 2 * (2 * N))
      ≤ 71 / 10 * polyAxis0Defect G R β K N (fun _ ↦ 2 * N) ^ 2 := by
  have e0 : (fun a ↦ 2 * hs 0 N a) = fun _ : Fin 3 ↦ 2 * N := by funext a; simp [hs]
  have e3 : (fun a ↦ 2 * hs 3 N a) = fun _ : Fin 3 ↦ 2 * (2 * N) := by funext a; simp [hs]
  have h := tot_law_pairs G K R hβ N
  rw [tot_congr G R β K N e0, tot_congr G R β K (2 * N) e0, tot_congr G R β K (2 * N) e3,
    tot_congr G R β K (2 * (2 * N)) e3] at h
  simp only [tot_zero_eq_poly G K R hβ] at h
  exact h hA

/-- **THE DOUBLING LAW WITH THE ODD LEVELS IN PAIRS.** For every compact group, every continuous
unitary representation, every setting `β` and every side `N`: if the comparison of the box is under
`7/50`, the comparison of the box doubled in every direction is at most `71/10` times its square. -/
theorem swapDefect4D_double_le_pairs {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : swapDefect4D G (charPlaq G R) β N < 7 / 50) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 71 / 10 * swapDefect4D G (charPlaq G R) β N ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [swapDefect4D]
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨mul_ne_zero two_ne_zero i2.ne⟩
  have hβ : 0 ≤ max β 0 := le_max_right β 0
  rw [swapDefect4D_eq_exact G R β N] at hA ⊢
  rw [swapDefect4D_eq_exact G R β (2 * N)]
  have t1 := tendsto_polyAxis0Defect G R hβ N (fun _ ↦ 2 * N)
  have t2 := tendsto_polyAxis0Defect G R hβ (2 * N) (fun _ ↦ 2 * (2 * N))
  refine le_of_tendsto_of_tendsto t2 ((t1.pow 2).const_mul (71 / 10)) ?_
  filter_upwards [t1.eventually_lt_const hA] with K hK
  exact polyAxis0Defect_law_pairs G K R hβ N hK.le

/-- **EVERY DOUBLING OF A BOX UNDER `7/50` SQUARES WHAT IS KEPT**, in the unit `10/71`. -/
theorem kept_squares_pairs {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N < 7 / 50) (k : ℕ) :
    kept G R β (2 ^ k * N) < 7 / 50 ∧
      71 / 10 * kept G R β (2 ^ k * N) ≤ (71 / 10 * kept G R β N) ^ 2 ^ k := by
  have h0 := kept_nonneg G R β N
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := kept_nonneg G R β (2 ^ k * N)
    have h4 : kept G R β (2 ^ (k + 1) * N) ≤ 71 / 10 * kept G R β (2 ^ k * N) ^ 2 := by
      have := swapDefect4D_double_le_pairs G R β (2 ^ k * N) h1
      rw [← mul_assoc, ← pow_succ'] at this
      exact this
    refine ⟨lt_of_le_of_lt h4 (by nlinarith), ?_⟩
    calc 71 / 10 * kept G R β (2 ^ (k + 1) * N)
        ≤ 71 / 10 * (71 / 10 * kept G R β (2 ^ k * N) ^ 2) := by gcongr
      _ = (71 / 10 * kept G R β (2 ^ k * N)) ^ 2 := by ring
      _ ≤ ((71 / 10 * kept G R β N) ^ 2 ^ k) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_succ]

/-- **A BOX UNDER `7/50` FORGETS.** -/
theorem forgets_of_lt_seven_fiftieths {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N < 7 / 50) :
    Tendsto (fun k : ℕ ↦ kept G R β (2 ^ k * N)) atTop (𝓝 0) := by
  have h0 := kept_nonneg G R β N
  have h1 : Tendsto (fun k : ℕ ↦ (71 / 10 * kept G R β N) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero (fun k ↦ kept_nonneg G R β _) (fun k ↦ ?_) h1
  have h2 := (kept_squares_pairs G R β N hA k).2
  have h3 := kept_nonneg G R β (2 ^ k * N)
  linarith

/-- Six doublings of a box under `7/50` bring it under a tenth. -/
theorem tenth_of_lt_seven_fiftieths {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N < 7 / 50) : kept G R β (64 * N) ≤ 1 / 10 := by
  have h := (kept_squares_pairs G R β N hA 6).2
  have h0 := kept_nonneg G R β N
  have h1 : (71 / 10 * kept G R β N) ^ 2 ^ 6 ≤ (497 / 500) ^ 2 ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : ((497 : ℝ) / 500) ^ 2 ^ 6 ≤ 71 / 100 := by norm_num
  have h3 : 2 ^ 6 * N = 64 * N := by norm_num
  rw [h3] at h
  linarith

/-- **A BOX UNDER `7/50` IS COLD**: twelve doublings later it keeps at most `1/80`. -/
theorem cold_of_lt_seven_fiftieths {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (hA : kept G R β N < 7 / 50) : kept G R β (64 * (64 * N)) ≤ 1 / 80 :=
  cold_of_tenth G R β (64 * N) (tenth_of_lt_seven_fiftieths G R β N hA)

/-- **NOTHING, OR AT LEAST `7/50`.** For every compact group, every setting and every side: what the
box keeps goes to nothing as it is doubled again and again, or every one of these boxes keeps at
least `7/50`. -/
theorem nothing_or_seven_fiftieths {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ kept G R β (2 ^ k * N)) atTop (𝓝 0) ∨
      ∀ k : ℕ, 7 / 50 ≤ kept G R β (2 ^ k * N) := by
  by_cases h : ∃ k : ℕ, kept G R β (2 ^ k * N) < 7 / 50
  · left
    obtain ⟨k, hk⟩ := h
    have h1 := forgets_of_lt_seven_fiftieths G R β (2 ^ k * N) hk
    rw [← tendsto_add_atTop_iff_nat k]
    refine h1.congr fun j ↦ ?_
    rw [← mul_assoc, ← pow_add]
  · right
    push Not at h
    exact h

/-- **THE OPEN STEP AT THE NEW BAR.** Boxes at the bar `1/80` at settings beyond every bound exist
exactly if boxes under `7/50` do. -/
theorem unboundedCold_iff_seven_fiftieths {d : ℕ} (R : ContUnitaryRep G d) :
    (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) ↔
      (∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N < 7 / 50) := by
  constructor
  · intro h B
    obtain ⟨β, hβ, N, hN, hA⟩ := h B
    exact ⟨β, hβ, N, hN, lt_of_le_of_lt hA (by norm_num)⟩
  · intro h B
    obtain ⟨β, hβ, N, hN, hA⟩ := h B
    exact ⟨β, hβ, 64 * (64 * N), by omega, cold_of_lt_seven_fiftieths G R β N hA⟩

end Box

end

end Aperanton.BarSevenFiftieths4D
