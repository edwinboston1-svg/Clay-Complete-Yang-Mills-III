/-
  Aperanton.SquareRuleOfTheLongPeriodicChain
  The square rule of the transfer operator: in the periodic chain of L steps the share of the
  weight carried by a configuration of one slice tends to the square of the Perron vector there.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# The square rule of the long periodic chain

Let `T` be a real symmetric matrix on a finite set of configurations with every entry
positive, `lamMax T hT` its top eigenvalue and `a` its Perron vector: entrywise positive,
`T *ᵥ a = lamMax • a`, and `a ⬝ᵥ a = 1`.

The periodic chain of `L` steps has total weight `tr (T ^ L)`. Cutting it at one slice leaves `L`
transfer steps from a configuration `c` back to `c`, so the part of the weight in which that slice
carries `c` is the diagonal entry `(T ^ L) c c`, and the share of the weight on `c` is
`(T ^ L) c c / tr (T ^ L)`.

* `pow_apply_eq_sum`: `(T ^ L) c d = ∑ i, λ_i ^ L * (v_i c * v_i d)`, the spectral theorem read at
  one entry.
* `pow_apply_nonneg`, `pow_diag_pos`, `trace_pow_pos`, `slice_share_sum`: the shares are
  nonnegative and sum to one, at every `L`.
* `ratio_sum_tendsto`: `∑ i, (λ_i / λmax) ^ L * w i → w i₀` at the Perron index `i₀`.
* `perron_basis_sq`, `perron_basis_dot_sq`: the eigenvector at the Perron index is `± a`.
* `pow_diag_div_trace_tendsto` (THE SQUARE RULE): `(T ^ L) c c / tr (T ^ L) → a c ^ 2`.
* `slice_expectation_tendsto`: the expectation of a one-slice observable `f` in the long chain
  tends to `a ⬝ᵥ (f * a) = ∑ c, f c * a c ^ 2`.
* `dot_pow_mulVec_eq_sum`, `quadratic_pow_div_tendsto` (the open chain):
  `f ⬝ᵥ (T ^ R *ᵥ f) / λmax ^ R → (a ⬝ᵥ f) ^ 2`, the vacuum term of the spectral representation of
  the two-point function.

No rule relating the wave to frequencies is assumed: the weights are given, `a` is the Perron
vector of the transfer operator, and the square appears because the slice is reached from both
halves of the chain.
-/

namespace Aperanton.SquareRuleOfTheLongPeriodicChain

open Matrix Filter Topology
open Aperanton

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the spectral theorem read at one entry: `T ^ L` at `(c, d)` is `∑ i, λ_i ^ L v_i(c) v_i(d)` -/
theorem pow_apply_eq_sum (T : Matrix n n ℝ) (hT : T.IsHermitian) (L : ℕ) (c d : n) :
    (T ^ L) c d = ∑ i, hT.eigenvalues i ^ L *
      (⇑(hT.eigenvectorBasis i) c * ⇑(hT.eigenvectorBasis i) d) := by
  have h : T = (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)) hT.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hT.eigenvalues)) := hT.spectral_theorem
  have hL : T ^ L = (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)) hT.eigenvectorUnitary
      ((diagonal (RCLike.ofReal ∘ hT.eigenvalues)) ^ L) := by
    conv_lhs => rw [h]
    rw [map_pow]
  rw [hL, Unitary.conjStarAlgAut_apply, diagonal_pow, mul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_diagonal, star_apply]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.pow_apply, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, star_trivial]
  ring

/-- every entry of a power of an entrywise-positive matrix is nonnegative -/
theorem pow_apply_nonneg (T : Matrix n n ℝ) (hpos : ∀ i j, 0 < T i j) (L : ℕ) (c d : n) :
    0 ≤ (T ^ L) c d := by
  induction L generalizing c d with
  | zero => rw [pow_zero, one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (ih c j) (hpos j d).le)

/-- every diagonal entry of a power of an entrywise-positive matrix is positive -/
theorem pow_diag_pos (T : Matrix n n ℝ) (hpos : ∀ i j, 0 < T i j) (L : ℕ) (c : n) :
    0 < (T ^ L) c c := by
  induction L with
  | zero => rw [pow_zero, one_apply_eq]; exact one_pos
  | succ k ih =>
    rw [pow_succ, mul_apply]
    calc 0 < (T ^ k) c c * T c c := mul_pos ih (hpos c c)
      _ ≤ ∑ j, (T ^ k) c j * T j c :=
          Finset.single_le_sum (f := fun j => (T ^ k) c j * T j c)
            (fun j _ => mul_nonneg (pow_apply_nonneg T hpos k c j) (hpos j c).le)
            (Finset.mem_univ c)

/-- the total weight of the periodic chain is positive -/
theorem trace_pow_pos [Nonempty n] (T : Matrix n n ℝ) (hpos : ∀ i j, 0 < T i j) (L : ℕ) :
    0 < (T ^ L).trace := by
  change 0 < ∑ c, (T ^ L) c c
  exact Finset.sum_pos (fun c _ => pow_diag_pos T hpos L c) Finset.univ_nonempty

/-- the shares of the weight carried by the configurations of one slice sum to one -/
theorem slice_share_sum [Nonempty n] (T : Matrix n n ℝ) (hpos : ∀ i j, 0 < T i j) (L : ℕ) :
    ∑ c, (T ^ L) c c / (T ^ L).trace = 1 := by
  rw [← Finset.sum_div]
  exact div_self (trace_pow_pos T hpos L).ne'

/-- the ratios to the top eigenvalue: `∑ i, (λ_i / λmax) ^ L * w i` tends to `w` at the Perron
index, every other ratio being smaller than one in absolute value -/
theorem ratio_sum_tendsto [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (i₀ : n) (hi₀ : hT.eigenvalues i₀ = lamMax T hT) (w : n → ℝ) :
    Tendsto (fun L : ℕ => ∑ i, (hT.eigenvalues i / lamMax T hT) ^ L * w i) atTop (𝓝 (w i₀)) := by
  have hlpos : 0 < lamMax T hT := (perron_exists T hT hpos).choose_spec.2.2
  have hsplit : ∀ L : ℕ, ∑ i, (hT.eigenvalues i / lamMax T hT) ^ L * w i =
      w i₀ + ∑ i ∈ Finset.univ.erase i₀, (hT.eigenvalues i / lamMax T hT) ^ L * w i := by
    intro L
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, div_self hlpos.ne',
      one_pow, one_mul]
  have hterm : ∀ i ∈ Finset.univ.erase i₀,
      Tendsto (fun L : ℕ => (hT.eigenvalues i / lamMax T hT) ^ L * w i) atTop (𝓝 0) := by
    intro i hi
    have hne : hT.eigenvalues i ≠ lamMax T hT := fun he =>
      (Finset.ne_of_mem_erase hi) (perron_index_unique T hT hpos i i₀ he hi₀)
    have habs : |hT.eigenvalues i / lamMax T hT| < 1 := by
      rw [abs_div, abs_of_pos hlpos, div_lt_one hlpos]
      exact abs_eigenvalue_lt T hT hpos i hne
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const (w i)
  have hrest := tendsto_finsetSum (Finset.univ.erase i₀) hterm
  rw [Finset.sum_const_zero] at hrest
  have hall := (tendsto_const_nhds (x := w i₀)).add hrest
  rw [add_zero] at hall
  simp only [hsplit]
  exact hall

/-- THE PERRON LINE: the eigenvector at the Perron index is `κ • a` with `κ ^ 2 = 1` -/
theorem perron_basis_eq [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (a : n → ℝ) (hapos : ∀ i, 0 < a i)
    (ha : T *ᵥ a = lamMax T hT • a) (hnorm : a ⬝ᵥ a = 1) (i₀ : n)
    (hi₀ : hT.eigenvalues i₀ = lamMax T hT) :
    ∃ κ : ℝ, κ ^ 2 = 1 ∧ ⇑(hT.eigenvectorBasis i₀) = κ • a := by
  have hev : T *ᵥ ⇑(hT.eigenvectorBasis i₀) = lamMax T hT • ⇑(hT.eigenvectorBasis i₀) := by
    rw [hT.mulVec_eigenvectorBasis i₀, hi₀]
  obtain ⟨κ, hκ⟩ := perron_simple T hT hpos a hapos ha _ hev
  have hvv : ⇑(hT.eigenvectorBasis i₀) ⬝ᵥ ⇑(hT.eigenvectorBasis i₀) = 1 := by
    have h1 : ‖hT.eigenvectorBasis i₀‖ = 1 := hT.eigenvectorBasis.orthonormal.1 i₀
    have h2 : inner ℝ (hT.eigenvectorBasis i₀) (hT.eigenvectorBasis i₀) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa using h2
  rw [hκ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm] at hvv
  exact ⟨κ, by linear_combination hvv, hκ⟩

/-- the Perron line at one configuration: `v_{i₀}(c) ^ 2 = a c ^ 2` -/
theorem perron_basis_sq [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (a : n → ℝ) (hapos : ∀ i, 0 < a i)
    (ha : T *ᵥ a = lamMax T hT • a) (hnorm : a ⬝ᵥ a = 1) (i₀ : n)
    (hi₀ : hT.eigenvalues i₀ = lamMax T hT) (c : n) :
    ⇑(hT.eigenvectorBasis i₀) c * ⇑(hT.eigenvectorBasis i₀) c = a c ^ 2 := by
  obtain ⟨κ, hκ2, hκ⟩ := perron_basis_eq T hT hpos a hapos ha hnorm i₀ hi₀
  rw [hκ, Pi.smul_apply, smul_eq_mul]
  linear_combination (a c ^ 2) * hκ2

/-- the Perron line against an observable: `(v_{i₀} ⬝ᵥ f) ^ 2 = (a ⬝ᵥ f) ^ 2` -/
theorem perron_basis_dot_sq [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (a : n → ℝ) (hapos : ∀ i, 0 < a i)
    (ha : T *ᵥ a = lamMax T hT • a) (hnorm : a ⬝ᵥ a = 1) (i₀ : n)
    (hi₀ : hT.eigenvalues i₀ = lamMax T hT) (f : n → ℝ) :
    (⇑(hT.eigenvectorBasis i₀) ⬝ᵥ f) ^ 2 = (a ⬝ᵥ f) ^ 2 := by
  obtain ⟨κ, hκ2, hκ⟩ := perron_basis_eq T hT hpos a hapos ha hnorm i₀ hi₀
  rw [hκ, smul_dotProduct, smul_eq_mul]
  linear_combination ((a ⬝ᵥ f) ^ 2) * hκ2

/-- THE SQUARE RULE: in the periodic chain of `L` steps the share of the weight on the
configuration `c` of one slice, `(T ^ L) c c / tr (T ^ L)`, tends to `a c ^ 2` -/
theorem pow_diag_div_trace_tendsto [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (a : n → ℝ) (hapos : ∀ i, 0 < a i)
    (ha : T *ᵥ a = lamMax T hT • a) (hnorm : a ⬝ᵥ a = 1) (c : n) :
    Tendsto (fun L : ℕ => (T ^ L) c c / (T ^ L).trace) atTop (𝓝 (a c ^ 2)) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hT.eigenvalues
  have hl : hT.eigenvalues i₀ = lamMax T hT := hi₀.symm
  have hlpos : 0 < lamMax T hT := (perron_exists T hT hpos).choose_spec.2.2
  have hnum : Tendsto (fun L : ℕ => (T ^ L) c c / lamMax T hT ^ L) atTop
      (𝓝 (⇑(hT.eigenvectorBasis i₀) c * ⇑(hT.eigenvectorBasis i₀) c)) := by
    refine Tendsto.congr (fun L => ?_) (ratio_sum_tendsto T hT hpos i₀ hl
      (fun i => ⇑(hT.eigenvectorBasis i) c * ⇑(hT.eigenvectorBasis i) c))
    dsimp only
    rw [pow_apply_eq_sum T hT L c c, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_pow]
    ring
  have hratio := hnum.div (trace_pow_div_tendsto T hT hpos) one_ne_zero
  rw [div_one, perron_basis_sq T hT hpos a hapos ha hnorm i₀ hl c] at hratio
  refine Tendsto.congr (fun L => ?_) hratio
  exact div_div_div_cancel_right₀ (pow_ne_zero L hlpos.ne') _ _

/-- the expectation of a one-slice observable `f` in the long periodic chain tends to
`a ⬝ᵥ (f * a)`, the vacuum expectation `∑ c, f c * a c ^ 2` -/
theorem slice_expectation_tendsto [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (a : n → ℝ) (hapos : ∀ i, 0 < a i)
    (ha : T *ᵥ a = lamMax T hT • a) (hnorm : a ⬝ᵥ a = 1) (f : n → ℝ) :
    Tendsto (fun L : ℕ => ∑ c, f c * ((T ^ L) c c / (T ^ L).trace)) atTop
      (𝓝 (a ⬝ᵥ (fun c => f c * a c))) := by
  have h := tendsto_finsetSum Finset.univ (fun c _ =>
    (pow_diag_div_trace_tendsto T hT hpos a hapos ha hnorm c).const_mul (f c))
  have he : ∑ c, f c * a c ^ 2 = a ⬝ᵥ (fun c => f c * a c) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [← he]
  exact h

/-- the two-point function in the eigenbasis: `f ⬝ᵥ (T ^ L *ᵥ f) = ∑ i, λ_i ^ L (v_i ⬝ᵥ f) ^ 2` -/
theorem dot_pow_mulVec_eq_sum (T : Matrix n n ℝ) (hT : T.IsHermitian) (L : ℕ) (f : n → ℝ) :
    f ⬝ᵥ (T ^ L *ᵥ f) = ∑ i, hT.eigenvalues i ^ L * (⇑(hT.eigenvectorBasis i) ⬝ᵥ f) ^ 2 := by
  calc f ⬝ᵥ (T ^ L *ᵥ f) = ∑ c, f c * ∑ d, (T ^ L) c d * f d := rfl
    _ = ∑ c, ∑ d, ∑ i, f c * (hT.eigenvalues i ^ L *
          (⇑(hT.eigenvectorBasis i) c * ⇑(hT.eigenvectorBasis i) d)) * f d := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [pow_apply_eq_sum T hT L c d, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
    _ = ∑ c, ∑ i, ∑ d, f c * (hT.eigenvalues i ^ L *
          (⇑(hT.eigenvectorBasis i) c * ⇑(hT.eigenvectorBasis i) d)) * f d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ i, ∑ c, ∑ d, f c * (hT.eigenvalues i ^ L *
          (⇑(hT.eigenvectorBasis i) c * ⇑(hT.eigenvectorBasis i) d)) * f d := Finset.sum_comm
    _ = ∑ i, hT.eigenvalues i ^ L * (⇑(hT.eigenvectorBasis i) ⬝ᵥ f) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sq, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        ring

/-- the open chain: `f ⬝ᵥ (T ^ R *ᵥ f) / λmax ^ R` tends to `(a ⬝ᵥ f) ^ 2`, the vacuum term of the
spectral representation of the two-point function -/
theorem quadratic_pow_div_tendsto [Nonempty n] (T : Matrix n n ℝ) (hT : T.IsHermitian)
    (hpos : ∀ i j, 0 < T i j) (a : n → ℝ) (hapos : ∀ i, 0 < a i)
    (ha : T *ᵥ a = lamMax T hT • a) (hnorm : a ⬝ᵥ a = 1) (f : n → ℝ) :
    Tendsto (fun R : ℕ => f ⬝ᵥ (T ^ R *ᵥ f) / lamMax T hT ^ R) atTop (𝓝 ((a ⬝ᵥ f) ^ 2)) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hT.eigenvalues
  have hl : hT.eigenvalues i₀ = lamMax T hT := hi₀.symm
  rw [← perron_basis_dot_sq T hT hpos a hapos ha hnorm i₀ hl f]
  refine Tendsto.congr (fun R => ?_) (ratio_sum_tendsto T hT hpos i₀ hl
    (fun i => (⇑(hT.eigenvectorBasis i) ⬝ᵥ f) ^ 2))
  dsimp only
  rw [dot_pow_mulVec_eq_sum T hT R f, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_pow]
  ring

end Aperanton.SquareRuleOfTheLongPeriodicChain
