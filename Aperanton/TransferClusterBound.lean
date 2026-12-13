/-
  Aperanton/TransferClusterBound.lean -- clustering of a cyclic transfer trace, in finite dimension.

  Linear algebra only (Mathlib; no lattice, no measure). `G` is a real symmetric positive
  semidefinite matrix (the Gram form of a finite-rank transfer operator). An INSERTION is a matrix
  `Q` with a constant `c ≥ 0` such that `(uᵀ Q v)² ≤ c² (uᵀ G u)(vᵀ G v)` for all vectors
  (`GBound G Q c`): the compression of an operator of norm at most `c` to the range of the transfer
  operator. For two lists of insertions `ℓ₁`, `ℓ₂` separated by `g` free steps on a cycle of the
  length `n = |ℓ₁| + g + |ℓ₂| + g'`:

    | tr(P₁ G^g P₂ G^g') / tr G^n  -  (tr(P₁ G^(n-|ℓ₁|)) / tr G^n) (tr(P₂ G^(n-|ℓ₂|)) / tr G^n) |
        ≤  C₁ C₂ ( η^((g+1)/N) + 6 η^⌊(g'+1)/N⌋ ),

  whenever `(tr G^N)² ≤ (1 + η) tr G^(2N)` with `0 ≤ η ≤ 1` and `N ≤ g' + 1`
  (`transfer_cluster_bound`). `P_k` is the ordered product of the insertions of `ℓ_k`, `C_k` the
  product of their constants. The exponent `(g + 1)/N` is the full gap between the two groups.
-/
import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Finset Matrix

namespace Aperanton.TransferClusterBound

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ## Part 0. Elementary real lemmas -/

lemma abs_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : b ^ 2 < |a| ^ 2 := by nlinarith [abs_nonneg a]
  rw [sq_abs] at h1
  linarith

lemma le_of_sq_le_mul {S c : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) (h : S ^ 2 ≤ c * S) : S ≤ c := by
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; exact hc
  · have h1 : S * S ≤ c * S := by nlinarith
    exact le_of_mul_le_mul_right h1 hpos

/-- weighted Cauchy-Schwarz with nonnegative weights -/
lemma weighted_cs (s : Finset I) (w a b : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, a i * b i * w i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 * w i) * (∑ i ∈ s, b i ^ 2 * w i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ a i * Real.sqrt (w i))
    (fun i ↦ b i * Real.sqrt (w i))
  have e1 : ∑ i ∈ s, a i * Real.sqrt (w i) * (b i * Real.sqrt (w i)) = ∑ i ∈ s, a i * b i * w i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hs := Real.mul_self_sqrt (hw i hi)
    calc a i * Real.sqrt (w i) * (b i * Real.sqrt (w i))
        = a i * b i * (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
      _ = a i * b i * w i := by rw [hs]
  have e2 : ∑ i ∈ s, (a i * Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, a i ^ 2 * w i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have e3 : ∑ i ∈ s, (b i * Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, b i ^ 2 * w i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2, e3] at h
  exact h

lemma sum_pow_le_pow_sum (s : Finset I) (y : I → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∀ J : ℕ, 1 ≤ J → ∑ i ∈ s, y i ^ J ≤ (∑ i ∈ s, y i) ^ J := by
  intro J hJ
  induction J with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have ih' := ih hk
      have hsum0 : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg hy
      have hterm : ∀ i ∈ s, y i ^ (k + 1) ≤ y i * ∑ j ∈ s, y j ^ k := by
        intro i hi
        have h1 : y i ^ k ≤ ∑ j ∈ s, y j ^ k :=
          Finset.single_le_sum (f := fun j ↦ y j ^ k) (fun j hj ↦ pow_nonneg (hy j hj) k) hi
        calc y i ^ (k + 1) = y i * y i ^ k := by ring
          _ ≤ y i * ∑ j ∈ s, y j ^ k := mul_le_mul_of_nonneg_left h1 (hy i hi)
      calc ∑ i ∈ s, y i ^ (k + 1) ≤ ∑ i ∈ s, y i * ∑ j ∈ s, y j ^ k := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, y i) * ∑ j ∈ s, y j ^ k := by rw [Finset.sum_mul]
        _ ≤ (∑ i ∈ s, y i) * (∑ i ∈ s, y i) ^ k := mul_le_mul_of_nonneg_left ih' hsum0
        _ = (∑ i ∈ s, y i) ^ (k + 1) := by ring

lemma pow_le_rpow_of_pow_le {xb η : ℝ} (hxb0 : 0 ≤ xb) (hη0 : 0 ≤ η) {N : ℕ} (hN : 0 < N)
    (h : xb ^ N ≤ η) (k : ℕ) : xb ^ k ≤ η ^ ((k : ℝ) / (N : ℝ)) := by
  have h1 : xb = (xb ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hxb0 hN.ne').symm
  have h2 : xb ≤ η ^ ((N : ℝ)⁻¹) := by
    rw [h1]
    exact Real.rpow_le_rpow (pow_nonneg hxb0 N) h (inv_nonneg.mpr (Nat.cast_nonneg N))
  have h3 : xb ^ k ≤ (η ^ ((N : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ hxb0 h2 k
  have h4 : (η ^ ((N : ℝ)⁻¹)) ^ k = η ^ ((k : ℝ) / (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0]
    congr 1
    rw [div_eq_inv_mul]
  rw [h4] at h3
  exact h3

/-! ## Part 1. Weighted bilinear bounds in the diagonal frame -/

lemma dot_mulVec_eq_sum (Q : Matrix I I ℝ) (u v : I → ℝ) :
    u ⬝ᵥ Q *ᵥ v = ∑ i, ∑ j, u i * Q i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- The weighted square norm `Σ x_i u_i²`. -/
def wnorm (x u : I → ℝ) : ℝ := ∑ i, x i * u i ^ 2

lemma wnorm_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (u : I → ℝ) : 0 ≤ wnorm x u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (sq_nonneg _)

lemma wnorm_single (x : I → ℝ) (j : I) : wnorm x (Pi.single j (1 : ℝ)) = x j := by
  unfold wnorm
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma dot_single_left (Q : Matrix I I ℝ) (j : I) (v : I → ℝ) :
    (Pi.single j (1 : ℝ)) ⬝ᵥ Q *ᵥ v = ∑ i, Q j i * v i := by
  rw [dot_mulVec_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma dot_single_right (Q : Matrix I I ℝ) (u : I → ℝ) (i : I) :
    u ⬝ᵥ Q *ᵥ (Pi.single i (1 : ℝ)) = ∑ j, u j * Q j i := by
  rw [dot_mulVec_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **THE WEIGHTED BILINEAR BOUND**: `(uᵀ Q v)² ≤ c² (Σ x u²)(Σ x v²)`. -/
def WB (x : I → ℝ) (Q : Matrix I I ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u v : I → ℝ, (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ c ^ 2 * wnorm x u * wnorm x v

lemma WB.entry {x : I → ℝ} {Q : Matrix I I ℝ} {c : ℝ} (h : WB x Q c) (j i : I) :
    Q j i ^ 2 ≤ c ^ 2 * x j * x i := by
  have h1 := h.2 (Pi.single j 1) (Pi.single i 1)
  rw [wnorm_single, wnorm_single, dot_single_left] at h1
  have e : ∑ k, Q j k * (Pi.single i (1 : ℝ) : I → ℝ) k = Q j i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [e] at h1
  exact h1

lemma WB.row {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {Q : Matrix I I ℝ} {c : ℝ} (h : WB x Q c) (j : I) :
    ∑ i, Q j i ^ 2 / x i ≤ c ^ 2 * x j := by
  set S := ∑ i, Q j i ^ 2 / x i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hx i)
  have h1 := h.2 (Pi.single j 1) (fun i ↦ Q j i / x i)
  have e1 : (Pi.single j (1 : ℝ)) ⬝ᵥ Q *ᵥ (fun i ↦ Q j i / x i) = S := by
    rw [dot_single_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have e3 : wnorm x (fun i ↦ Q j i / x i) = S := by
    unfold wnorm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i = 0
    · simp [hxi]
    · field_simp
  rw [e1, wnorm_single, e3] at h1
  exact le_of_sq_le_mul hS0 (mul_nonneg (sq_nonneg c) (hx j)) h1

lemma WB.col {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {Q : Matrix I I ℝ} {c : ℝ} (h : WB x Q c) (i : I) :
    ∑ j, Q j i ^ 2 / x j ≤ c ^ 2 * x i := by
  set S := ∑ j, Q j i ^ 2 / x j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hx j)
  have h1 := h.2 (fun j ↦ Q j i / x j) (Pi.single i 1)
  have e1 : (fun j ↦ Q j i / x j) ⬝ᵥ Q *ᵥ (Pi.single i (1 : ℝ)) = S := by
    rw [dot_single_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have e3 : wnorm x (fun j ↦ Q j i / x j) = S := by
    unfold wnorm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : x j = 0
    · simp [hxj]
    · field_simp
  rw [e1, wnorm_single, e3] at h1
  have h2 : S ^ 2 ≤ c ^ 2 * x i * S := by nlinarith
  exact le_of_sq_le_mul hS0 (mul_nonneg (sq_nonneg c) (hx i)) h2

/-- The diagonal matrix of the weights is bounded by `1`. -/
lemma WB.diagonal {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) : WB x (Matrix.diagonal x) 1 := by
  refine ⟨zero_le_one, fun u v ↦ ?_⟩
  have e : u ⬝ᵥ Matrix.diagonal x *ᵥ v = ∑ i, u i * v i * x i := by
    rw [dot_mulVec_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal_apply_eq]
      ring
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne' _ hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [e]
  have h := weighted_cs Finset.univ x u v (fun i _ ↦ hx i)
  have e1 : wnorm x u = ∑ i, u i ^ 2 * x i := by
    unfold wnorm
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have e2 : wnorm x v = ∑ i, v i ^ 2 * x i := by
    unfold wnorm
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [e1, e2]
  linarith

/-- **THE PRODUCT RULE**: with weights in `[0, 1]` the constants multiply. -/
lemma WB.mul {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) {Q₁ Q₂ : Matrix I I ℝ}
    {c₁ c₂ : ℝ} (h₁ : WB x Q₁ c₁) (h₂ : WB x Q₂ c₂) : WB x (Q₁ * Q₂) (c₁ * c₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun u v ↦ ?_⟩
  set w : I → ℝ := Q₂ *ᵥ v with hw
  have hW0 : 0 ≤ wnorm x w := wnorm_nonneg hx0 w
  have hV0 : 0 ≤ wnorm x v := wnorm_nonneg hx0 v
  have hU0 : 0 ≤ wnorm x u := wnorm_nonneg hx0 u
  -- the weighted norm of `Q₂ v` is at most `c₂² wnorm v`
  have hkey : wnorm x w ≤ c₂ ^ 2 * wnorm x v := by
    have h := h₂.2 (fun i ↦ x i * w i) v
    have e1 : (fun i ↦ x i * w i) ⬝ᵥ Q₂ *ᵥ v = wnorm x w := by
      unfold wnorm
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw]
      ring
    have e2 : wnorm x (fun i ↦ x i * w i) ≤ wnorm x w := by
      unfold wnorm
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 := hx0 i
      have h1 := hx1 i
      have hsq : 0 ≤ w i ^ 2 := sq_nonneg _
      have hx2 : x i ^ 2 ≤ 1 := by nlinarith
      calc x i * (x i * w i) ^ 2 = x i ^ 2 * (x i * w i ^ 2) := by ring
        _ ≤ 1 * (x i * w i ^ 2) := mul_le_mul_of_nonneg_right hx2 (mul_nonneg h0 hsq)
        _ = x i * w i ^ 2 := one_mul _
    rw [e1] at h
    have h3 : wnorm x w ^ 2 ≤ c₂ ^ 2 * wnorm x v * wnorm x w := by
      have h4 : c₂ ^ 2 * wnorm x (fun i ↦ x i * w i) * wnorm x v ≤
          c₂ ^ 2 * wnorm x w * wnorm x v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (sq_nonneg _)) hV0
      nlinarith
    exact le_of_sq_le_mul hW0 (mul_nonneg (sq_nonneg _) hV0) h3
  have e : u ⬝ᵥ (Q₁ * Q₂) *ᵥ v = u ⬝ᵥ Q₁ *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec]
  rw [e]
  have h := h₁.2 u w
  calc (u ⬝ᵥ Q₁ *ᵥ w) ^ 2 ≤ c₁ ^ 2 * wnorm x u * wnorm x w := h
    _ ≤ c₁ ^ 2 * wnorm x u * (c₂ ^ 2 * wnorm x v) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg (sq_nonneg _) hU0)
    _ = (c₁ * c₂) ^ 2 * wnorm x u * wnorm x v := by ring

/-- The product rule for a nonempty list of bounded matrices. -/
lemma WB.listProd {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    ∀ (ℓ : List (Matrix I I ℝ × ℝ)), ℓ ≠ [] → (∀ p ∈ ℓ, WB x p.1 p.2) →
      WB x (ℓ.map Prod.fst).prod (ℓ.map Prod.snd).prod := by
  intro ℓ
  induction ℓ with
  | nil => intro h; exact absurd rfl h
  | cons p t ih =>
    intro _ hall
    rcases t with _ | ⟨q, t'⟩
    · have hp := hall p (List.mem_cons_self ..)
      simpa using hp
    · have hp := hall p (List.mem_cons_self ..)
      have ht := ih (List.cons_ne_nil q t') (fun r hr ↦ hall r (List.mem_cons_of_mem p hr))
      have := WB.mul hx0 hx1 hp ht
      simpa [List.map_cons, List.prod_cons] using this

/-! ## Part 2. The index-sum inequality -/

/-- The sum of the `k`-th powers of the weights off the index `i₀`. -/
def rsum (x : I → ℝ) (i₀ : I) (k : ℕ) : ℝ := ∑ i ∈ Finset.univ.erase i₀, x i ^ k

lemma rsum_nonneg {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) (k : ℕ) : 0 ≤ rsum x i₀ k :=
  Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx0 i) k

lemma rsum_anti {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I) {k k' : ℕ}
    (h : k ≤ k') : rsum x i₀ k' ≤ rsum x i₀ k :=
  Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one (hx0 i) (hx1 i) h

lemma rsum_mul_le {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) (N J : ℕ) (hJ : 1 ≤ J) :
    rsum x i₀ (N * J) ≤ rsum x i₀ N ^ J := by
  unfold rsum
  have h := sum_pow_le_pow_sum (Finset.univ.erase i₀) (fun i ↦ x i ^ N)
    (fun i _ ↦ pow_nonneg (hx0 i) N) J hJ
  have e : ∑ i ∈ Finset.univ.erase i₀, x i ^ (N * J) =
      ∑ i ∈ Finset.univ.erase i₀, (x i ^ N) ^ J :=
    Finset.sum_congr rfl fun i _ ↦ pow_mul (x i) N J
  rw [e]
  exact h

lemma sum_pow_eq_one_add_rsum {x : I → ℝ} (i₀ : I) (hi₀ : x i₀ = 1) (n : ℕ) :
    ∑ i, x i ^ n = 1 + rsum x i₀ n := by
  unfold rsum
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ n) (Finset.mem_univ i₀), hi₀, one_pow]

/-- The mixed sum off the top index, bounded by the row and column Bessel inequalities. -/
lemma mixed_sum_bound {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (i₀ : I) {xb : ℝ} (hxb0 : 0 ≤ xb)
    (hxb : ∀ i, i ≠ i₀ → x i ≤ xb) {P₁ P₂ : Matrix I I ℝ} {K₁ K₂ : ℝ}
    (h₁ : WB x P₁ K₁) (h₂ : WB x P₂ K₂) (j : I) (g : ℕ) :
    |∑ i ∈ Finset.univ.erase i₀, P₁ j i * P₂ i j * x i ^ g| ≤ xb ^ (g + 1) * K₁ * K₂ * x j := by
  have hcs := weighted_cs (Finset.univ.erase i₀) (fun i ↦ x i ^ g) (fun i ↦ P₁ j i)
    (fun i ↦ P₂ i j) (fun i _ ↦ pow_nonneg (hx0 i) g)
  have hrow := h₁.row hx0 j
  have hcol := h₂.col hx0 j
  have hpow0 : 0 ≤ xb ^ (g + 1) := pow_nonneg hxb0 _
  -- termwise: `q² x^g ≤ xb^(g+1) (q² / x)` off the top index, when `q² ≤ K² x_j x`
  have hterm : ∀ (q K : ℝ) (i : I), i ∈ Finset.univ.erase i₀ → q ^ 2 ≤ K ^ 2 * x j * x i →
      q ^ 2 * x i ^ g ≤ xb ^ (g + 1) * (q ^ 2 / x i) := by
    intro q K i hi hq
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    rcases eq_or_lt_of_le (hx0 i) with h0 | hpos
    · have hq0 : q ^ 2 = 0 := by
        have : q ^ 2 ≤ 0 := by rw [← h0] at hq; simpa using hq
        exact le_antisymm this (sq_nonneg q)
      rw [hq0]
      simp
    · have h1 : x i ^ (g + 1) ≤ xb ^ (g + 1) := pow_le_pow_left₀ (hx0 i) (hxb i hne) (g + 1)
      have h2 : q ^ 2 * x i ^ g = q ^ 2 / x i * x i ^ (g + 1) := by
        field_simp
        ring
      rw [h2, mul_comm (xb ^ (g + 1))]
      exact mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg _) hpos.le)
  have hA : ∑ i ∈ Finset.univ.erase i₀, P₁ j i ^ 2 * x i ^ g ≤ xb ^ (g + 1) * (K₁ ^ 2 * x j) := by
    calc ∑ i ∈ Finset.univ.erase i₀, P₁ j i ^ 2 * x i ^ g
        ≤ ∑ i ∈ Finset.univ.erase i₀, xb ^ (g + 1) * (P₁ j i ^ 2 / x i) :=
          Finset.sum_le_sum fun i hi ↦ hterm (P₁ j i) K₁ i hi (h₁.entry j i)
      _ = xb ^ (g + 1) * ∑ i ∈ Finset.univ.erase i₀, P₁ j i ^ 2 / x i := by rw [Finset.mul_sum]
      _ ≤ xb ^ (g + 1) * ∑ i, P₁ j i ^ 2 / x i := by
          apply mul_le_mul_of_nonneg_left _ hpow0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun i _ _ ↦ div_nonneg (sq_nonneg _) (hx0 i))
      _ ≤ xb ^ (g + 1) * (K₁ ^ 2 * x j) := mul_le_mul_of_nonneg_left hrow hpow0
  have hB : ∑ i ∈ Finset.univ.erase i₀, P₂ i j ^ 2 * x i ^ g ≤ xb ^ (g + 1) * (K₂ ^ 2 * x j) := by
    calc ∑ i ∈ Finset.univ.erase i₀, P₂ i j ^ 2 * x i ^ g
        ≤ ∑ i ∈ Finset.univ.erase i₀, xb ^ (g + 1) * (P₂ i j ^ 2 / x i) :=
          Finset.sum_le_sum fun i hi ↦ hterm (P₂ i j) K₂ i hi (by
            have := h₂.entry i j
            linarith [mul_comm (K₂ ^ 2 * x i) (x j), mul_assoc (K₂ ^ 2) (x i) (x j),
              mul_assoc (K₂ ^ 2) (x j) (x i), mul_comm (x i) (x j)])
      _ = xb ^ (g + 1) * ∑ i ∈ Finset.univ.erase i₀, P₂ i j ^ 2 / x i := by rw [Finset.mul_sum]
      _ ≤ xb ^ (g + 1) * ∑ i, P₂ i j ^ 2 / x i := by
          apply mul_le_mul_of_nonneg_left _ hpow0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun i _ _ ↦ div_nonneg (sq_nonneg _) (hx0 i))
      _ ≤ xb ^ (g + 1) * (K₂ ^ 2 * x j) := mul_le_mul_of_nonneg_left hcol hpow0
  have hA0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, P₁ j i ^ 2 * x i ^ g :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 i) g)
  have hB0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, P₂ i j ^ 2 * x i ^ g :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 i) g)
  have hrhs0 : 0 ≤ xb ^ (g + 1) * K₁ * K₂ * x j :=
    mul_nonneg (mul_nonneg (mul_nonneg hpow0 h₁.1) h₂.1) (hx0 j)
  apply abs_le_of_sq_le hrhs0
  calc (∑ i ∈ Finset.univ.erase i₀, P₁ j i * P₂ i j * x i ^ g) ^ 2
      ≤ (∑ i ∈ Finset.univ.erase i₀, P₁ j i ^ 2 * x i ^ g) *
          (∑ i ∈ Finset.univ.erase i₀, P₂ i j ^ 2 * x i ^ g) := hcs
    _ ≤ (xb ^ (g + 1) * (K₁ ^ 2 * x j)) * (xb ^ (g + 1) * (K₂ ^ 2 * x j)) :=
        mul_le_mul hA hB hB0 (le_trans hA0 hA)
    _ = (xb ^ (g + 1) * K₁ * K₂ * x j) ^ 2 := by ring

lemma num_bound (α₁ α₂ ε₁ ε₂ E ρ K₁ K₂ e r₁ r₂ : ℝ) (hα₁ : |α₁| ≤ K₁) (hα₂ : |α₂| ≤ K₂)
    (hε₁ : |ε₁| ≤ K₁ * r₁) (hε₂ : |ε₂| ≤ K₂ * r₂) (hE : |E| ≤ K₁ * K₂ * e) (hρ : 0 ≤ ρ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |α₁ * α₂ * ρ + E * (1 + ρ) - α₁ * ε₂ - ε₁ * α₂ - ε₁ * ε₂| ≤
      K₁ * K₂ * (ρ + e * (1 + ρ) + r₂ + r₁ + r₁ * r₂) := by
  have t1 : |α₁ * α₂ * ρ| ≤ K₁ * K₂ * ρ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hα₁ hα₂ (abs_nonneg _) hK₁) hρ
  have t2 : |E * (1 + ρ)| ≤ K₁ * K₂ * e * (1 + ρ) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + ρ)]
    exact mul_le_mul_of_nonneg_right hE (by linarith)
  have t3 : |α₁ * ε₂| ≤ K₁ * (K₂ * r₂) := by
    rw [abs_mul]
    exact mul_le_mul hα₁ hε₂ (abs_nonneg _) hK₁
  have t4 : |ε₁ * α₂| ≤ K₁ * r₁ * K₂ := by
    rw [abs_mul]
    exact mul_le_mul hε₁ hα₂ (abs_nonneg _) (mul_nonneg hK₁ hr₁)
  have t5 : |ε₁ * ε₂| ≤ K₁ * r₁ * (K₂ * r₂) := by
    rw [abs_mul]
    exact mul_le_mul hε₁ hε₂ (abs_nonneg _) (mul_nonneg hK₁ hr₁)
  have e : K₁ * K₂ * (ρ + e * (1 + ρ) + r₂ + r₁ + r₁ * r₂) =
      K₁ * K₂ * ρ + K₁ * K₂ * e * (1 + ρ) + K₁ * (K₂ * r₂) + K₁ * r₁ * K₂ +
        K₁ * r₁ * (K₂ * r₂) := by ring
  rw [e, abs_le]
  have a1 := abs_le.mp t1
  have a2 := abs_le.mp t2
  have a3 := abs_le.mp t3
  have a4 := abs_le.mp t4
  have a5 := abs_le.mp t5
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

set_option maxHeartbeats 1600000 in
/-- **THE INDEX-SUM INEQUALITY.** In the diagonal frame with weights `x ∈ [0, 1]`, top weight
`x i₀ = 1` and every other weight at most `xb`: the truncated two-group trace is bounded by the
product of the constants times `xb^(g+1)` plus terms carried by the sums `rsum`. -/
theorem core_bound {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I)
    (hi₀ : x i₀ = 1) {xb : ℝ} (hxb0 : 0 ≤ xb) (hxb : ∀ i, i ≠ i₀ → x i ≤ xb)
    {P₁ P₂ : Matrix I I ℝ} {K₁ K₂ : ℝ} (h₁ : WB x P₁ K₁) (h₂ : WB x P₂ K₂) (g g' s₁ s₂ n : ℕ) :
    |(∑ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g')) / (∑ i, x i ^ n) -
        (∑ i, P₁ i i * x i ^ s₁) / (∑ i, x i ^ n) *
          ((∑ i, P₂ i i * x i ^ s₂) / (∑ i, x i ^ n))| ≤
      K₁ * K₂ * (xb ^ (g + 1) + xb ^ (g' + 1) + xb ^ (g + 1) * rsum x i₀ (g' + 1) +
        rsum x i₀ n + rsum x i₀ (s₁ + 1) + rsum x i₀ (s₂ + 1) +
        rsum x i₀ (s₁ + 1) * rsum x i₀ (s₂ + 1)) := by
  have hK₁ := h₁.1
  have hK₂ := h₂.1
  have hr0 : ∀ k, 0 ≤ rsum x i₀ k := fun k ↦ rsum_nonneg hx0 i₀ k
  have hZ := sum_pow_eq_one_add_rsum i₀ hi₀ n
  set α₁ := P₁ i₀ i₀ with hα₁def
  set α₂ := P₂ i₀ i₀ with hα₂def
  have hα₁ : |α₁| ≤ K₁ := by
    apply abs_le_of_sq_le hK₁
    have := h₁.entry i₀ i₀
    rw [hi₀] at this
    simpa using this
  have hα₂ : |α₂| ≤ K₂ := by
    apply abs_le_of_sq_le hK₂
    have := h₂.entry i₀ i₀
    rw [hi₀] at this
    simpa using this
  have hdiag : ∀ (P : Matrix I I ℝ) (K : ℝ), WB x P K → ∀ i, |P i i| ≤ K * x i := by
    intro P K hP i
    apply abs_le_of_sq_le (mul_nonneg hP.1 (hx0 i))
    have := hP.entry i i
    nlinarith
  -- the one-point sums
  have hone : ∀ (P : Matrix I I ℝ) (K : ℝ), WB x P K → ∀ s : ℕ,
      ∑ i, P i i * x i ^ s = P i₀ i₀ + ∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s ∧
      |∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s| ≤ K * rsum x i₀ (s + 1) := by
    intro P K hP s
    constructor
    · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ P i i * x i ^ s) (Finset.mem_univ i₀),
        hi₀, one_pow, mul_one]
    · calc |∑ i ∈ Finset.univ.erase i₀, P i i * x i ^ s|
          ≤ ∑ i ∈ Finset.univ.erase i₀, |P i i * x i ^ s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, K * x i ^ (s + 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (hx0 i) s)]
            calc |P i i| * x i ^ s ≤ K * x i * x i ^ s :=
                  mul_le_mul_of_nonneg_right (hdiag P K hP i) (pow_nonneg (hx0 i) s)
              _ = K * x i ^ (s + 1) := by ring
        _ = K * rsum x i₀ (s + 1) := by
            unfold rsum
            rw [Finset.mul_sum]
  obtain ⟨hN1, hε₁⟩ := hone P₁ K₁ h₁ s₁
  obtain ⟨hN2, hε₂⟩ := hone P₂ K₂ h₂ s₂
  set ε₁ := ∑ i ∈ Finset.univ.erase i₀, P₁ i i * x i ^ s₁ with hε₁def
  set ε₂ := ∑ i ∈ Finset.univ.erase i₀, P₂ i i * x i ^ s₂ with hε₂def
  -- the two-point sum
  set S : I → ℝ := fun j ↦ ∑ i ∈ Finset.univ.erase i₀, P₁ j i * P₂ i j * x i ^ g with hSdef
  have hSj : ∀ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g') =
      x j ^ g' * (P₁ j i₀ * P₂ i₀ j + S j) := by
    intro j
    have h := Finset.add_sum_erase Finset.univ (fun i ↦ P₁ j i * P₂ i j * x i ^ g)
      (Finset.mem_univ i₀)
    simp only [hi₀, one_pow, mul_one] at h
    rw [hSdef]
    show _ = x j ^ g' * (P₁ j i₀ * P₂ i₀ j +
      ∑ i ∈ Finset.univ.erase i₀, P₁ j i * P₂ i j * x i ^ g)
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set T₃ := ∑ j ∈ Finset.univ.erase i₀, P₂ i₀ j * P₁ j i₀ * x j ^ g' with hT₃def
  set T₄ := ∑ j ∈ Finset.univ.erase i₀, x j ^ g' * S j with hT₄def
  have hN12 : ∑ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g') =
      α₁ * α₂ + (S i₀ + T₃ + T₄) := by
    simp_rw [hSj]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ x j ^ g' * (P₁ j i₀ * P₂ i₀ j + S j)) (Finset.mem_univ i₀), hi₀, one_pow, one_mul]
    have hsplit : ∑ j ∈ Finset.univ.erase i₀, x j ^ g' * (P₁ j i₀ * P₂ i₀ j + S j) = T₃ + T₄ := by
      rw [hT₃def, hT₄def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    ring
  have hS0 : |S i₀| ≤ xb ^ (g + 1) * K₁ * K₂ := by
    have := mixed_sum_bound hx0 i₀ hxb0 hxb h₁ h₂ i₀ g
    rwa [hi₀, mul_one] at this
  have hT₃ : |T₃| ≤ xb ^ (g' + 1) * K₁ * K₂ := by
    have := mixed_sum_bound hx0 i₀ hxb0 hxb h₂ h₁ i₀ g'
    rw [hi₀, mul_one] at this
    calc |T₃| ≤ xb ^ (g' + 1) * K₂ * K₁ := this
      _ = xb ^ (g' + 1) * K₁ * K₂ := by ring
  have hT₄ : |T₄| ≤ xb ^ (g + 1) * K₁ * K₂ * rsum x i₀ (g' + 1) := by
    calc |T₄| ≤ ∑ j ∈ Finset.univ.erase i₀, |x j ^ g' * S j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, xb ^ (g + 1) * K₁ * K₂ * x j ^ (g' + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (hx0 j) g')]
          have hj := mixed_sum_bound hx0 i₀ hxb0 hxb h₁ h₂ j g
          calc x j ^ g' * |S j| ≤ x j ^ g' * (xb ^ (g + 1) * K₁ * K₂ * x j) :=
                mul_le_mul_of_nonneg_left hj (pow_nonneg (hx0 j) g')
            _ = xb ^ (g + 1) * K₁ * K₂ * x j ^ (g' + 1) := by ring
      _ = xb ^ (g + 1) * K₁ * K₂ * rsum x i₀ (g' + 1) := by
          unfold rsum
          rw [Finset.mul_sum]
  set E := S i₀ + T₃ + T₄ with hEdef
  set e := xb ^ (g + 1) + xb ^ (g' + 1) + xb ^ (g + 1) * rsum x i₀ (g' + 1) with hedef
  have hE : |E| ≤ K₁ * K₂ * e := by
    have a1 := abs_le.mp hS0
    have a2 := abs_le.mp hT₃
    have a3 := abs_le.mp hT₄
    have ee : K₁ * K₂ * e = xb ^ (g + 1) * K₁ * K₂ + xb ^ (g' + 1) * K₁ * K₂ +
        xb ^ (g + 1) * K₁ * K₂ * rsum x i₀ (g' + 1) := by
      rw [hedef]
      ring
    rw [ee, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  set ρ := rsum x i₀ n with hρdef
  set r₁ := rsum x i₀ (s₁ + 1) with hr₁def
  set r₂ := rsum x i₀ (s₂ + 1) with hr₂def
  have hρ0 : 0 ≤ ρ := hr0 n
  have hr₁0 : 0 ≤ r₁ := hr0 _
  have hr₂0 : 0 ≤ r₂ := hr0 _
  have he0 : 0 ≤ e := by
    rw [hedef]
    have := hr0 (g' + 1)
    positivity
  rw [hN12, hN1, hN2, hZ]
  have hZpos : (0 : ℝ) < 1 + ρ := by linarith
  have hkey : (α₁ * α₂ + E) / (1 + ρ) - (α₁ + ε₁) / (1 + ρ) * ((α₂ + ε₂) / (1 + ρ)) =
      (α₁ * α₂ * ρ + E * (1 + ρ) - α₁ * ε₂ - ε₁ * α₂ - ε₁ * ε₂) / (1 + ρ) ^ 2 := by
    field_simp
    ring
  rw [hkey, abs_div, abs_of_pos (pow_pos hZpos 2), div_le_iff₀ (pow_pos hZpos 2)]
  have hnum := num_bound α₁ α₂ ε₁ ε₂ E ρ K₁ K₂ e r₁ r₂ hα₁ hα₂ hε₁ hε₂ hE hρ0 hK₁ hK₂ hr₁0 hr₂0
  refine le_trans hnum ?_
  have hKK : 0 ≤ K₁ * K₂ := mul_nonneg hK₁ hK₂
  have hsq : (1 : ℝ) + ρ ≤ (1 + ρ) ^ 2 := by nlinarith
  have hsq1 : (1 : ℝ) ≤ (1 + ρ) ^ 2 := by nlinarith
  have hrr : 0 ≤ r₁ * r₂ := mul_nonneg hr₁0 hr₂0
  have h1 : e * (1 + ρ) ≤ e * (1 + ρ) ^ 2 := mul_le_mul_of_nonneg_left hsq he0
  have h2 : ρ + r₂ + r₁ + r₁ * r₂ ≤ (ρ + r₁ + r₂ + r₁ * r₂) * (1 + ρ) ^ 2 := by
    have : 0 ≤ ρ + r₁ + r₂ + r₁ * r₂ := by positivity
    nlinarith
  have hgoal : ρ + e * (1 + ρ) + r₂ + r₁ + r₁ * r₂ ≤
      (e + ρ + r₁ + r₂ + r₁ * r₂) * (1 + ρ) ^ 2 := by
    calc ρ + e * (1 + ρ) + r₂ + r₁ + r₁ * r₂
        = e * (1 + ρ) + (ρ + r₂ + r₁ + r₁ * r₂) := by ring
      _ ≤ e * (1 + ρ) ^ 2 + (ρ + r₁ + r₂ + r₁ * r₂) * (1 + ρ) ^ 2 := add_le_add h1 h2
      _ = (e + ρ + r₁ + r₂ + r₁ * r₂) * (1 + ρ) ^ 2 := by ring
  have hfinal : K₁ * K₂ * (ρ + e * (1 + ρ) + r₂ + r₁ + r₁ * r₂) ≤
      K₁ * K₂ * (e + ρ + r₁ + r₂ + r₁ * r₂) * (1 + ρ) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hgoal hKK
    linarith [mul_assoc (K₁ * K₂) (e + ρ + r₁ + r₂ + r₁ * r₂) ((1 + ρ) ^ 2)]
  exact hfinal

/-- **THE INDEX-SUM INEQUALITY WITH A RATE**: if the sum of the `N`-th powers of the weights off the
top is at most `η ≤ 1`, the bound is `η^((g+1)/N)` up to `6 η^⌊(g'+1)/N⌋`. -/
theorem core_bound_eta {x : I → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i₀ : I)
    (hi₀ : x i₀ = 1) {xb : ℝ} (hxb0 : 0 ≤ xb) (hxb1 : xb ≤ 1) (hxb : ∀ i, i ≠ i₀ → x i ≤ xb)
    {P₁ P₂ : Matrix I I ℝ} {K₁ K₂ : ℝ} (h₁ : WB x P₁ K₁) (h₂ : WB x P₂ K₂)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hrN : rsum x i₀ N ≤ η) (hxbN : xb ^ N ≤ η)
    (g g' s₁ s₂ n : ℕ) (hg' : N ≤ g' + 1) (hn : g' + 1 ≤ n) (hs₁ : g' ≤ s₁) (hs₂ : g' ≤ s₂) :
    |(∑ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g')) / (∑ i, x i ^ n) -
        (∑ i, P₁ i i * x i ^ s₁) / (∑ i, x i ^ n) *
          ((∑ i, P₂ i i * x i ^ s₂) / (∑ i, x i ^ n))| ≤
      K₁ * K₂ * (η ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) + 6 * η ^ ((g' + 1) / N)) := by
  have hcore := core_bound hx0 hx1 i₀ hi₀ hxb0 hxb h₁ h₂ g g' s₁ s₂ n
  refine le_trans hcore ?_
  have hKK : 0 ≤ K₁ * K₂ := mul_nonneg h₁.1 h₂.1
  apply mul_le_mul_of_nonneg_left _ hKK
  set J := (g' + 1) / N with hJ
  have hJ1 : 1 ≤ J := (Nat.one_le_div_iff hN).mpr hg'
  have hNJ : N * J ≤ g' + 1 := Nat.mul_div_le (g' + 1) N
  have hηJ0 : 0 ≤ η ^ J := pow_nonneg hη0 J
  have hηJ1 : η ^ J ≤ 1 := pow_le_one₀ hη0 hη1
  have hr : ∀ k, g' + 1 ≤ k → rsum x i₀ k ≤ η ^ J := by
    intro k hk
    calc rsum x i₀ k ≤ rsum x i₀ (N * J) := rsum_anti hx0 hx1 i₀ (le_trans hNJ hk)
      _ ≤ rsum x i₀ N ^ J := rsum_mul_le hx0 i₀ N J hJ1
      _ ≤ η ^ J := pow_le_pow_left₀ (rsum_nonneg hx0 i₀ N) hrN J
  have hr0 : ∀ k, 0 ≤ rsum x i₀ k := fun k ↦ rsum_nonneg hx0 i₀ k
  have hxbg' : xb ^ (g' + 1) ≤ η ^ J := by
    calc xb ^ (g' + 1) ≤ xb ^ (N * J) := pow_le_pow_of_le_one hxb0 hxb1 hNJ
      _ = (xb ^ N) ^ J := pow_mul xb N J
      _ ≤ η ^ J := pow_le_pow_left₀ (pow_nonneg hxb0 N) hxbN J
  have hxbg1 : xb ^ (g + 1) ≤ 1 := pow_le_one₀ hxb0 hxb1
  have hxbg0 : 0 ≤ xb ^ (g + 1) := pow_nonneg hxb0 _
  have hxbrpow : xb ^ (g + 1) ≤ η ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    pow_le_rpow_of_pow_le hxb0 hη0 hN hxbN (g + 1)
  have t1 := hr (g' + 1) le_rfl
  have t2 := hr n hn
  have t3 := hr (s₁ + 1) (by omega)
  have t4 := hr (s₂ + 1) (by omega)
  have t5 : xb ^ (g + 1) * rsum x i₀ (g' + 1) ≤ η ^ J := by
    calc xb ^ (g + 1) * rsum x i₀ (g' + 1) ≤ 1 * η ^ J :=
          mul_le_mul hxbg1 t1 (hr0 _) zero_le_one
      _ = η ^ J := one_mul _
  have t6 : rsum x i₀ (s₁ + 1) * rsum x i₀ (s₂ + 1) ≤ η ^ J := by
    calc rsum x i₀ (s₁ + 1) * rsum x i₀ (s₂ + 1) ≤ η ^ J * 1 :=
          mul_le_mul t3 (le_trans t4 hηJ1) (hr0 _) hηJ0
      _ = η ^ J := mul_one _
  linarith

/-! ## Part 3. From the Gram form to the diagonal frame -/

/-- **THE BOUND OF AN INSERTION RELATIVE TO THE GRAM FORM `G`**:
`(uᵀ Q v)² ≤ c² (uᵀ G u)(vᵀ G v)`. -/
def GBound (G Q : Matrix I I ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u v : I → ℝ, (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ c ^ 2 * (u ⬝ᵥ G *ᵥ u) * (v ⬝ᵥ G *ᵥ v)

section Frame

variable {G U : Matrix I I ℝ} {lam : I → ℝ}

/-- conjugation into the eigenframe and normalisation by the top eigenvalue -/
def hatn (U : Matrix I I ℝ) (lam0 : ℝ) (Q : Matrix I I ℝ) : Matrix I I ℝ :=
  lam0⁻¹ • (Uᵀ * Q * U)

lemma dot_hat (U Q : Matrix I I ℝ) (u v : I → ℝ) :
    u ⬝ᵥ (Uᵀ * Q * U) *ᵥ v = (U *ᵥ u) ⬝ᵥ Q *ᵥ (U *ᵥ v) := by
  have e1 : (Uᵀ * Q * U) *ᵥ v = Uᵀ *ᵥ (Q *ᵥ (U *ᵥ v)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma dot_gram (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) (u : I → ℝ) :
    (U *ᵥ u) ⬝ᵥ G *ᵥ (U *ᵥ u) = ∑ i, lam i * u i ^ 2 := by
  have e0 : Uᵀ * G * U = Matrix.diagonal lam := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  rw [← dot_hat, e0, dot_mulVec_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne' _ hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma hatn_gram (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) (lam0 : ℝ) :
    hatn U lam0 G = Matrix.diagonal (fun i ↦ lam i / lam0) := by
  unfold hatn
  have e0 : Uᵀ * G * U = Matrix.diagonal lam := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  rw [e0]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply_eq, div_eq_inv_mul]
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma WB_hatn (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) {lam0 : ℝ}
    (hlam0 : 0 < lam0) {Q : Matrix I I ℝ} {c : ℝ} (h : GBound G Q c) :
    WB (fun i ↦ lam i / lam0) (hatn U lam0 Q) c := by
  refine ⟨h.1, fun u v ↦ ?_⟩
  have e1 : u ⬝ᵥ hatn U lam0 Q *ᵥ v = lam0⁻¹ * ((U *ᵥ u) ⬝ᵥ Q *ᵥ (U *ᵥ v)) := by
    unfold hatn
    rw [Matrix.smul_mulVec, dotProduct_smul, dot_hat, smul_eq_mul]
  have hw : ∀ w : I → ℝ, wnorm (fun i ↦ lam i / lam0) w =
      lam0⁻¹ * ((U *ᵥ w) ⬝ᵥ G *ᵥ (U *ᵥ w)) := by
    intro w
    rw [dot_gram hspec hUtU]
    unfold wnorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    show lam i / lam0 * w i ^ 2 = lam0⁻¹ * (lam i * w i ^ 2)
    rw [div_eq_inv_mul]
    ring
  rw [e1, hw u, hw v]
  have hb := h.2 (U *ᵥ u) (U *ᵥ v)
  have hinv : 0 ≤ lam0⁻¹ ^ 2 := sq_nonneg _
  calc (lam0⁻¹ * ((U *ᵥ u) ⬝ᵥ Q *ᵥ (U *ᵥ v))) ^ 2
      = lam0⁻¹ ^ 2 * ((U *ᵥ u) ⬝ᵥ Q *ᵥ (U *ᵥ v)) ^ 2 := by ring
    _ ≤ lam0⁻¹ ^ 2 * (c ^ 2 * ((U *ᵥ u) ⬝ᵥ G *ᵥ (U *ᵥ u)) * ((U *ᵥ v) ⬝ᵥ G *ᵥ (U *ᵥ v))) :=
        mul_le_mul_of_nonneg_left hb hinv
    _ = c ^ 2 * (lam0⁻¹ * ((U *ᵥ u) ⬝ᵥ G *ᵥ (U *ᵥ u))) *
          (lam0⁻¹ * ((U *ᵥ v) ⬝ᵥ G *ᵥ (U *ᵥ v))) := by ring

/-- the trace of an ordered product, in the normalised eigenframe -/
lemma trace_listProd_hatn (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (lam0 : ℝ)
    (hlam0 : lam0 ≠ 0) :
    ∀ L : List (Matrix I I ℝ),
      (L.map (hatn U lam0)).prod = (lam0⁻¹) ^ L.length • (Uᵀ * L.prod * U) := by
  intro L
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul, Matrix.mul_one]
    exact hUtU.symm
  | cons A t ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons, List.length_cons]
    unfold hatn
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · rw [pow_succ]
      ring
    · calc Uᵀ * A * U * (Uᵀ * t.prod * U) = Uᵀ * A * (U * Uᵀ) * t.prod * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᵀ * (A * t.prod) * U := by
            rw [hUUt, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

lemma trace_listProd (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {lam0 : ℝ} (hlam0 : lam0 ≠ 0)
    (L : List (Matrix I I ℝ)) :
    L.prod.trace = lam0 ^ L.length * ((L.map (hatn U lam0)).prod).trace := by
  rw [trace_listProd_hatn hUUt hUtU lam0 hlam0 L, Matrix.trace_smul, smul_eq_mul]
  have e : (Uᵀ * L.prod * U).trace = L.prod.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  rw [e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam0, one_pow, one_mul]

end Frame

lemma trace_two_diag (P₁ P₂ : Matrix I I ℝ) (a b : I → ℝ) :
    (P₁ * Matrix.diagonal a * P₂ * Matrix.diagonal b).trace =
      ∑ j, ∑ i, P₁ j i * a i * (P₂ i j * b j) := by
  rw [Matrix.mul_assoc (P₁ * Matrix.diagonal a) P₂ (Matrix.diagonal b), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]

lemma trace_one_diag (P : Matrix I I ℝ) (a : I → ℝ) :
    (P * Matrix.diagonal a).trace = ∑ i, P i i * a i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]

/-- **CLUSTERING OF A CYCLIC TRANSFER TRACE, IN A GIVEN EIGENFRAME.** -/
theorem transfer_cluster_bound_of_frame {G U : Matrix I I ℝ} {lam : I → ℝ}
    (hspec : G = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hlam : ∀ i, 0 ≤ lam i) (i₀ : I) (hmax : ∀ i, lam i ≤ lam i₀) (hpos : 0 < lam i₀)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdef : (G ^ N).trace ^ 2 ≤ (1 + η) * (G ^ (2 * N)).trace)
    (ℓ₁ ℓ₂ : List (Matrix I I ℝ × ℝ)) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (hb₁ : ∀ p ∈ ℓ₁, GBound G p.1 p.2) (hb₂ : ∀ p ∈ ℓ₂, GBound G p.1 p.2)
    (g g' : ℕ) (hg' : N ≤ g' + 1) :
    |((ℓ₁.map Prod.fst).prod * G ^ g * (ℓ₂.map Prod.fst).prod * G ^ g').trace /
          (G ^ (ℓ₁.length + g + ℓ₂.length + g')).trace -
        ((ℓ₁.map Prod.fst).prod * G ^ (g + ℓ₂.length + g')).trace /
            (G ^ (ℓ₁.length + g + ℓ₂.length + g')).trace *
          (((ℓ₂.map Prod.fst).prod * G ^ (ℓ₁.length + g + g')).trace /
            (G ^ (ℓ₁.length + g + ℓ₂.length + g')).trace)| ≤
      (ℓ₁.map Prod.snd).prod * (ℓ₂.map Prod.snd).prod *
        (η ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) + 6 * η ^ ((g' + 1) / N)) := by
  set lam0 := lam i₀ with hlam0def
  have hlam0ne : lam0 ≠ 0 := hpos.ne'
  set x : I → ℝ := fun i ↦ lam i / lam0 with hxdef
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ div_nonneg (hlam i) hpos.le
  have hx1 : ∀ i, x i ≤ 1 := fun i ↦ (div_le_one hpos).mpr (hmax i)
  have hxi₀ : x i₀ = 1 := div_self hlam0ne
  set D : Matrix I I ℝ := Matrix.diagonal x with hDdef
  have hD : hatn U lam0 G = D := hatn_gram hspec hUtU lam0
  have hDpow : ∀ k : ℕ, D ^ k = Matrix.diagonal (fun i ↦ x i ^ k) := by
    intro k
    rw [hDdef, Matrix.diagonal_pow]
    rfl
  -- the hatted products
  set P₁ := ((ℓ₁.map Prod.fst).map (hatn U lam0)).prod with hP₁
  set P₂ := ((ℓ₂.map Prod.fst).map (hatn U lam0)).prod with hP₂
  have hWB : ∀ ℓ : List (Matrix I I ℝ × ℝ), ℓ ≠ [] → (∀ p ∈ ℓ, GBound G p.1 p.2) →
      WB x ((ℓ.map Prod.fst).map (hatn U lam0)).prod (ℓ.map Prod.snd).prod := by
    intro ℓ hne hb
    have h := WB.listProd hx0 hx1 (ℓ.map fun p ↦ (hatn U lam0 p.1, p.2))
      (by simpa using hne)
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact WB_hatn hspec hUtU hpos (hb p hp))
    have e1 : (ℓ.map fun p ↦ (hatn U lam0 p.1, p.2)).map Prod.fst =
        (ℓ.map Prod.fst).map (hatn U lam0) := by
      simp [List.map_map, Function.comp_def]
    have e2 : (ℓ.map fun p ↦ (hatn U lam0 p.1, p.2)).map Prod.snd = ℓ.map Prod.snd := by
      simp [List.map_map, Function.comp_def]
    rw [e1, e2] at h
    exact h
  have hW₁ := hWB ℓ₁ hne₁ hb₁
  have hW₂ := hWB ℓ₂ hne₂ hb₂
  -- traces of powers of `G`
  have hGpow : ∀ k : ℕ, (G ^ k).trace = lam0 ^ k * ∑ i, x i ^ k := by
    intro k
    have h := trace_listProd hUUt hUtU hlam0ne (List.replicate k G)
    rw [List.prod_replicate, List.length_replicate, List.map_replicate, List.prod_replicate,
      hD, hDpow, Matrix.trace_diagonal] at h
    exact h
  -- the excited sum at `N` is at most `η`
  have hrN : rsum x i₀ N ≤ η := by
    have h1 := hGpow N
    have h2 := hGpow (2 * N)
    rw [sum_pow_eq_one_add_rsum i₀ hxi₀] at h1 h2
    rw [h1, h2] at hdef
    have hr1 := rsum_nonneg hx0 i₀ N
    have hr2 := rsum_nonneg hx0 i₀ (2 * N)
    have hanti : rsum x i₀ (2 * N) ≤ rsum x i₀ N := rsum_anti hx0 hx1 i₀ (by omega)
    have hpowpos : 0 < lam0 ^ (2 * N) := pow_pos hpos _
    have e : (lam0 ^ N * (1 + rsum x i₀ N)) ^ 2 = lam0 ^ (2 * N) * (1 + rsum x i₀ N) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm N 2]
    rw [e] at hdef
    have h3 : lam0 ^ (2 * N) * (1 + rsum x i₀ N) ^ 2 ≤
        lam0 ^ (2 * N) * ((1 + η) * (1 + rsum x i₀ (2 * N))) := by linarith
    have h4 : (1 + rsum x i₀ N) ^ 2 ≤ (1 + η) * (1 + rsum x i₀ (2 * N)) :=
      le_of_mul_le_mul_left h3 hpowpos
    have h5 : (1 + η) * (1 + rsum x i₀ (2 * N)) ≤ (1 + η) * (1 + rsum x i₀ N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : (1 + rsum x i₀ N) * (1 + rsum x i₀ N) ≤ (1 + η) * (1 + rsum x i₀ N) := by
      nlinarith
    have h7 : 1 + rsum x i₀ N ≤ 1 + η := le_of_mul_le_mul_right h6 (by linarith)
    linarith
  -- the bound `xb` on the excited weights
  obtain ⟨xb, hxb0, hxb1, hxb, hxbN⟩ : ∃ xb : ℝ, 0 ≤ xb ∧ xb ≤ 1 ∧ (∀ i, i ≠ i₀ → x i ≤ xb) ∧
      xb ^ N ≤ η := by
    rcases (Finset.univ.erase i₀).eq_empty_or_nonempty with hempty | hnonempty
    · refine ⟨0, le_rfl, zero_le_one, fun i hi ↦ ?_, ?_⟩
      · have : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [hempty] at this
        exact absurd this (Finset.notMem_empty i)
      · rw [zero_pow hN.ne']
        exact hη0
    · obtain ⟨i₁, hi₁, hmax₁⟩ := Finset.exists_max_image (Finset.univ.erase i₀) x hnonempty
      refine ⟨x i₁, hx0 i₁, hx1 i₁, fun i hi ↦ hmax₁ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), ?_⟩
      have h1 : x i₁ ^ N ≤ rsum x i₀ N :=
        Finset.single_le_sum (f := fun i ↦ x i ^ N) (fun i _ ↦ pow_nonneg (hx0 i) N) hi₁
      linarith
  -- the three numerators as traces of ordered lists of the length `n`
  set n := ℓ₁.length + g + ℓ₂.length + g' with hn
  have hlen₁ : 1 ≤ ℓ₁.length := List.length_pos_iff.mpr hne₁
  have hlen₂ : 1 ≤ ℓ₂.length := List.length_pos_iff.mpr hne₂
  have hT12 : ((ℓ₁.map Prod.fst).prod * G ^ g * (ℓ₂.map Prod.fst).prod * G ^ g').trace =
      lam0 ^ n * ∑ j, ∑ i, P₁ j i * x i ^ g * (P₂ i j * x j ^ g') := by
    have h := trace_listProd hUUt hUtU hlam0ne
      (ℓ₁.map Prod.fst ++ List.replicate g G ++ ℓ₂.map Prod.fst ++ List.replicate g' G)
    simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
      List.length_append, List.length_map, List.length_replicate, hD, hDpow] at h
    rw [h, trace_two_diag]
  have hT1 : ((ℓ₁.map Prod.fst).prod * G ^ (g + ℓ₂.length + g')).trace =
      lam0 ^ n * ∑ i, P₁ i i * x i ^ (g + ℓ₂.length + g') := by
    have h := trace_listProd hUUt hUtU hlam0ne
      (ℓ₁.map Prod.fst ++ List.replicate (g + ℓ₂.length + g') G)
    simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
      List.length_append, List.length_map, List.length_replicate, hD, hDpow] at h
    rw [h, trace_one_diag]
    have hl : ℓ₁.length + (g + ℓ₂.length + g') = n := by omega
    rw [hl]
  have hT2 : ((ℓ₂.map Prod.fst).prod * G ^ (ℓ₁.length + g + g')).trace =
      lam0 ^ n * ∑ i, P₂ i i * x i ^ (ℓ₁.length + g + g') := by
    have h := trace_listProd hUUt hUtU hlam0ne
      (ℓ₂.map Prod.fst ++ List.replicate (ℓ₁.length + g + g') G)
    simp only [List.prod_append, List.prod_replicate, List.map_append, List.map_replicate,
      List.length_append, List.length_map, List.length_replicate, hD, hDpow] at h
    rw [h, trace_one_diag]
    have hl : ℓ₂.length + (ℓ₁.length + g + g') = n := by omega
    rw [hl]
  have hZ := hGpow n
  have hpn : lam0 ^ n ≠ 0 := pow_ne_zero n hlam0ne
  rw [hT12, hT1, hT2, hZ, mul_div_mul_left _ _ hpn, mul_div_mul_left _ _ hpn,
    mul_div_mul_left _ _ hpn]
  exact core_bound_eta hx0 hx1 i₀ hxi₀ hxb0 hxb1 hxb hW₁ hW₂ hN hη0 hη1 hrN hxbN g g'
    (g + ℓ₂.length + g') (ℓ₁.length + g + g') n hg' (by omega) (by omega) (by omega)

/-- **CLUSTERING OF A CYCLIC TRANSFER TRACE** (`G` real symmetric with nonnegative eigenvalues and
positive trace). -/
theorem transfer_cluster_bound (G : Matrix I I ℝ) (hG : G.IsHermitian)
    (hpsd : ∀ i, 0 ≤ hG.eigenvalues i) (htr : 0 < G.trace)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdef : (G ^ N).trace ^ 2 ≤ (1 + η) * (G ^ (2 * N)).trace)
    (ℓ₁ ℓ₂ : List (Matrix I I ℝ × ℝ)) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (hb₁ : ∀ p ∈ ℓ₁, GBound G p.1 p.2) (hb₂ : ∀ p ∈ ℓ₂, GBound G p.1 p.2)
    (g g' : ℕ) (hg' : N ≤ g' + 1) :
    |((ℓ₁.map Prod.fst).prod * G ^ g * (ℓ₂.map Prod.fst).prod * G ^ g').trace /
          (G ^ (ℓ₁.length + g + ℓ₂.length + g')).trace -
        ((ℓ₁.map Prod.fst).prod * G ^ (g + ℓ₂.length + g')).trace /
            (G ^ (ℓ₁.length + g + ℓ₂.length + g')).trace *
          (((ℓ₂.map Prod.fst).prod * G ^ (ℓ₁.length + g + g')).trace /
            (G ^ (ℓ₁.length + g + ℓ₂.length + g')).trace)| ≤
      (ℓ₁.map Prod.snd).prod * (ℓ₂.map Prod.snd).prod *
        (η ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) + 6 * η ^ ((g' + 1) / N)) := by
  set U : Matrix I I ℝ := hG.eigenvectorUnitary.1 with hUdef
  have hspecH : G = U * Matrix.diagonal hG.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hG.spectral_theorem
  have hUUH : Uᴴ * U = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).1
  have hUUH' : U * Uᴴ = 1 := (Unitary.mem_iff.mp hG.eigenvectorUnitary.2).2
  have hT : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  rw [hT] at hspecH hUUH hUUH'
  -- a top eigenvalue, positive because the trace is
  have htrace : G.trace = ∑ i, hG.eigenvalues i := by
    have h2 : (Uᵀ * G * U).trace = G.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUH', Matrix.one_mul]
    have e0 : Uᵀ * G * U = Matrix.diagonal hG.eigenvalues := by
      conv_lhs => rw [hspecH]
      calc Uᵀ * (U * Matrix.diagonal hG.eigenvalues * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal hG.eigenvalues * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hG.eigenvalues := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
    rw [← h2, e0, Matrix.trace_diagonal]
  have hne : Nonempty I := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [htrace] at htr
    simp at htr
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ hG.eigenvalues
    (Finset.univ_nonempty)
  have hpos : 0 < hG.eigenvalues i₀ := by
    by_contra hle
    push Not at hle
    have : ∑ i, hG.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hmax i (Finset.mem_univ i)) hle
    rw [htrace] at htr
    linarith
  exact transfer_cluster_bound_of_frame hspecH hUUH hUUH' hpsd i₀
    (fun i ↦ hmax i (Finset.mem_univ i)) hpos hN hη0 hη1 hdef ℓ₁ ℓ₂ hne₁ hne₂ hb₁ hb₂ g g' hg'

end

end Aperanton.TransferClusterBound

#print axioms Aperanton.TransferClusterBound.core_bound
#print axioms Aperanton.TransferClusterBound.transfer_cluster_bound
