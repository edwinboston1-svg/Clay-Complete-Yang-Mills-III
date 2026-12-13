/-
  Aperanton/ClusterTraceInequality.lean -- Spectral-Free Periodic Transfer-Matrix Cluster Bound
  and Degenerate-Vacuum Two-Sided Sharpness Control.

  For a real symmetric positive semidefinite matrix `T` (a transfer matrix) and ANY real matrix `B`
  (an insertion), the swap-defect hypothesis `(tr T^N)^2 <= (1 + rho^N) tr T^(2N)` bounds the
  connected two-point function on the periodic lattice of time extent `L = a + r + 2 w`:

    | tr(T^r B T^a B^T) tr(T^L) - tr(B T^(a+r+w))^2 |
        <= f^2 (1 + rho^N) (rho^r + 5 rho^(a-N)) tr(T^L)^2 ,

  given the two positivity bounds `tr(T^r' B T^N B^T) <= f^2 tr(T^(N+r'+2w))`, `r' = 0, r`.
  The first term is the decay over the `r` transfer steps between the insertions; the second is
  the finite-size term and tends to `0` with the time extent. No spectral gap is assumed: it is
  derived from the swap defect (every eigenvalue but the top one is at most `rho` times the top).
  Conversely, `degenerate_top_eigenvalue_breaks_cluster` proves two-sided sharpness: when `rho = 1`
  (`T = 1` on `Fin 2`, `B = diag(1, -1)`), the connected numerator equals `4` identically for all
  separations `r : ℕ`, never decaying as `r → ∞`.
  No sorry, no axiom, no native_decide.
-/
import Mathlib
import Aperanton.Transfer

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.flexible false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.ClusterTrace

open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The cluster inequality on the spectrum.** `lam` are the eigenvalues (all `>= 0`, `i₀` a top
one), `b` the insertion in the eigenbasis. -/
theorem cluster_sum_inequality
    (lam : I → ℝ) (b : I → I → ℝ) (i₀ : I) (N a r w : ℕ) (ρ f : ℝ)
    (hN : 0 < N) (haN : N ≤ a)
    (hlam0 : ∀ i, 0 ≤ lam i) (hΛ : 0 < lam i₀) (hmax : ∀ i, lam i ≤ lam i₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdef : (∑ i, lam i ^ N) ^ 2 ≤ (1 + ρ ^ N) * ∑ i, lam i ^ (2 * N))
    (hb0 : ∑ j, (∑ i, b i j ^ 2) * lam j ^ N ≤ f ^ 2 * ∑ i, lam i ^ (N + 2 * w))
    (hbr : ∑ j, (∑ i, lam i ^ r * b i j ^ 2) * lam j ^ N ≤
      f ^ 2 * ∑ i, lam i ^ (N + r + 2 * w)) :
    |(∑ j, (∑ i, lam i ^ r * b i j ^ 2) * lam j ^ a) * (∑ i, lam i ^ (a + r + 2 * w))
        - (∑ i, b i i * lam i ^ (a + r + w)) ^ 2|
      ≤ f ^ 2 * (1 + ρ ^ N) * (ρ ^ r + 5 * ρ ^ (a - N)) *
          (∑ i, lam i ^ (a + r + 2 * w)) ^ 2 := by
  classical
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = lam i₀ := ⟨_, rfl⟩
  have hΛpos : 0 < Λ := hΛdef ▸ hΛ
  have hmax' : ∀ i, lam i ≤ Λ := fun i => hΛdef ▸ hmax i
  obtain ⟨E, hE⟩ : ∃ E : Finset I, E = (univ : Finset I).erase i₀ := ⟨_, rfl⟩
  have hsplit : ∀ g : I → ℝ, ∑ i, g i = g i₀ + ∑ i ∈ E, g i := fun g => by
    rw [hE]; exact (Finset.add_sum_erase univ g (mem_univ i₀)).symm
  have hρN0 : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  have hu1 : 1 ≤ 1 + ρ ^ N := by linarith
  have hu0 : 0 < 1 + ρ ^ N := by linarith
  have hΛN : 0 < Λ ^ N := pow_pos hΛpos N
  have hρΛ0 : 0 ≤ ρ * Λ := mul_nonneg hρ0 hΛpos.le
  have hpow0 : ∀ (i : I) (n : ℕ), 0 ≤ lam i ^ n := fun i n => pow_nonneg (hlam0 i) n
  -- Step A: the excited weight at exponent `N`
  have hSN : ∑ i ∈ E, lam i ^ N ≤ ρ ^ N * Λ ^ N := by
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ E, lam i ^ N := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun i _ => hpow0 i N
    have h2N : ∑ i ∈ E, lam i ^ (2 * N) ≤ Λ ^ N * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : lam i ^ (2 * N) = lam i ^ N * lam i ^ N := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlam0 i) (hmax' i) N) (hpow0 i N)
    have e1 : ∑ i, lam i ^ N = Λ ^ N + S := by
      rw [hsplit (fun i => lam i ^ N), hS, hΛdef]
    have e2 : ∑ i, lam i ^ (2 * N) = Λ ^ (2 * N) + ∑ i ∈ E, lam i ^ (2 * N) := by
      rw [hsplit (fun i => lam i ^ (2 * N)), hΛdef]
    rw [e1, e2] at hdef
    have hΛ2N : Λ ^ (2 * N) = Λ ^ N * Λ ^ N := by ring
    have h1 : (Λ ^ N + S) * (Λ ^ N + S) ≤ ((1 + ρ ^ N) * Λ ^ N) * (Λ ^ N + S) := by
      calc (Λ ^ N + S) * (Λ ^ N + S) = (Λ ^ N + S) ^ 2 := by ring
        _ ≤ (1 + ρ ^ N) * (Λ ^ (2 * N) + ∑ i ∈ E, lam i ^ (2 * N)) := hdef
        _ ≤ (1 + ρ ^ N) * (Λ ^ N * Λ ^ N + Λ ^ N * S) := by
            rw [hΛ2N]
            exact mul_le_mul_of_nonneg_left (by linarith) hu0.le
        _ = ((1 + ρ ^ N) * Λ ^ N) * (Λ ^ N + S) := by ring
    have h2 : Λ ^ N + S ≤ (1 + ρ ^ N) * Λ ^ N := le_of_mul_le_mul_right h1 (by linarith)
    rw [← hS]
    linarith
  -- Step B: every other eigenvalue is at most `ρ Λ`
  have hsmall : ∀ i ∈ E, lam i ≤ ρ * Λ := by
    intro i hi
    have h1 : lam i ^ N ≤ ∑ j ∈ E, lam j ^ N :=
      Finset.single_le_sum (f := fun j => lam j ^ N) (fun j _ => hpow0 j N) hi
    have h2 : lam i ^ N ≤ (ρ * Λ) ^ N := by
      rw [mul_pow]
      exact h1.trans hSN
    exact le_of_pow_le_pow_left₀ hN.ne' hρΛ0 h2
  -- Step C: the excited weight at every exponent `n ≥ N`
  have hSn : ∀ n, N ≤ n → ∑ i ∈ E, lam i ^ n ≤ (ρ * Λ) ^ n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc ∑ i ∈ E, lam i ^ (N + k) = ∑ i ∈ E, lam i ^ N * lam i ^ k :=
          Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ E, lam i ^ N * (ρ * Λ) ^ k := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlam0 i) (hsmall i hi) k) (hpow0 i N)
      _ = (∑ i ∈ E, lam i ^ N) * (ρ * Λ) ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ (ρ ^ N * Λ ^ N) * (ρ * Λ) ^ k :=
          mul_le_mul_of_nonneg_right hSN (pow_nonneg hρΛ0 k)
      _ = (ρ * Λ) ^ (N + k) := by ring
  -- Step D: the partition sums
  have hZsplit : ∀ n, ∑ i, lam i ^ n = Λ ^ n + ∑ i ∈ E, lam i ^ n := fun n => by
    rw [hsplit (fun i => lam i ^ n), hΛdef]
  have hSn0 : ∀ n, 0 ≤ ∑ i ∈ E, lam i ^ n := fun n =>
    Finset.sum_nonneg fun i _ => hpow0 i n
  have hZlow : ∀ n, Λ ^ n ≤ ∑ i, lam i ^ n := fun n => by
    rw [hZsplit n]; linarith [hSn0 n]
  have hZup : ∀ n, N ≤ n → ∑ i, lam i ^ n ≤ (1 + ρ ^ N) * Λ ^ n := fun n hn => by
    rw [hZsplit n]
    have h1 := hSn n hn
    have h2 : (ρ * Λ) ^ n ≤ ρ ^ N * Λ ^ n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1 hn) (pow_nonneg hΛpos.le n)
    linarith
  -- Step E: the columns of the insertion
  obtain ⟨col, hcol⟩ : ∃ col : I → ℝ, col = fun j => ∑ i, b i j ^ 2 := ⟨_, rfl⟩
  have hcol0 : ∀ j, 0 ≤ col j := fun j => by
    rw [hcol]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ0 : 0 ≤ ∑ j ∈ E, col j * lam j ^ N :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hcol0 j) (hpow0 j N)
  have hb0' : col i₀ * Λ ^ N + ∑ j ∈ E, col j * lam j ^ N ≤
      f ^ 2 * ((1 + ρ ^ N) * Λ ^ (N + 2 * w)) := by
    have h : ∑ j, col j * lam j ^ N ≤ f ^ 2 * ∑ i, lam i ^ (N + 2 * w) := by
      rw [hcol]; exact hb0
    rw [hsplit (fun j => col j * lam j ^ N), ← hΛdef] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hZup _ (Nat.le_add_right N _)) (sq_nonneg f))
  have hC0 : col i₀ ≤ f ^ 2 * (1 + ρ ^ N) * Λ ^ (2 * w) := by
    have h1 : col i₀ * Λ ^ N ≤ (f ^ 2 * (1 + ρ ^ N) * Λ ^ (2 * w)) * Λ ^ N := by
      have h2 : f ^ 2 * ((1 + ρ ^ N) * Λ ^ (N + 2 * w)) =
          (f ^ 2 * (1 + ρ ^ N) * Λ ^ (2 * w)) * Λ ^ N := by ring
      linarith
    exact le_of_mul_le_mul_right h1 hΛN
  have hQ : ∑ j ∈ E, col j * lam j ^ N ≤ f ^ 2 * (1 + ρ ^ N) * Λ ^ (N + 2 * w) := by
    have h3 : 0 ≤ col i₀ * Λ ^ N := mul_nonneg (hcol0 i₀) hΛN.le
    linarith
  -- Step F: the weighted columns
  obtain ⟨colr, hcolr⟩ : ∃ colr : I → ℝ, colr = fun j => ∑ i, lam i ^ r * b i j ^ 2 := ⟨_, rfl⟩
  have hcolr0 : ∀ j, 0 ≤ colr j := fun j => by
    rw [hcolr]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hpow0 i r) (sq_nonneg _)
  have hQr : ∑ j ∈ E, colr j * lam j ^ N ≤ f ^ 2 * (1 + ρ ^ N) * Λ ^ (N + r + 2 * w) := by
    have h : ∑ j, colr j * lam j ^ N ≤ f ^ 2 * ∑ i, lam i ^ (N + r + 2 * w) := by
      rw [hcolr]; exact hbr
    rw [hsplit (fun j => colr j * lam j ^ N), ← hΛdef] at h
    have h2 := h.trans (mul_le_mul_of_nonneg_left
      (hZup (N + r + 2 * w) (by omega)) (sq_nonneg f))
    have h3 : 0 ≤ colr i₀ * Λ ^ N := mul_nonneg (hcolr0 i₀) hΛN.le
    linarith
  -- Step G: the two-point sum
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℝ, T2 = Λ ^ a * ∑ i ∈ E, lam i ^ r * b i i₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T3 : ℝ, T3 = ∑ j ∈ E, colr j * lam j ^ a := ⟨_, rfl⟩
  have hW : ∑ j, (∑ i, lam i ^ r * b i j ^ 2) * lam j ^ a =
      Λ ^ (a + r) * b i₀ i₀ ^ 2 + T2 + T3 := by
    have h1 : ∑ j, (∑ i, lam i ^ r * b i j ^ 2) * lam j ^ a = ∑ j, colr j * lam j ^ a := by
      rw [hcolr]
    rw [h1, hsplit (fun j => colr j * lam j ^ a), ← hΛdef, hT2, hT3]
    have h2 : colr i₀ = Λ ^ r * b i₀ i₀ ^ 2 + ∑ i ∈ E, lam i ^ r * b i i₀ ^ 2 := by
      rw [hcolr]
      show ∑ i, lam i ^ r * b i i₀ ^ 2 = _
      rw [hsplit (fun i => lam i ^ r * b i i₀ ^ 2), ← hΛdef]
    rw [h2]
    ring
  have hT2_0 : 0 ≤ T2 := by
    rw [hT2]
    exact mul_nonneg (pow_nonneg hΛpos.le a)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hpow0 i r) (sq_nonneg _))
  have hT3_0 : 0 ≤ T3 := by
    rw [hT3]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hcolr0 j) (hpow0 j a)
  have hT2_le : T2 ≤ ρ ^ r * (f ^ 2 * (1 + ρ ^ N)) * Λ ^ (a + r + 2 * w) := by
    have h1 : ∑ i ∈ E, lam i ^ r * b i i₀ ^ 2 ≤ (ρ * Λ) ^ r * col i₀ := by
      have h2 : col i₀ = ∑ i, b i i₀ ^ 2 := by rw [hcol]
      rw [h2, hsplit (fun i => b i i₀ ^ 2), mul_add]
      have h3 : ∑ i ∈ E, lam i ^ r * b i i₀ ^ 2 ≤ ∑ i ∈ E, (ρ * Λ) ^ r * b i i₀ ^ 2 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlam0 i) (hsmall i hi) r) (sq_nonneg _)
      rw [← Finset.mul_sum] at h3
      have h4 : 0 ≤ (ρ * Λ) ^ r * b i₀ i₀ ^ 2 := mul_nonneg (pow_nonneg hρΛ0 r) (sq_nonneg _)
      linarith
    rw [hT2]
    calc Λ ^ a * ∑ i ∈ E, lam i ^ r * b i i₀ ^ 2
        ≤ Λ ^ a * ((ρ * Λ) ^ r * col i₀) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hΛpos.le a)
      _ ≤ Λ ^ a * ((ρ * Λ) ^ r * (f ^ 2 * (1 + ρ ^ N) * Λ ^ (2 * w))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hC0 (pow_nonneg hρΛ0 r)) (pow_nonneg hΛpos.le a)
      _ = ρ ^ r * (f ^ 2 * (1 + ρ ^ N)) * Λ ^ (a + r + 2 * w) := by ring
  have hT3_le : T3 ≤ ρ ^ (a - N) * (f ^ 2 * (1 + ρ ^ N)) * Λ ^ (a + r + 2 * w) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le haN
    have hkk : a - N = k := by omega
    rw [hT3, hkk]
    calc ∑ j ∈ E, colr j * lam j ^ a
        = ∑ j ∈ E, (colr j * lam j ^ N) * lam j ^ k :=
          Finset.sum_congr rfl fun j _ => by rw [hk]; ring
      _ ≤ ∑ j ∈ E, (colr j * lam j ^ N) * (ρ * Λ) ^ k := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlam0 j) (hsmall j hj) k)
            (mul_nonneg (hcolr0 j) (hpow0 j N))
      _ = (∑ j ∈ E, colr j * lam j ^ N) * (ρ * Λ) ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ (f ^ 2 * (1 + ρ ^ N) * Λ ^ (N + r + 2 * w)) * (ρ * Λ) ^ k :=
          mul_le_mul_of_nonneg_right hQr (pow_nonneg hρΛ0 k)
      _ = ρ ^ k * (f ^ 2 * (1 + ρ ^ N)) * Λ ^ (a + r + 2 * w) := by rw [hk]; ring
  -- Step H: the one-point sum
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ∑ i ∈ E, b i i * lam i ^ (a + r + w) := ⟨_, rfl⟩
  have hm : ∑ i, b i i * lam i ^ (a + r + w) = b i₀ i₀ * Λ ^ (a + r + w) + η := by
    rw [hsplit (fun i => b i i * lam i ^ (a + r + w)), ← hΛdef, hη]
  have hη2 : η ^ 2 ≤ (ρ ^ (a - N)) ^ 2 * (f ^ 2 * (1 + ρ ^ N)) * Λ ^ (2 * (a + r + 2 * w)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le haN
    have hkk : a - N = k := by omega
    obtain ⟨e, he⟩ : ∃ e : ℕ, e = 2 * (a + r + w) - N := ⟨_, rfl⟩
    have heN : N ≤ e := by omega
    have hee : e + N = 2 * (a + r + w) := by omega
    have hcs : η ^ 2 ≤ (∑ i ∈ E, lam i ^ e) * ∑ i ∈ E, lam i ^ N * b i i ^ 2 := by
      rw [hη]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
        (fun i _ => hpow0 i e) (fun i _ => mul_nonneg (hpow0 i N) (sq_nonneg _)) ?_
      intro i _
      apply le_of_eq
      have h1 : lam i ^ e * (lam i ^ N * b i i ^ 2) = b i i ^ 2 * lam i ^ (e + N) := by ring
      rw [h1, hee]
      ring
    have hdiag : ∑ i ∈ E, lam i ^ N * b i i ^ 2 ≤ ∑ j ∈ E, col j * lam j ^ N := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : b i i ^ 2 ≤ col i := by
        rw [hcol]
        exact Finset.single_le_sum (f := fun i' => b i' i ^ 2) (fun i' _ => sq_nonneg _)
          (mem_univ i)
      calc lam i ^ N * b i i ^ 2 ≤ lam i ^ N * col i :=
            mul_le_mul_of_nonneg_left h1 (hpow0 i N)
        _ = col i * lam i ^ N := mul_comm _ _
    have hdiag0 : 0 ≤ ∑ i ∈ E, lam i ^ N * b i i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hpow0 i N) (sq_nonneg _)
    have hρe : ρ ^ e ≤ (ρ ^ k) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    rw [hkk]
    calc η ^ 2 ≤ (∑ i ∈ E, lam i ^ e) * ∑ i ∈ E, lam i ^ N * b i i ^ 2 := hcs
      _ ≤ (ρ * Λ) ^ e * ∑ i ∈ E, lam i ^ N * b i i ^ 2 :=
          mul_le_mul_of_nonneg_right (hSn e heN) hdiag0
      _ ≤ (ρ * Λ) ^ e * (f ^ 2 * (1 + ρ ^ N) * Λ ^ (N + 2 * w)) :=
          mul_le_mul_of_nonneg_left (hdiag.trans hQ) (pow_nonneg hρΛ0 e)
      _ = ρ ^ e * ((f ^ 2 * (1 + ρ ^ N)) * Λ ^ (e + N + 2 * w)) := by ring
      _ ≤ (ρ ^ k) ^ 2 * ((f ^ 2 * (1 + ρ ^ N)) * Λ ^ (e + N + 2 * w)) :=
          mul_le_mul_of_nonneg_right hρe
            (mul_nonneg (mul_nonneg (sq_nonneg f) hu0.le) (pow_nonneg hΛpos.le _))
      _ = (ρ ^ k) ^ 2 * (f ^ 2 * (1 + ρ ^ N)) * Λ ^ (2 * (a + r + 2 * w)) := by
          rw [hee]; ring
  -- the assembly
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ρ ^ (a - N) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ρ ^ r := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = f ^ 2 * (1 + ρ ^ N) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ mul_nonneg (sq_nonneg f) hu0.le
  have hq0 : 0 ≤ q := hq ▸ pow_nonneg hρ0 _
  have hq1 : q ≤ 1 := hq ▸ pow_le_one₀ hρ0 hρ1
  have hp0 : 0 ≤ p := hp ▸ pow_nonneg hρ0 _
  rw [← hq, ← hF] at hT3_le hη2
  rw [← hp, ← hF] at hT2_le
  rw [← hq, ← hp]
  have hFeq : f ^ 2 * (1 + ρ ^ N) = F := hF.symm
  rw [hFeq]
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = a + r + 2 * w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = a + r + w := ⟨_, rfl⟩
  rw [← hL] at hT2_le hT3_le hη2 ⊢
  rw [← hc] at hm ⊢
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ i, lam i ^ L := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ i ∈ E, lam i ^ L := ⟨_, rfl⟩
  have hZeq : Z = Λ ^ L + σ := by rw [hZ, hσ, hZsplit L]
  have hσ0 : 0 ≤ σ := hσ ▸ hSn0 L
  have hσle : σ ≤ q * Λ ^ L := by
    have h1 : σ ≤ (ρ * Λ) ^ L := hσ ▸ hSn L (by omega)
    have h2 : ρ ^ L ≤ q := by
      rw [hq]; exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    have h3 : (ρ * Λ) ^ L ≤ q * Λ ^ L := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hΛpos.le L)
    linarith
  have hΛL : 0 < Λ ^ L := pow_pos hΛpos L
  have hZge : Λ ^ L ≤ Z := by rw [hZeq]; linarith
  have hZpos : 0 < Z := lt_of_lt_of_le hΛL hZge
  obtain ⟨β0, hβ0⟩ : ∃ β0 : ℝ, β0 = b i₀ i₀ := ⟨_, rfl⟩
  have hβ0sq : β0 ^ 2 ≤ F * Λ ^ (2 * w) := by
    have h1 : β0 ^ 2 ≤ col i₀ := by
      rw [hβ0, hcol]
      exact Finset.single_le_sum (f := fun i' => b i' i₀ ^ 2) (fun i' _ => sq_nonneg _)
        (mem_univ i₀)
    rw [hF]
    exact h1.trans hC0
  rw [← hβ0] at hW hm
  rw [← hZ, hW, hm]
  have hΛ2c : Λ ^ (a + r) * Λ ^ L = Λ ^ c * Λ ^ c := by rw [hL, hc]; ring
  have hΛcw : Λ ^ c * Λ ^ w = Λ ^ L := by rw [hL, hc]; ring
  have hΛar : Λ ^ (a + r) * Λ ^ (2 * w) = Λ ^ L := by rw [hL]; ring
  have hΛ2L : Λ ^ (2 * L) = Λ ^ L * Λ ^ L := by ring
  have hΛ2w : Λ ^ (2 * w) = Λ ^ w * Λ ^ w := by ring
  have hcross : |β0 * Λ ^ c * η| ≤ q * F * (Λ ^ L * Λ ^ L) := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hq0 hF0) (mul_pos hΛL hΛL).le)
    calc (β0 * Λ ^ c * η) ^ 2 = β0 ^ 2 * (Λ ^ c * Λ ^ c) * η ^ 2 := by ring
      _ ≤ (F * Λ ^ (2 * w)) * (Λ ^ c * Λ ^ c) * (q ^ 2 * F * Λ ^ (2 * L)) := by
          apply mul_le_mul _ hη2 (sq_nonneg η)
          · exact mul_nonneg (mul_nonneg hF0 (pow_nonneg hΛpos.le _))
              (mul_nonneg (pow_nonneg hΛpos.le _) (pow_nonneg hΛpos.le _))
          · exact mul_le_mul_of_nonneg_right hβ0sq
              (mul_nonneg (pow_nonneg hΛpos.le _) (pow_nonneg hΛpos.le _))
      _ = (q * F * (Λ ^ L * Λ ^ L)) ^ 2 := by
          rw [hΛ2L, hΛ2w, ← hΛcw]; ring
  have hη2' : η ^ 2 ≤ q * F * (Λ ^ L * Λ ^ L) := by
    calc η ^ 2 ≤ q ^ 2 * F * Λ ^ (2 * L) := hη2
      _ = q * (q * F * (Λ ^ L * Λ ^ L)) := by rw [hΛ2L]; ring
      _ ≤ 1 * (q * F * (Λ ^ L * Λ ^ L)) :=
          mul_le_mul_of_nonneg_right hq1
            (mul_nonneg (mul_nonneg hq0 hF0) (mul_pos hΛL hΛL).le)
      _ = q * F * (Λ ^ L * Λ ^ L) := one_mul _
  have hβσ : Λ ^ (a + r) * β0 ^ 2 * σ ≤ q * F * (Λ ^ L * Λ ^ L) := by
    calc Λ ^ (a + r) * β0 ^ 2 * σ ≤ Λ ^ (a + r) * (F * Λ ^ (2 * w)) * (q * Λ ^ L) := by
          apply mul_le_mul _ hσle hσ0
          · exact mul_nonneg (pow_nonneg hΛpos.le _) (mul_nonneg hF0 (pow_nonneg hΛpos.le _))
          · exact mul_le_mul_of_nonneg_left hβ0sq (pow_nonneg hΛpos.le _)
      _ = q * F * (Λ ^ L * Λ ^ L) := by rw [← hΛar]; ring
  have hβσ0 : 0 ≤ Λ ^ (a + r) * β0 ^ 2 * σ :=
    mul_nonneg (mul_nonneg (pow_nonneg hΛpos.le _) (sq_nonneg _)) hσ0
  have hT23 : (T2 + T3) * Z ≤ (p + q) * F * (Z * Z) := by
    have h1 : T2 + T3 ≤ (p + q) * F * Λ ^ L := by linarith
    have h2 : (p + q) * F * Λ ^ L ≤ (p + q) * F * Z :=
      mul_le_mul_of_nonneg_left hZge (mul_nonneg (by linarith) hF0)
    calc (T2 + T3) * Z ≤ ((p + q) * F * Z) * Z :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hZpos.le
      _ = (p + q) * F * (Z * Z) := by ring
  have hT23_0 : 0 ≤ (T2 + T3) * Z := mul_nonneg (by linarith) hZpos.le
  have hΛZ : Λ ^ L * Λ ^ L ≤ Z * Z := mul_le_mul hZge hZge hΛL.le hZpos.le
  have hqF0 : 0 ≤ q * F := mul_nonneg hq0 hF0
  have hqFΛZ : q * F * (Λ ^ L * Λ ^ L) ≤ q * F * (Z * Z) :=
    mul_le_mul_of_nonneg_left hΛZ hqF0
  have hqFZ0 : 0 ≤ q * F * (Z * Z) := mul_nonneg hqF0 (mul_pos hZpos hZpos).le
  have hident : (Λ ^ (a + r) * β0 ^ 2 + T2 + T3) * Z - (β0 * Λ ^ c + η) ^ 2 =
      Λ ^ (a + r) * β0 ^ 2 * σ + (T2 + T3) * Z - 2 * (β0 * Λ ^ c * η) - η ^ 2 := by
    rw [hZeq]
    have h1 : Λ ^ (a + r) * β0 ^ 2 * Λ ^ L = β0 ^ 2 * (Λ ^ c * Λ ^ c) := by
      calc Λ ^ (a + r) * β0 ^ 2 * Λ ^ L = β0 ^ 2 * (Λ ^ (a + r) * Λ ^ L) := by ring
        _ = β0 ^ 2 * (Λ ^ c * Λ ^ c) := by rw [hΛ2c]
    linear_combination h1
  rw [hident]
  have hcr := abs_le.mp hcross
  have hη0 : 0 ≤ η ^ 2 := sq_nonneg η
  rw [abs_le]
  have hgoal : F * (p + 5 * q) * Z ^ 2 = (p + q) * F * (Z * Z) + 4 * (q * F * (Z * Z)) := by ring
  constructor
  · rw [hgoal]
    have hpF : 0 ≤ (p + q) * F * (Z * Z) :=
      mul_nonneg (mul_nonneg (by linarith) hF0) (mul_pos hZpos hZpos).le
    linarith
  · rw [hgoal]
    linarith

/-- The spectral data of a real symmetric matrix: `T = U diag(λ) Uᴴ` with `UᴴU = UUᴴ = 1`. -/
theorem spectral_data (T : Matrix I I ℝ) (hT : T.IsHermitian) :
    ∃ U : Matrix I I ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      T = U * diagonal hT.eigenvalues * Uᴴ := by
  refine ⟨hT.eigenvectorUnitary.1, ?_, ?_, ?_⟩
  · exact (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  · exact (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).2
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hT.spectral_theorem

/-- **THE CLUSTER INEQUALITY FOR A POSITIVE TRANSFER MATRIX.** `T` real symmetric with eigenvalues
`≥ 0`, `B` any real matrix. From the swap-defect hypothesis `hdef` and the two positivity bounds
`hb0`, `hbr`, the connected two-point function on the periodic lattice of time extent
`a + r + 2 w` is at most `f² (1 + ρ^N) (ρ^r + 5 ρ^(a-N))`. -/
theorem cluster_trace_inequality [Nonempty I]
    (T : Matrix I I ℝ) (hT : T.IsHermitian) (hT0 : ∀ i, 0 ≤ hT.eigenvalues i)
    (B : Matrix I I ℝ) (N a r w : ℕ) (ρ f : ℝ) (hN : 0 < N) (haN : N ≤ a)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hpos : 0 < (T ^ N).trace)
    (hdef : ((T ^ N).trace) ^ 2 ≤ (1 + ρ ^ N) * (T ^ (2 * N)).trace)
    (hb0 : (B * T ^ N * Bᵀ).trace ≤ f ^ 2 * (T ^ (N + 2 * w)).trace)
    (hbr : (T ^ r * B * T ^ N * Bᵀ).trace ≤ f ^ 2 * (T ^ (N + r + 2 * w)).trace) :
    |(T ^ r * B * T ^ a * Bᵀ).trace * (T ^ (a + r + 2 * w)).trace
        - ((B * T ^ (a + r + w)).trace) ^ 2|
      ≤ f ^ 2 * (1 + ρ ^ N) * (ρ ^ r + 5 * ρ ^ (a - N)) *
          ((T ^ (a + r + 2 * w)).trace) ^ 2 := by
  classical
  obtain ⟨U, hUU, hUU', hspec⟩ := spectral_data T hT
  obtain ⟨lam, hlam⟩ : ∃ lam : I → ℝ, lam = hT.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at hspec
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hlam ▸ hT0 i
  obtain ⟨b, hb⟩ : ∃ b : Matrix I I ℝ, b = Uᴴ * B * U := ⟨_, rfl⟩
  have hconj_mul : ∀ X Y : Matrix I I ℝ, (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    intro X Y
    calc (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (X * Y) * Uᴴ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hconj_tr : ∀ X : Matrix I I ℝ, (U * X * Uᴴ).trace = X.trace := by
    intro X
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hpow : ∀ n : ℕ, T ^ n = U * diagonal (fun i => lam i ^ n) * Uᴴ := by
    intro n
    induction n with
    | zero =>
      have h1 : (diagonal (fun i => lam i ^ 0) : Matrix I I ℝ) = 1 := by
        simp
      rw [pow_zero, h1, Matrix.mul_one, hUU']
    | succ n ih =>
      have h2 : (diagonal (fun i => lam i ^ n) : Matrix I I ℝ) * diagonal lam =
          diagonal (fun i => lam i ^ (n + 1)) := by
        rw [Matrix.diagonal_mul_diagonal]
        exact congrArg diagonal (funext fun i => (pow_succ (lam i) n).symm)
      calc T ^ (n + 1) = T ^ n * T := pow_succ T n
        _ = (U * diagonal (fun i => lam i ^ n) * Uᴴ) * (U * diagonal lam * Uᴴ) := by
            rw [← ih, ← hspec]
        _ = U * diagonal (fun i => lam i ^ (n + 1)) * Uᴴ := by rw [hconj_mul, h2]
  have hB : B = U * b * Uᴴ := by
    rw [hb]
    calc B = (U * Uᴴ) * B * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * B * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hBt : Bᵀ = U * bᵀ * Uᴴ := by
    have h1 : bᵀ = Uᴴ * Bᵀ * U := by
      rw [hb]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1]
    calc Bᵀ = (U * Uᴴ) * Bᵀ * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * Bᵀ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have htrE : ∀ (s n : ℕ), (T ^ s * B * T ^ n * Bᵀ).trace =
      ∑ j, (∑ i, lam i ^ s * b i j ^ 2) * lam j ^ n := by
    intro s n
    have h1 : T ^ s * B * T ^ n * Bᵀ =
        U * (diagonal (fun i => lam i ^ s) * b * diagonal (fun i => lam i ^ n) * bᵀ) * Uᴴ := by
      calc T ^ s * B * T ^ n * Bᵀ
          = (U * diagonal (fun i => lam i ^ s) * Uᴴ) * (U * b * Uᴴ) *
              (U * diagonal (fun i => lam i ^ n) * Uᴴ) * (U * bᵀ * Uᴴ) := by
            rw [← hpow s, ← hpow n, ← hB, ← hBt]
        _ = U * (diagonal (fun i => lam i ^ s) * b * diagonal (fun i => lam i ^ n) * bᵀ) * Uᴴ := by
            rw [hconj_mul, hconj_mul, hconj_mul]
    have hentry : ∀ i,
        (diagonal (fun i => lam i ^ s) * b * diagonal (fun i => lam i ^ n) * bᵀ) i i =
          ∑ j, lam i ^ s * b i j ^ 2 * lam j ^ n := by
      intro i
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
      ring
    rw [h1, hconj_tr, Matrix.trace]
    simp only [Matrix.diag_apply]
    simp_rw [hentry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have htrm : ∀ n : ℕ, (B * T ^ n).trace = ∑ i, b i i * lam i ^ n := by
    intro n
    have h1 : B * T ^ n = U * (b * diagonal (fun i => lam i ^ n)) * Uᴴ := by
      calc B * T ^ n = (U * b * Uᴴ) * (U * diagonal (fun i => lam i ^ n) * Uᴴ) := by
            rw [← hpow n, ← hB]
        _ = U * (b * diagonal (fun i => lam i ^ n)) * Uᴴ := by rw [hconj_mul]
    rw [h1, hconj_tr, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  have hZ : ∀ n : ℕ, (T ^ n).trace = ∑ i, lam i ^ n := fun n => by
    rw [hlam]; exact trace_pow_eq_sum_eigenvalues_pow T hT n
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (univ : Finset I) lam univ_nonempty
  have hmax : ∀ i, lam i ≤ lam i₀ := fun i => hi₀ i (mem_univ i)
  have hΛ : 0 < lam i₀ := by
    by_contra hneg
    have hle : lam i₀ ≤ 0 := not_lt.mp hneg
    have hall : ∀ i, lam i = 0 := fun i => le_antisymm ((hmax i).trans hle) (hlam0 i)
    have hzero : ∑ i, lam i ^ N = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, zero_pow hN.ne']
    rw [hZ N, hzero] at hpos
    exact lt_irrefl _ hpos
  rw [htrE r a, hZ (a + r + 2 * w), htrm (a + r + w)]
  rw [hZ N, hZ (2 * N)] at hdef
  rw [htrE r N, hZ (N + r + 2 * w)] at hbr
  have hb0' : ∑ j, (∑ i, b i j ^ 2) * lam j ^ N ≤ f ^ 2 * ∑ i, lam i ^ (N + 2 * w) := by
    have h := htrE 0 N
    simp only [pow_zero, one_mul] at h
    rw [← h, ← hZ (N + 2 * w)]
    exact hb0
  exact cluster_sum_inequality lam (fun i j => b i j) i₀ N a r w ρ f hN haN hlam0 hΛ hmax
    hρ0 hρ1 hdef hb0' hbr

/-- **Two-Sided Degenerate-Vacuum Sharpness Control (`degenerate_top_eigenvalue_breaks_cluster`):**
    When `ρ = 1` (`T = 1` on `Fin 2`, `B = diag(1, -1)`), `(tr T^N)^2 = 4 = (1 + 1^N) tr T^(2N)`
    holds at `ρ = 1`, yet the connected two-point numerator equals `4` identically for ALL `r, a, w : ℕ`,
    confirming that `ρ < 1` (cold swap defect `< ln 2`) is strictly necessary for clustering. -/
theorem degenerate_top_eigenvalue_breaks_cluster (N a r w : ℕ) :
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    ((T ^ N).trace) ^ 2 = (1 + (1 : ℝ) ^ N) * (T ^ (2 * N)).trace ∧
    |(T ^ r * B * T ^ a * Bᵀ).trace * (T ^ (a + r + 2 * w)).trace
        - ((B * T ^ (a + r + w)).trace) ^ 2| = 4 := by
  intro T B
  have hpow : ∀ k : ℕ, T ^ k = 1 := fun k => one_pow k
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    simp [Matrix.trace]
  have hBBt : B * Bᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have htrB : B.trace = 0 := by
    simp [B, Matrix.trace, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hpow N, hpow (2 * N), htr1]
    norm_num
  · rw [hpow r, hpow a, hpow (a + r + 2 * w), hpow (a + r + w),
      Matrix.one_mul, Matrix.mul_one, hBBt, htr1, htrB]
    norm_num

end Aperanton.ClusterTrace
