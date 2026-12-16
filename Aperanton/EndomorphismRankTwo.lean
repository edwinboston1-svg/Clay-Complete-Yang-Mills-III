/-
  Aperanton/EndomorphismRankTwo.lean

  UNIVERSAL QUADRATIC POLARIZATION (`C-c`: `N(α² - T(α) α + N(α)) = 0`), ABSTRACT HASSE BOUND
  (`t² ≤ 4p` AND `t² < 4p` AT PRIME `p`), AND FROBENIUS CENTRALIZER `ℤ`-RANK `2` (`I-rank`).

  Textbook mathematics (Hasse 1936; Deuring 1941; Silverman III.6), W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.TwistDegree

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.EndomorphismRankTwo

open Aperanton.TwistDegree

/-- Exact algebraic kernel of `C-c` (`Section 3.2`): from `N(α²) = N(α)²`, the parallelogram identity
    `N(α + 1) + N(α - 1) = 2 N(α) + 2`, and the two multiplicative identities
    `N(α²) - B(α², α) + N(α) = N(α) N(α - 1)` and `N(α²) - B(α², 1) + 1 = N(α + 1) N(α - 1)`,
    the quadratic expansion of `N(α² - T α + N(α))` vanishes identically. -/
theorem char_poly_degree_vanishes
    (N_a N_a_add_1 N_a_sub_1 N_a2 B_a2_a B_a2_1 : ℤ)
    (h_sq : N_a2 = N_a ^ 2)
    (h_par : N_a_add_1 + N_a_sub_1 = 2 * N_a + 2)
    (h_aa1 : N_a2 - B_a2_a + N_a = N_a * N_a_sub_1)
    (h_a2_1 : N_a2 - B_a2_1 + 1 = N_a_add_1 * N_a_sub_1) :
    let T := N_a_add_1 - N_a - 1
    N_a2 + T ^ 2 * N_a + N_a ^ 2 - T * B_a2_a + N_a * B_a2_1 - T * N_a * T = 0 := by
  intro T
  have h_sub_eq : N_a_sub_1 = N_a - T + 1 := by dsimp [T]; linarith
  have h_add_eq : N_a_add_1 = N_a + T + 1 := by dsimp [T]; ring
  have hB1 : B_a2_a = N_a * T := by
    rw [h_sq, h_sub_eq] at h_aa1
    linear_combination -h_aa1
  have hB2 : B_a2_1 = T ^ 2 - 2 * N_a := by
    rw [h_sq, h_add_eq, h_sub_eq] at h_a2_1
    linear_combination -h_a2_1
  rw [h_sq, hB1, hB2]
  ring

section NormRing

variable {R : Type*} [Ring R]

def normTrace (N : R → ℤ) (α : R) : ℤ := N (α + 1) - N α - 1

def normForm (N : R → ℤ) (x y : R) : ℤ := N (x + y) - N x - N y

theorem norm_zero_of_par {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) :
    N 0 = 0 := by
  have h := hpar 0 0
  simp only [add_zero, sub_zero] at h
  omega

theorem norm_zsmul_of_par {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (n : ℤ) (x : R) : N (n • x) = n ^ 2 * N x := by
  have h := quadratic_combo N hpar 0 x n
  simp only [zero_add, norm_zero_of_par hpar, sub_zero, sub_self, mul_zero] at h
  exact h

theorem normForm_comm (N : R → ℤ) (x y : R) : normForm N x y = normForm N y x := by
  unfold normForm; rw [add_comm]; omega

theorem normForm_add_left {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (x y z : R) : normForm N (x + y) z = normForm N x z + normForm N y z := by
  have h1 := hpar (x + z) y
  have h2 := hpar x y
  have h3 := hpar (x - y) z
  have e1 : x + z + y = x + y + z := by abel
  have e2 : x + z - y = x - y + z := by abel
  have e3 : x - y - z = x - (y + z) := by abel
  have e4 : x + (y + z) = x + y + z := by abel
  have h4 := hpar x (y + z)
  rw [e1, e2] at h1
  rw [e3] at h3
  rw [e4] at h4
  unfold normForm
  omega

theorem normForm_zsmul_left {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (n : ℤ) (x z : R) : normForm N (n • x) z = n * normForm N x z := by
  have h := quadratic_combo N hpar z x n
  rw [add_comm z (n • x), add_comm z x] at h
  unfold normForm
  rw [norm_zsmul_of_par hpar n x]
  linear_combination h

/-- **Universal Quadratic Characteristic Theorem (`C-c`):**
    Every `α` of a ring with a positive-definite multiplicative quadratic norm satisfies
    `α² - T(α) α + N(α) · 1 = 0`. -/
theorem quadratic_eq_of_norm {N : R → ℤ}
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1)
    (hmul : ∀ x y, N (x * y) = N x * N y)
    (hzero : ∀ x, N x = 0 ↔ x = 0)
    (α : R) :
    α ^ 2 - normTrace N α • α + N α • (1 : R) = 0 := by
  set t := normTrace N α
  set d := N α
  have hsq : N (α ^ 2) = d ^ 2 := by rw [sq, hmul, sq]
  have h_p1 : N (α + 1) = d + t + 1 := by unfold t normTrace d; ring
  have h_m1 : N (α - 1) = d - t + 1 := by
    have hp := hpar α 1
    rw [h1, h_p1] at hp; linarith
  have h_sq_p1 : N ((α ^ 2 + 1) + (2 : ℤ) • α) = (d + t + 1) ^ 2 := by
    have e : (α ^ 2 + 1) + (2 : ℤ) • α = (α + 1) ^ 2 := by
      rw [sq, sq, two_zsmul]
      noncomm_ring
    rw [e, sq, hmul, h_p1]; ring
  have h_sq_m1 : N ((α ^ 2 + 1) - (2 : ℤ) • α) = (d - t + 1) ^ 2 := by
    have e : (α ^ 2 + 1) - (2 : ℤ) • α = (α - 1) ^ 2 := by
      rw [sq, sq, two_zsmul]
      noncomm_ring
    rw [e, sq, hmul, h_m1]; ring
  have h_B_sq_1 : normForm N (α ^ 2) 1 = t ^ 2 - 2 * d := by
    have hp := hpar (α ^ 2 + 1) ((2 : ℤ) • α)
    rw [h_sq_p1, h_sq_m1, norm_zsmul_of_par hpar 2 α] at hp
    have hN_sq1 : N (α ^ 2 + 1) = (d + 1) ^ 2 + t ^ 2 - 4 * d := by linarith
    unfold normForm
    rw [hN_sq1, hsq, h1]; ring
  have h_B_sq_α : normForm N (α ^ 2) α = t * d := by
    have e : α ^ 2 + α = (α + 1) * α := by rw [sq, add_mul, one_mul]
    unfold normForm
    rw [e, hmul, h_p1, hsq]; ring
  let wX : R := α ^ 2 + d • (1 : R)
  have hNX : N wX = d * t ^ 2 := by
    have hq := quadratic_combo N hpar (α ^ 2) 1 d
    dsimp [wX]
    have hb : N (α ^ 2 + 1) - N (α ^ 2) - N 1 = normForm N (α ^ 2) 1 := rfl
    rw [hq, hb, hsq, h1, h_B_sq_1]; ring
  have hBXα : normForm N wX α = 2 * d * t := by
    dsimp [wX]
    rw [normForm_add_left hpar, h_B_sq_α, normForm_zsmul_left hpar d 1 α, normForm_comm N 1 α]
    have hb : normForm N α 1 = t := by unfold normForm t normTrace; rw [h1]
    rw [hb]; ring
  have hfin : N (wX + (-t) • α) = 0 := by
    have hq := quadratic_combo N hpar wX α (-t)
    have hb : N (wX + α) - N wX - N α = normForm N wX α := rfl
    rw [hq, hb, hNX, hBXα]; dsimp [d]; ring
  have heq : wX + (-t) • α = α ^ 2 - t • α + d • (1 : R) := by
    dsimp [wX]; rw [neg_zsmul]; abel
  rw [← heq]
  exact (hzero _).mp hfin

lemma prime_ne_sq {p s : ℕ} (hp : p.Prime) : s ^ 2 ≠ p := by
  intro h
  rw [sq] at h
  rcases hp.eq_one_or_self_of_dvd s ⟨s, h.symm⟩ with rfl | rfl <;> nlinarith [hp.two_le]

/-- **Abstract Cauchy–Schwarz Hasse Inequality (`t² < 4 p` at prime `p`):** -/
theorem hasse_strict_of_prime_deg {N : R → ℤ}
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1)
    (hnn : ∀ x, 0 ≤ N x)
    (π : R) {p : ℕ} (hp : p.Prime)
    (hdeg : N π = (p : ℤ)) :
    (normTrace N π) ^ 2 < 4 * (p : ℤ) := by
  set t : ℤ := normTrace N π
  have hq := quadratic_combo N hpar ((-t) • (1 : R)) π 2
  have hNt : N ((-t) • (1 : R)) = t ^ 2 := by rw [norm_zsmul_of_par hpar (-t) 1, h1]; ring
  have hBt : N ((-t) • (1 : R) + π) - N ((-t) • (1 : R)) - N π = -t ^ 2 := by
    change normForm N ((-t) • (1 : R)) π = -t ^ 2
    rw [normForm_zsmul_left hpar (-t) 1 π, normForm_comm N 1 π]
    have hb : normForm N π 1 = t := by unfold normForm t normTrace; rw [h1]
    rw [hb]; ring
  have h0 : 0 ≤ N ((-t) • (1 : R) + (2 : ℤ) • π) := hnn _
  rw [hq, hBt, hNt, hdeg] at h0
  have hle : t ^ 2 ≤ 4 * (p : ℤ) := by linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h2_dvd : (2 : ℤ) ∣ t ^ 2 := ⟨2 * p, by linarith⟩
  obtain ⟨s, hs⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_dvd
  have hs2 : s ^ 2 = (p : ℤ) := by
    rw [hs] at heq
    push_cast at heq
    ring_nf at heq
    linarith
  have hnat : s.natAbs ^ 2 = p := by
    have : ((s.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, hs2]
    exact_mod_cast this
  exact prime_ne_sq hp hnat

/-- **`ℤ`-Linear Independence of `1` and `π` (`I-rank`):** -/
theorem linIndep_one_pi {N : R → ℤ}
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1)
    {π : R} (hdisc : (normTrace N π) ^ 2 < 4 * N π)
    {c d : ℤ} (hcd : c • (1 : R) + d • π = 0) : c = 0 ∧ d = 0 := by
  have hN0 : N (c • (1 : R) + d • π) = 0 := by rw [hcd, norm_zero_of_par hpar]
  have hq := quadratic_combo N hpar (c • (1 : R)) π d
  have hNc : N (c • (1 : R)) = c ^ 2 := by rw [norm_zsmul_of_par hpar c 1, h1, mul_one]
  have hBc : N (c • (1 : R) + π) - N (c • (1 : R)) - N π = c * normTrace N π := by
    change normForm N (c • (1 : R)) π = c * normTrace N π
    rw [normForm_zsmul_left hpar c 1 π, normForm_comm N 1 π]
    unfold normForm normTrace; rw [h1]
  rw [hq, hBc, hNc] at hN0
  have h4 : (2 * c + d * normTrace N π) ^ 2 + (4 * N π - (normTrace N π) ^ 2) * d ^ 2 = 0 := by
    linarith
  have hd0 : d = 0 := by
    by_contra hd_ne
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd_ne
    have hpos : 0 < (4 * N π - (normTrace N π) ^ 2) * d ^ 2 := mul_pos (by omega) hd2
    have hsq_nn : 0 ≤ (2 * c + d * normTrace N π) ^ 2 := sq_nonneg _
    linarith
  subst hd0
  have hc2 : (2 * c) ^ 2 = 0 := by linarith
  have hc0 : 2 * c = 0 := sq_eq_zero_iff.mp hc2
  exact ⟨by omega, rfl⟩

end NormRing

/-- **Frobenius Centralizer Lattice Discriminant Identity (`frobenius_order_index_coprime_p`):**
    For any imaginary quadratic order discriminant `Δ_O ≤ -3` and prime `p`, `Δ_O * idx² = t² - 4p`
    forces `¬ (p ∣ idx)`. -/
theorem frobenius_order_index_coprime_p {p : ℕ} (hp : p.Prime) {t Δ_O idx : ℤ}
    (hΔ : Δ_O ≤ -3)
    (hdisc_rel : Δ_O * idx ^ 2 = t ^ 2 - 4 * (p : ℤ)) :
    ¬ ((p : ℤ) ∣ idx) := by
  intro hp_idx
  obtain ⟨k, rfl⟩ := hp_idx
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have ht2 : t ^ 2 = 4 * (p : ℤ) := by linarith
    have h2_dvd : (2 : ℤ) ∣ t ^ 2 := ⟨2 * p, by linarith⟩
    obtain ⟨s, hs⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_dvd
    have hs2_z : s ^ 2 = (p : ℤ) := by
      rw [hs] at ht2
      push_cast at ht2
      ring_nf at ht2
      linarith
    have hs2 : s.natAbs ^ 2 = p := by
      have : ((s.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
        rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, hs2_z]
      exact_mod_cast this
    exact prime_ne_sq hp hs2
  have hk2 : (1 : ℤ) ≤ k ^ 2 := by
    have habs : (1 : ℤ) ≤ (k.natAbs : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk_ne)
    have hsq : (1 : ℤ) ≤ (k.natAbs : ℤ) ^ 2 := by nlinarith
    rwa [Int.natCast_natAbs, sq_abs] at hsq
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hprod : 3 * (p : ℤ) ^ 2 ≤ (-Δ_O) * ((p : ℤ) * k) ^ 2 := by
    have hpk2 : (p : ℤ) ^ 2 ≤ ((p : ℤ) * k) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (p : ℤ)]
    nlinarith
  nlinarith [sq_nonneg t, sq_nonneg ((p : ℤ) - 2)]

end Aperanton.EndomorphismRankTwo
