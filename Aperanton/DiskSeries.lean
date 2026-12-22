/-
  Aperanton/DiskSeries.lean

  POWER SERIES ON THE OPEN UNIT DISC: module A of the thirty-fourth stake (Langlands page, section 75,
  staked at `60328daa43` before any line of this file).

  WHAT THIS FILE PROVES.
    DS0  `DiskExp b φ`: for every `q` with `‖q‖ < 1`, the series `∑ b n * q ^ n` has the sum `φ q`.
    DS1  `DiskExp.summable_norm`: then `∑ ‖b n‖ * r ^ n` converges for every `0 ≤ r < 1`.
    DS2  `DiskExp.coeff_eq_zero_of_bound`: if moreover `‖φ q‖ ≤ C * ‖q‖ ^ N` for `0 < ‖q‖ ≤ r₀`, then
         `b k = 0` for `k < N`.
    DS3  `DiskExp.coeff_eq_of_eqOn`: two expansions of functions equal on the punctured disc have the same
         coefficients.
    DS4  `diskExp_of_differentiableOn`: a function differentiable on the open unit disc has the expansion
         with `b n = iteratedDeriv n φ 0 / n !`.
    DS5  `diskExp_polynomial`: a polynomial has the expansion with its coefficients.
    DS6  `DiskExp.norm_le_of_coeff_zero`: if `b k = 0` for `k < N` then `‖φ q‖ ≤ C * ‖q‖ ^ N` on `‖q‖ ≤ 1/2`.

  Textbook mathematics: W = 0.  The claim is the build.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.DiskSeries

open Filter Topology Finset

noncomputable section

/-- **DS0.** The series `∑ b n * q ^ n` has the sum `φ q` at every point of the open unit disc. -/
def DiskExp (b : ℕ → ℂ) (φ : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ b n * q ^ n) (φ q)

variable {b b' : ℕ → ℂ} {φ φ' : ℂ → ℂ}

theorem DiskExp.add (h : DiskExp b φ) (h' : DiskExp b' φ') :
    DiskExp (fun n ↦ b n + b' n) (fun q ↦ φ q + φ' q) := by
  intro q hq
  have := (h q hq).add (h' q hq)
  have he : (fun n ↦ (b n + b' n) * q ^ n) = fun n ↦ b n * q ^ n + b' n * q ^ n := by
    funext n; ring
  rw [he]
  exact this

theorem DiskExp.sub (h : DiskExp b φ) (h' : DiskExp b' φ') :
    DiskExp (fun n ↦ b n - b' n) (fun q ↦ φ q - φ' q) := by
  intro q hq
  have := (h q hq).sub (h' q hq)
  have he : (fun n ↦ (b n - b' n) * q ^ n) = fun n ↦ b n * q ^ n - b' n * q ^ n := by
    funext n; ring
  rw [he]
  exact this

theorem DiskExp.const_mul (c : ℂ) (h : DiskExp b φ) :
    DiskExp (fun n ↦ c * b n) (fun q ↦ c * φ q) := by
  intro q hq
  have := (h q hq).mul_left c
  have he : (fun n ↦ c * b n * q ^ n) = fun n ↦ c * (b n * q ^ n) := by
    funext n; ring
  rw [he]
  exact this

/-- An expansion of the same function, with another name for it. -/
theorem DiskExp.congr_fun (h : DiskExp b φ) (he : ∀ q : ℂ, ‖q‖ < 1 → φ q = φ' q) : DiskExp b φ' := by
  intro q hq
  rw [← he q hq]
  exact h q hq

/-- **DS1.** The coefficients of an expansion on the disc are summable against every `r < 1`. -/
theorem DiskExp.summable_norm (h : DiskExp b φ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n ↦ ‖b n‖ * r ^ n) := by
  obtain ⟨r₁, h1, h2⟩ : ∃ r₁ : ℝ, r < r₁ ∧ r₁ < 1 := exists_between hr1
  have h0 : 0 < r₁ := lt_of_le_of_lt hr0 h1
  have hq : ‖(r₁ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact h2
  have ht := (h (r₁ : ℂ) hq).summable.tendsto_atTop_zero
  have ht' : Tendsto (fun n ↦ ‖b n * (r₁ : ℂ) ^ n‖) atTop (𝓝 0) := by
    have hn := ht.norm
    rwa [norm_zero] at hn
  obtain ⟨B, hB⟩ := ht'.bddAbove_range
  have hB' : ∀ n, ‖b n‖ * r₁ ^ n ≤ B := by
    intro n
    have hn : ‖b n * (r₁ : ℂ) ^ n‖ ≤ B := hB (Set.mem_range_self n)
    rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le] at hn
  have hgeo : Summable (fun n : ℕ ↦ B * (r / r₁) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 h0.le) ((div_lt_one h0).mpr h1)).mul_left B
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeo
  have hne : r₁ ≠ 0 := h0.ne'
  have hsplit : ‖b n‖ * r ^ n = ‖b n‖ * r₁ ^ n * (r / r₁) ^ n := by
    rw [div_pow]
    field_simp
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (hB' n) (by positivity)

/-- The summability of DS1 after a shift of the index. -/
theorem DiskExp.summable_norm_shift (h : DiskExp b φ) (N : ℕ) :
    Summable (fun n ↦ ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n) := by
  have hs := h.summable_norm (r := 1 / 2) (by norm_num) (by norm_num)
  have hs' := ((summable_nat_add_iff N).mpr hs).mul_left ((2 : ℝ) ^ N)
  refine hs'.congr fun n ↦ ?_
  rw [pow_add]
  have h2 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ N * (‖b (n + N)‖ * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ N))
      = ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by ring
    _ = ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n := by rw [h2, mul_one]

/-- **DS6.** If the coefficients of index below `N` are zero, the function is `O(‖q‖ ^ N)` on the disc
of radius `1/2`. -/
theorem DiskExp.norm_le_of_coeff_zero (h : DiskExp b φ) {N : ℕ} (hb : ∀ k, k < N → b k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖φ q‖ ≤ C * ‖q‖ ^ N := by
  have hsum := h.summable_norm_shift N
  refine ⟨∑' n, ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n, tsum_nonneg fun n ↦ by positivity, ?_⟩
  intro q hq
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq (by norm_num)
  have hzero : ∑ i ∈ range N, b i * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hb i (mem_range.mp hi), zero_mul]
  have hshift : HasSum (fun n ↦ b (n + N) * q ^ (n + N)) (φ q) := by
    have h0 := (hasSum_nat_add_iff' N).mpr (h q hq1)
    simp only [hzero, sub_zero] at h0
    exact h0
  have hdom : HasSum (fun n ↦ ‖q‖ ^ N * (‖b (n + N)‖ * (1 / 2 : ℝ) ^ n))
      (‖q‖ ^ N * ∑' n, ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n) := hsum.hasSum.mul_left _
  have hle : ‖φ q‖ ≤ ‖q‖ ^ N * ∑' n, ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n := by
    refine hshift.norm_le_of_bounded hdom fun n ↦ ?_
    rw [norm_mul, norm_pow, pow_add]
    have hpow : ‖q‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg q) hq n
    calc ‖b (n + N)‖ * (‖q‖ ^ n * ‖q‖ ^ N)
        = ‖q‖ ^ N * (‖b (n + N)‖ * ‖q‖ ^ n) := by ring
      _ ≤ ‖q‖ ^ N * (‖b (n + N)‖ * (1 / 2 : ℝ) ^ n) := by gcongr
  calc ‖φ q‖ ≤ ‖q‖ ^ N * ∑' n, ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n := hle
    _ = (∑' n, ‖b (n + N)‖ * (1 / 2 : ℝ) ^ n) * ‖q‖ ^ N := mul_comm _ _

/-- The shifted function of an expansion: `(φ q - b 0) / q` away from `0`, and `b 1` at `0`. -/
def shiftFun (b : ℕ → ℂ) (φ : ℂ → ℂ) (q : ℂ) : ℂ :=
  if q = 0 then b 1 else (φ q - b 0) / q

theorem DiskExp.shift (h : DiskExp b φ) : DiskExp (fun n ↦ b (n + 1)) (shiftFun b φ) := by
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    have hz : ∀ n ∉ ({0} : Finset ℕ), b (n + 1) * (0 : ℂ) ^ n = 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      rw [zero_pow hn0, mul_zero]
    have hs : HasSum (fun n ↦ b (n + 1) * (0 : ℂ) ^ n)
        (∑ n ∈ ({0} : Finset ℕ), b (n + 1) * (0 : ℂ) ^ n) := hasSum_sum_of_ne_finset_zero hz
    simpa [shiftFun] using hs
  · have h1 : HasSum (fun n ↦ b (n + 1) * q ^ (n + 1)) (φ q - b 0) := by
      have := (hasSum_nat_add_iff' 1).mpr (h q hq)
      simpa using this
    have h2 := h1.mul_left q⁻¹
    have he : (fun n ↦ q⁻¹ * (b (n + 1) * q ^ (n + 1))) = fun n ↦ b (n + 1) * q ^ n := by
      funext n
      rw [pow_succ]
      field_simp
    rw [he] at h2
    have hv : shiftFun b φ q = q⁻¹ * (φ q - b 0) := by
      simp only [shiftFun, hq0, ↓reduceIte, div_eq_inv_mul]
    rw [hv]
    exact h2

theorem shiftFun_mul {q : ℂ} (hq0 : q ≠ 0) : φ q = b 0 + q * shiftFun b φ q := by
  simp only [shiftFun, hq0, ↓reduceIte]
  have hc : q * ((φ q - b 0) / q) = φ q - b 0 := by field_simp
  rw [hc]
  ring

/-- **DS2.** A function with an expansion on the disc that is `O(‖q‖ ^ N)` near `0` has its
coefficients of index below `N` equal to zero. -/
theorem DiskExp.coeff_eq_zero_of_bound {C r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ (N : ℕ) (b : ℕ → ℂ) (φ : ℂ → ℂ), DiskExp b φ →
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ r₀ → ‖φ q‖ ≤ C * ‖q‖ ^ N) → ∀ k, k < N → b k = 0 := by
  intro N
  induction N with
  | zero => intro b φ _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    intro b φ h hb
    have hsh := h.shift
    obtain ⟨D, hD0, hD⟩ := hsh.norm_le_of_coeff_zero (N := 0) (fun k hk ↦ absurd hk (Nat.not_lt_zero k))
    -- the constant coefficient is zero
    have hb0 : b 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖b 0‖ := norm_pos_iff.mpr hne
      set K : ℝ := |C| + D + 1 with hK
      have hKpos : 0 < K := by rw [hK]; positivity
      set t : ℝ := min (min r₀ (1 / 2)) (‖b 0‖ / (2 * K)) with ht
      have ht0 : 0 < t := by
        rw [ht]
        exact lt_min (lt_min hr₀ (by norm_num)) (div_pos hpos (by positivity))
      have ht1 : t ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
      have ht2 : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have ht3 : t ≤ ‖b 0‖ / (2 * K) := min_le_right _ _
      have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hne0 : (t : ℂ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnt
        exact absurd hnt.symm ht0.ne'
      have hphi := hb (t : ℂ) (by rw [hnt]; exact ht0) (by rw [hnt]; exact ht1)
      have hsf := hD (t : ℂ) (by rw [hnt]; exact ht2)
      rw [pow_zero, mul_one] at hsf
      rw [hnt] at hphi
      have heq : b 0 = φ (t : ℂ) - (t : ℂ) * shiftFun b φ (t : ℂ) := by
        rw [shiftFun_mul (b := b) (φ := φ) hne0]; ring
      have hnorm : ‖b 0‖ ≤ C * t ^ (N + 1) + t * D := by
        calc ‖b 0‖ = ‖φ (t : ℂ) - (t : ℂ) * shiftFun b φ (t : ℂ)‖ := by rw [← heq]
          _ ≤ ‖φ (t : ℂ)‖ + ‖(t : ℂ) * shiftFun b φ (t : ℂ)‖ := norm_sub_le _ _
          _ ≤ C * t ^ (N + 1) + t * D := by
              rw [norm_mul, hnt]
              exact add_le_add hphi (mul_le_mul_of_nonneg_left hsf ht0.le)
      have hpow : t ^ (N + 1) ≤ t := by
        have ht1' : t ≤ 1 := ht2.trans (by norm_num)
        calc t ^ (N + 1) = t ^ N * t := pow_succ t N
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0.le ht1') ht0.le
          _ = t := one_mul t
      have hCt : C * t ^ (N + 1) ≤ |C| * t :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
      have hKt : ‖b 0‖ ≤ K * t := by
        rw [hK]
        nlinarith [hnorm, hCt, ht0]
      have hKne : K ≠ 0 := hKpos.ne'
      have hhalf : K * t ≤ ‖b 0‖ / 2 := by
        calc K * t ≤ K * (‖b 0‖ / (2 * K)) := mul_le_mul_of_nonneg_left ht3 hKpos.le
          _ = ‖b 0‖ / 2 := by field_simp
      linarith
    -- the shifted function is `O(‖q‖ ^ N)`
    have hb' : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ r₀ → ‖shiftFun b φ q‖ ≤ C * ‖q‖ ^ N := by
      intro q hq0 hq
      have hne : q ≠ 0 := norm_pos_iff.mp hq0
      have hv : shiftFun b φ q = φ q / q := by
        simp only [shiftFun, hne, ↓reduceIte, hb0, sub_zero]
      rw [hv, norm_div, div_le_iff₀ hq0]
      calc ‖φ q‖ ≤ C * ‖q‖ ^ (N + 1) := hb q hq0 hq
        _ = C * ‖q‖ ^ N * ‖q‖ := by rw [pow_succ]; ring
    intro k hk
    cases k with
    | zero => exact hb0
    | succ k => exact ih (fun n ↦ b (n + 1)) (shiftFun b φ) hsh hb' k (Nat.lt_of_succ_lt_succ hk)

/-- **DS3.** Two expansions on the disc of functions that are equal on the punctured disc have the
same coefficients. -/
theorem DiskExp.coeff_eq_of_eqOn (h : DiskExp b φ) (h' : DiskExp b' φ')
    (he : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → φ q = φ' q) : b = b' := by
  funext k
  have hsub := h.sub h'
  have hbound : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ 1 / 2 → ‖φ q - φ' q‖ ≤ (0 : ℝ) * ‖q‖ ^ (k + 1) := by
    intro q hq0 hq
    rw [he q hq0 (lt_of_le_of_lt hq (by norm_num)), sub_self, norm_zero, zero_mul]
  have hz := DiskExp.coeff_eq_zero_of_bound (C := 0) (r₀ := 1 / 2) (by norm_num) (k + 1)
    (fun n ↦ b n - b' n) (fun q ↦ φ q - φ' q) hsub hbound k (Nat.lt_succ_self k)
  exact sub_eq_zero.mp hz

/-- **DS4.** A function differentiable on the open unit disc has the expansion of Taylor. -/
theorem diskExp_of_differentiableOn (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) :
    DiskExp (fun n ↦ iteratedDeriv n φ 0 / (n.factorial : ℂ)) φ := by
  intro q hq
  have hmem : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hq
  have ht := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) hφ (z := q) hmem
  have he : (fun n : ℕ ↦ iteratedDeriv n φ 0 / (n.factorial : ℂ) * q ^ n) =
      fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹ • (q - 0) ^ n • iteratedDeriv n φ 0 := by
    funext n
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [he]
  exact ht

/-- **DS5.** A polynomial has the expansion with its coefficients. -/
theorem diskExp_polynomial (p : Polynomial ℂ) :
    DiskExp (fun n ↦ p.coeff n) (fun q ↦ p.eval q) := by
  intro q _
  have hz : ∀ n ∉ range (p.natDegree + 1), p.coeff n * q ^ n = 0 := by
    intro n hn
    have hlt : p.natDegree < n := by
      rw [mem_range, not_lt] at hn
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  have hs : HasSum (fun n ↦ p.coeff n * q ^ n)
      (∑ n ∈ range (p.natDegree + 1), p.coeff n * q ^ n) := hasSum_sum_of_ne_finset_zero hz
  rwa [← Polynomial.eval_eq_sum_range] at hs

end

end Aperanton.DiskSeries
