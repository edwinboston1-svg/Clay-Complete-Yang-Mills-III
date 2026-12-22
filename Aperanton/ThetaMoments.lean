/-
  Aperanton/ThetaMoments.lean

  THE MOMENTS OF JACOBI'S THETA FUNCTION AND THEIR LAWS AT `-1/τ`: module B of the thirty-fourth stake
  (Langlands page, section 75, staked at `60328daa43` before any line of this file).

  `μ_k(τ) = ∑_{n ∈ ℤ} n^(2k) e^(π i n² τ)` for `Im τ > 0`; `μ_0` is Mathlib's `jacobiTheta`.

  WHAT THIS FILE PROVES.
    TM1  `hasDerivAt_thetaMoment`: `μ_k` has the derivative `π i μ_{k+1}(τ)` at `τ`.
    TM2  `thetaMoment_add_two`, and `norm_thetaMoment_le`:
         `‖μ_k(τ)‖ ≤ 2 (2k)! (1 + 1/Im τ)^(2k+1)`.
    TM3  `law_zero`, `law_one`, `law_two`, `law_three`: `μ_0, …, μ_3` at `-1/τ`, with `ρ = (-iτ)^(1/2)`.
    TM4  `thetaSix τ = μ_0³ μ_3 - 15 μ_0² μ_1 μ_2 + 30 μ_0 μ_1³`: `thetaSix (-1/τ) = -τ⁸ thetaSix τ`,
         `thetaSix (τ + 2) = thetaSix τ`, `thetaSix` is differentiable on the upper half plane, and
         `‖thetaSix τ‖ ≤ 26880 (1 + 1/Im τ)^10`.

  The road of TM3: Mathlib's `jacobiTheta_S_smul` is the law of `μ_0`; if `F(-1/w) = G(w)` on the upper half
  plane then `F'(-1/τ) = τ² G'(τ)`; three times.  Textbook mathematics (Jacobi; Hecke): W = 0.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.ThetaMoments

open Complex Real Filter Topology

noncomputable section

/-! ### The terms and their majorant -/

/-- The term of index `n` of the moment of order `k`. -/
def thetaTerm (k : ℕ) (n : ℤ) (τ : ℂ) : ℂ :=
  (n : ℂ) ^ (2 * k) * cexp (π * I * (n : ℂ) ^ 2 * τ)

/-- **TM0.** The moment of order `k` of the theta function. -/
def thetaMoment (k : ℕ) (τ : ℂ) : ℂ := ∑' n : ℤ, thetaTerm k n τ

theorem thetaMoment_zero (τ : ℂ) : thetaMoment 0 τ = jacobiTheta τ := by
  unfold thetaMoment thetaTerm jacobiTheta
  simp

/-- The majorant of the terms. -/
def major (m : ℕ) (y : ℝ) (n : ℤ) : ℝ := (n.natAbs : ℝ) ^ m * y ^ n.natAbs

theorem major_nat (m : ℕ) (y : ℝ) (n : ℕ) : major m y (n : ℤ) = (n : ℝ) ^ m * y ^ n := by
  unfold major
  rw [Int.natAbs_natCast]

theorem major_neg_nat (m : ℕ) (y : ℝ) (n : ℕ) : major m y (-(n : ℤ)) = (n : ℝ) ^ m * y ^ n := by
  unfold major
  rw [Int.natAbs_neg, Int.natAbs_natCast]

theorem norm_thetaTerm_le {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) (n : ℤ) :
    ‖thetaTerm k n τ‖ ≤ major (2 * k) (rexp (-π * τ.im)) n := by
  unfold thetaTerm major
  rw [norm_mul, norm_pow]
  have h1 : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (norm_exp_mul_sq_le hτ n) (by positivity)

theorem summable_major (m : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : Summable (major m y) := by
  have hn : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy0]
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * y ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one m hn
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hs.congr fun n ↦ (major_nat m y n).symm
  · exact hs.congr fun n ↦ (major_neg_nat m y n).symm

theorem tsum_major_le (m : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∑' n : ℤ, major m y n ≤ 2 * (m.factorial : ℝ) * (1 / (1 - y)) ^ (m + 1) := by
  have hn : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy0]
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * y ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one m hn
  have h1 : HasSum (fun n : ℕ ↦ major m y (n : ℤ)) (∑' n : ℕ, (n : ℝ) ^ m * y ^ n) := by
    simpa only [major_nat] using hs.hasSum
  have h2 : HasSum (fun n : ℕ ↦ major m y (-(n : ℤ))) (∑' n : ℕ, (n : ℝ) ^ m * y ^ n) := by
    simpa only [major_neg_nat] using hs.hasSum
  have h3 := (h1.of_nat_of_neg h2).tsum_eq
  have h0 : 0 ≤ major m y 0 := by unfold major; positivity
  have hch := (hasSum_choose_mul_geometric_of_norm_lt_one m hn).mul_left (m.factorial : ℝ)
  have hle : ∑' n : ℕ, (n : ℝ) ^ m * y ^ n ≤ (m.factorial : ℝ) * (1 / (1 - y) ^ (m + 1)) := by
    refine hasSum_le (fun n ↦ ?_) hs.hasSum hch
    have hnat : n ^ m ≤ m.factorial * (n + m).choose m := by
      calc n ^ m ≤ (n + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ n) m
        _ ≤ (n + 1).ascFactorial m := Nat.pow_succ_le_ascFactorial (n + 1) m
        _ = m.factorial * (n + m).choose m := Nat.ascFactorial_eq_factorial_mul_choose n m
    have hreal : (n : ℝ) ^ m ≤ (m.factorial : ℝ) * ((n + m).choose m : ℝ) := by exact_mod_cast hnat
    calc (n : ℝ) ^ m * y ^ n ≤ (m.factorial : ℝ) * ((n + m).choose m : ℝ) * y ^ n :=
          mul_le_mul_of_nonneg_right hreal (pow_nonneg hy0 n)
      _ = (m.factorial : ℝ) * (((n + m).choose m : ℝ) * y ^ n) := by ring
  rw [h3, one_div_pow]
  linarith

theorem exp_neg_pi_mul_lt_one {v : ℝ} (hv : 0 < v) : rexp (-π * v) < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hv)

theorem summable_thetaTerm (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦ thetaTerm k n τ) :=
  Summable.of_norm_bounded (summable_major (2 * k) (Real.exp_pos _).le (exp_neg_pi_mul_lt_one hτ))
    (norm_thetaTerm_le hτ k)

theorem summable_norm_thetaTerm (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ ↦ ‖thetaTerm k n τ‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_thetaTerm_le hτ k)
    (summable_major (2 * k) (Real.exp_pos _).le (exp_neg_pi_mul_lt_one hτ))

theorem hasSum_thetaTerm (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ thetaTerm k n τ) (thetaMoment k τ) :=
  (summable_thetaTerm k hτ).hasSum

/-! ### TM2: the bound and the period -/

/-- **TM2.** The moment of order `k` is at most `2 (2k)! (1 + 1/Im τ)^(2k+1)`. -/
theorem norm_thetaMoment_le (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖thetaMoment k τ‖ ≤ 2 * ((2 * k).factorial : ℝ) * (1 + 1 / τ.im) ^ (2 * k + 1) := by
  have hy0 : 0 ≤ rexp (-π * τ.im) := (Real.exp_pos _).le
  have hy1 : rexp (-π * τ.im) < 1 := exp_neg_pi_mul_lt_one hτ
  have hbound : ‖thetaMoment k τ‖ ≤ ∑' n : ℤ, major (2 * k) (rexp (-π * τ.im)) n :=
    tsum_of_norm_bounded (summable_major (2 * k) hy0 hy1).hasSum (norm_thetaTerm_le hτ k)
  have h1 := tsum_major_le (2 * k) hy0 hy1
  have hv1 : 0 < 1 + τ.im := by linarith
  have hy' : rexp (-π * τ.im) ≤ 1 / (1 + τ.im) := by
    have hle : -π * τ.im ≤ -τ.im := by nlinarith [Real.pi_gt_three]
    have h3 : 1 + τ.im ≤ rexp τ.im := by linarith [Real.add_one_le_exp τ.im]
    calc rexp (-π * τ.im) ≤ rexp (-τ.im) := Real.exp_le_exp.mpr hle
      _ = (rexp τ.im)⁻¹ := Real.exp_neg _
      _ ≤ (1 + τ.im)⁻¹ := inv_anti₀ hv1 h3
      _ = 1 / (1 + τ.im) := (one_div _).symm
  have hlow : τ.im / (1 + τ.im) ≤ 1 - rexp (-π * τ.im) := by
    have hd : τ.im / (1 + τ.im) = 1 - 1 / (1 + τ.im) := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm τ.im 1]
      exact div_self hv1.ne'
    rw [hd]
    linarith
  have hpos : 0 < τ.im / (1 + τ.im) := div_pos hτ hv1
  have hinv : 1 / (1 - rexp (-π * τ.im)) ≤ 1 + 1 / τ.im := by
    calc 1 / (1 - rexp (-π * τ.im)) ≤ 1 / (τ.im / (1 + τ.im)) :=
          one_div_le_one_div_of_le hpos hlow
      _ = 1 + 1 / τ.im := by
          rw [one_div_div, add_div, div_self hτ.ne']
          ring
  have hnn : 0 ≤ 1 / (1 - rexp (-π * τ.im)) := by
    have : 0 < 1 - rexp (-π * τ.im) := by linarith
    positivity
  have hpow : (1 / (1 - rexp (-π * τ.im))) ^ (2 * k + 1) ≤ (1 + 1 / τ.im) ^ (2 * k + 1) :=
    pow_le_pow_left₀ hnn hinv _
  calc ‖thetaMoment k τ‖ ≤ ∑' n : ℤ, major (2 * k) (rexp (-π * τ.im)) n := hbound
    _ ≤ 2 * ((2 * k).factorial : ℝ) * (1 / (1 - rexp (-π * τ.im))) ^ (2 * k + 1) := h1
    _ ≤ 2 * ((2 * k).factorial : ℝ) * (1 + 1 / τ.im) ^ (2 * k + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

theorem thetaTerm_add_two (k : ℕ) (n : ℤ) (τ : ℂ) : thetaTerm k n (τ + 2) = thetaTerm k n τ := by
  unfold thetaTerm
  have h1 : (π : ℂ) * I * (n : ℂ) ^ 2 * (τ + 2) =
      π * I * (n : ℂ) ^ 2 * τ + ((n ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **TM2.** The moments have the period 2. -/
theorem thetaMoment_add_two (k : ℕ) (τ : ℂ) : thetaMoment k (τ + 2) = thetaMoment k τ := by
  unfold thetaMoment
  exact tsum_congr fun n ↦ thetaTerm_add_two k n τ

/-! ### TM1: the derivative -/

theorem hasDerivAt_thetaTerm (k : ℕ) (n : ℤ) (w : ℂ) :
    HasDerivAt (thetaTerm k n) (π * I * thetaTerm (k + 1) n w) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (π : ℂ) * I * (n : ℂ) ^ 2 * w) ((π : ℂ) * I * (n : ℂ) ^ 2) w := by
    simpa using (hasDerivAt_id' w).const_mul ((π : ℂ) * I * (n : ℂ) ^ 2)
  have h2 := (h1.cexp).const_mul ((n : ℂ) ^ (2 * k))
  have h3 : HasDerivAt (fun w : ℂ ↦ (n : ℂ) ^ (2 * k) * cexp ((π : ℂ) * I * (n : ℂ) ^ 2 * w))
      (π * I * thetaTerm (k + 1) n w) w := by
    convert h2 using 1
    unfold thetaTerm
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    ring
  exact h3

/-- **TM1.** The moment of order `k` has the derivative `π i` times the moment of order `k + 1`. -/
theorem hasDerivAt_thetaMoment (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (thetaMoment k) (π * I * thetaMoment (k + 1) τ) τ := by
  have hε0 : 0 < τ.im / 2 := by positivity
  have ht : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have ht' : IsPreconnected {w : ℂ | τ.im / 2 < w.im} :=
    (convex_halfSpace_im_gt (τ.im / 2)).isPreconnected
  have hτt : τ ∈ {w : ℂ | τ.im / 2 < w.im} := by
    show τ.im / 2 < τ.im
    linarith
  have hy0 : 0 ≤ rexp (-π * (τ.im / 2)) := (Real.exp_pos _).le
  have hy1 : rexp (-π * (τ.im / 2)) < 1 := exp_neg_pi_mul_lt_one hε0
  have hu : Summable (fun n : ℤ ↦ π * major (2 * (k + 1)) (rexp (-π * (τ.im / 2))) n) :=
    (summable_major _ hy0 hy1).mul_left π
  have hg' : ∀ (n : ℤ) (w : ℂ), w ∈ {w : ℂ | τ.im / 2 < w.im} →
      ‖(π : ℂ) * I * thetaTerm (k + 1) n w‖ ≤ π * major (2 * (k + 1)) (rexp (-π * (τ.im / 2))) n := by
    intro n w hw
    have hw' : τ.im / 2 < w.im := hw
    have hw0 : 0 < w.im := lt_trans hε0 hw'
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_thetaTerm_le hw0 (k + 1) n).trans ?_) Real.pi_pos.le
    unfold major
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) _
    nlinarith [Real.pi_pos]
  have h := hasDerivAt_tsum_of_isPreconnected hu ht ht'
    (fun n w _ ↦ hasDerivAt_thetaTerm k n w) hg' hτt (summable_thetaTerm k hτ) hτt
  rw [tsum_mul_left] at h
  exact h

theorem differentiableAt_thetaMoment (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (thetaMoment k) τ :=
  (hasDerivAt_thetaMoment k hτ).differentiableAt

/-! ### TM3: the laws at `-1/τ` -/

theorem ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := by
  rintro rfl
  simp at hτ

theorem neg_one_div_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h := UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  have he : (-1 / τ) = (-τ)⁻¹ := by rw [neg_div, one_div, inv_neg]
  rw [he]
  exact h

/-- `ρ(τ) = (-iτ)^(1/2)`, the factor of the law of the theta function. -/
def rho (τ : ℂ) : ℂ := (-I * τ) ^ (1 / 2 : ℂ)

theorem rho_sq (τ : ℂ) : rho τ ^ 2 = -I * τ := by
  unfold rho
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow _ two_ne_zero

theorem rho_pow_four (τ : ℂ) : rho τ ^ 4 = -τ ^ 2 := by
  have h : rho τ ^ 4 = (rho τ ^ 2) ^ 2 := by ring
  rw [h, rho_sq]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination τ ^ 2 * hI

theorem hasDerivAt_rho {τ : ℂ} (hτ : 0 < τ.im) : HasDerivAt rho (rho τ / (2 * τ)) τ := by
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hmem : -I * τ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simpa using hτ
  have h1 : HasDerivAt (fun w : ℂ ↦ -I * w) (-I) τ := by
    simpa using (hasDerivAt_id' τ).const_mul (-I)
  have h2 := h1.cpow_const (c := (1 / 2 : ℂ)) hmem
  have hne : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0
  have h3 : HasDerivAt (fun w : ℂ ↦ (-I * w) ^ (1 / 2 : ℂ)) (rho τ / (2 * τ)) τ := by
    convert h2 using 1
    unfold rho
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
    field_simp
  exact h3

/-- **TM3, the law of `μ_0`** (Mathlib's `jacobiTheta_S_smul`). -/
theorem law_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaMoment 0 (-1 / τ) = rho τ * thetaMoment 0 τ := by
  have h := jacobiTheta_S_smul ⟨τ, hτ⟩
  have hS : ((ModularGroup.S • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = (-τ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
  rw [hS] at h
  have he : (-1 / τ) = (-τ)⁻¹ := by rw [neg_div, one_div, inv_neg]
  rw [thetaMoment_zero, thetaMoment_zero, he]
  exact h

/-- If `F(-1/w) = G(w)` on the upper half plane, then `F'(-1/τ) = τ² G'(τ)`. -/
theorem deriv_at_neg_inv {F G : ℂ → ℂ} {F' G' τ : ℂ} (hτ : 0 < τ.im)
    (hF : HasDerivAt F F' (-1 / τ)) (hG : HasDerivAt G G' τ)
    (h : ∀ w : ℂ, 0 < w.im → F (-1 / w) = G w) : F' = τ ^ 2 * G' := by
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hinv : HasDerivAt (fun w : ℂ ↦ -1 / w) (1 / τ ^ 2) τ := by
    have h0 := (hasDerivAt_inv hτ0).const_mul (-1 : ℂ)
    have hfun : (fun w : ℂ ↦ -1 / w) = fun y ↦ -1 * y⁻¹ := by
      funext w
      rw [div_eq_mul_inv]
    have hval : (1 / τ ^ 2 : ℂ) = -1 * -(τ ^ 2)⁻¹ := by
      rw [one_div]
      ring
    rw [hfun, hval]
    exact h0
  have hcomp : HasDerivAt (fun w ↦ F (-1 / w)) (F' * (1 / τ ^ 2)) τ :=
    HasDerivAt.comp τ hF hinv
  have heq : (fun w ↦ F (-1 / w)) =ᶠ[𝓝 τ] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ] with w hw
    exact h w hw
  have hG' : HasDerivAt G (F' * (1 / τ ^ 2)) τ := hcomp.congr_of_eventuallyEq heq.symm
  have hu := hG'.unique hG
  rw [← hu, mul_comm F', ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 hτ0), one_mul]

/-- **TM3, the law of `μ_1`.** -/
theorem law_one {τ : ℂ} (hτ : 0 < τ.im) :
    π * I * thetaMoment 1 (-1 / τ) =
      rho τ * (τ * thetaMoment 0 τ / 2 + τ ^ 2 * (π * I * thetaMoment 1 τ)) := by
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hF : HasDerivAt (thetaMoment 0) (π * I * thetaMoment 1 (-1 / τ)) (-1 / τ) :=
    hasDerivAt_thetaMoment 0 (neg_one_div_im_pos hτ)
  have h0 : HasDerivAt (thetaMoment 0) (π * I * thetaMoment 1 τ) τ := hasDerivAt_thetaMoment 0 hτ
  have hG := (hasDerivAt_rho hτ).fun_mul h0
  have key := deriv_at_neg_inv hτ hF hG (fun w hw ↦ law_zero hw)
  rw [key]
  field_simp

/-- **TM3, the law of `μ_2`.** -/
theorem law_two {τ : ℂ} (hτ : 0 < τ.im) :
    (π * I) ^ 2 * thetaMoment 2 (-1 / τ) =
      rho τ * (3 / 4 * τ ^ 2 * thetaMoment 0 τ + 3 * τ ^ 3 * (π * I * thetaMoment 1 τ)
        + τ ^ 4 * ((π * I) ^ 2 * thetaMoment 2 τ)) := by
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hF1 : HasDerivAt (thetaMoment 1) (π * I * thetaMoment 2 (-1 / τ)) (-1 / τ) :=
    hasDerivAt_thetaMoment 1 (neg_one_div_im_pos hτ)
  have hF := hF1.const_mul ((π : ℂ) * I)
  have h0 : HasDerivAt (thetaMoment 0) (π * I * thetaMoment 1 τ) τ := hasDerivAt_thetaMoment 0 hτ
  have h1 : HasDerivAt (thetaMoment 1) (π * I * thetaMoment 2 τ) τ := hasDerivAt_thetaMoment 1 hτ
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 τ := hasDerivAt_id' τ
  have hA := ((hid.fun_mul h0).div_const 2).fun_add
    ((hid.fun_mul hid).fun_mul (h1.const_mul ((π : ℂ) * I)))
  have hG := (hasDerivAt_rho hτ).fun_mul hA
  have key := deriv_at_neg_inv hτ hF hG (fun w hw ↦ by rw [law_one hw]; ring)
  have hL : (π * I) ^ 2 * thetaMoment 2 (-1 / τ) = π * I * (π * I * thetaMoment 2 (-1 / τ)) := by
    ring
  rw [hL, key]
  field_simp
  ring

/-- **TM3, the law of `μ_3`.** -/
theorem law_three {τ : ℂ} (hτ : 0 < τ.im) :
    (π * I) ^ 3 * thetaMoment 3 (-1 / τ) =
      rho τ * (15 / 8 * τ ^ 3 * thetaMoment 0 τ + 45 / 4 * τ ^ 4 * (π * I * thetaMoment 1 τ)
        + 15 / 2 * τ ^ 5 * ((π * I) ^ 2 * thetaMoment 2 τ)
        + τ ^ 6 * ((π * I) ^ 3 * thetaMoment 3 τ)) := by
  have hτ0 : τ ≠ 0 := ne_zero_of_im_pos hτ
  have hF2 : HasDerivAt (thetaMoment 2) (π * I * thetaMoment 3 (-1 / τ)) (-1 / τ) :=
    hasDerivAt_thetaMoment 2 (neg_one_div_im_pos hτ)
  have hF := hF2.const_mul (((π : ℂ) * I) ^ 2)
  have h0 : HasDerivAt (thetaMoment 0) (π * I * thetaMoment 1 τ) τ := hasDerivAt_thetaMoment 0 hτ
  have h1 : HasDerivAt (thetaMoment 1) (π * I * thetaMoment 2 τ) τ := hasDerivAt_thetaMoment 1 hτ
  have h2 : HasDerivAt (thetaMoment 2) (π * I * thetaMoment 3 τ) τ := hasDerivAt_thetaMoment 2 hτ
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 τ := hasDerivAt_id' τ
  have hy2 := hid.fun_mul hid
  have hy3 := hy2.fun_mul hid
  have hy4 := hy3.fun_mul hid
  have hT1 := (hy2.const_mul (3 / 4 : ℂ)).fun_mul h0
  have hT2 := (hy3.const_mul (3 : ℂ)).fun_mul (h1.const_mul ((π : ℂ) * I))
  have hT3 := hy4.fun_mul (h2.const_mul (((π : ℂ) * I) ^ 2))
  have hA := (hT1.fun_add hT2).fun_add hT3
  have hG := (hasDerivAt_rho hτ).fun_mul hA
  have key := deriv_at_neg_inv hτ hF hG (fun w hw ↦ by rw [law_two hw]; ring)
  have hL : (π * I) ^ 3 * thetaMoment 3 (-1 / τ) =
      (π * I) ^ 2 * (π * I * thetaMoment 3 (-1 / τ)) := by
    ring
  rw [hL, key]
  field_simp
  ring

/-! ### TM4: the form of weight eight -/

/-- **TM4.** `Ψ = μ_0³ μ_3 - 15 μ_0² μ_1 μ_2 + 30 μ_0 μ_1³`. -/
def thetaSix (τ : ℂ) : ℂ :=
  thetaMoment 0 τ ^ 3 * thetaMoment 3 τ - 15 * thetaMoment 0 τ ^ 2 * thetaMoment 1 τ * thetaMoment 2 τ
    + 30 * thetaMoment 0 τ * thetaMoment 1 τ ^ 3

theorem pi_mul_I_ne_zero : (π : ℂ) * I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero

/-- **TM4.** The law of `Ψ` at `-1/τ`. -/
theorem thetaSix_S {τ : ℂ} (hτ : 0 < τ.im) : thetaSix (-1 / τ) = -τ ^ 8 * thetaSix τ := by
  have h0 := law_zero hτ
  have h1 := law_one hτ
  have h2 := law_two hτ
  have h3 := law_three hτ
  have hρ := rho_pow_four τ
  have hs : ((π : ℂ) * I) ^ 3 ≠ 0 := pow_ne_zero 3 pi_mul_I_ne_zero
  apply mul_left_cancel₀ hs
  unfold thetaSix
  have key : (π * I) ^ 3 * (thetaMoment 0 (-1 / τ) ^ 3 * thetaMoment 3 (-1 / τ)
      - 15 * thetaMoment 0 (-1 / τ) ^ 2 * thetaMoment 1 (-1 / τ) * thetaMoment 2 (-1 / τ)
      + 30 * thetaMoment 0 (-1 / τ) * thetaMoment 1 (-1 / τ) ^ 3) =
      thetaMoment 0 (-1 / τ) ^ 3 * ((π * I) ^ 3 * thetaMoment 3 (-1 / τ))
      - 15 * thetaMoment 0 (-1 / τ) ^ 2 * (π * I * thetaMoment 1 (-1 / τ))
          * ((π * I) ^ 2 * thetaMoment 2 (-1 / τ))
      + 30 * thetaMoment 0 (-1 / τ) * (π * I * thetaMoment 1 (-1 / τ)) ^ 3 := by
    ring
  rw [key, h3, h2, h1, h0]
  linear_combination (τ ^ 6 * (thetaMoment 0 τ ^ 3 * ((π * I) ^ 3 * thetaMoment 3 τ)
    - 15 * thetaMoment 0 τ ^ 2 * (π * I * thetaMoment 1 τ) * ((π * I) ^ 2 * thetaMoment 2 τ)
    + 30 * thetaMoment 0 τ * (π * I * thetaMoment 1 τ) ^ 3)) * hρ

/-- **TM4.** `Ψ` has the period 2. -/
theorem thetaSix_add_two (τ : ℂ) : thetaSix (τ + 2) = thetaSix τ := by
  unfold thetaSix
  rw [thetaMoment_add_two, thetaMoment_add_two, thetaMoment_add_two, thetaMoment_add_two]

/-- **TM4.** `Ψ` is differentiable on the upper half plane. -/
theorem differentiableAt_thetaSix {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ thetaSix τ := by
  have d0 := differentiableAt_thetaMoment 0 hτ
  have d1 := differentiableAt_thetaMoment 1 hτ
  have d2 := differentiableAt_thetaMoment 2 hτ
  have d3 := differentiableAt_thetaMoment 3 hτ
  unfold thetaSix
  exact (((d0.pow 3).mul d3).sub ((((differentiableAt_const _).mul (d0.pow 2)).mul d1).mul d2)).add
    (((differentiableAt_const _).mul d0).mul (d1.pow 3))

/-- **TM4.** `Ψ` is at most a polynomial in `1 + 1/Im τ`. -/
theorem norm_thetaSix_le {τ : ℂ} (hτ : 0 < τ.im) :
    ‖thetaSix τ‖ ≤ 26880 * (1 + 1 / τ.im) ^ 10 := by
  have b0 := norm_thetaMoment_le 0 hτ
  have b1 := norm_thetaMoment_le 1 hτ
  have b2 := norm_thetaMoment_le 2 hτ
  have b3 := norm_thetaMoment_le 3 hτ
  have hL : (1 : ℝ) ≤ 1 + 1 / τ.im := by
    have : 0 ≤ 1 / τ.im := by positivity
    linarith
  set L : ℝ := 1 + 1 / τ.im with hLdef
  have hL0 : 0 ≤ L := by linarith
  norm_num at b0 b1 b2 b3
  have n0 := norm_nonneg (thetaMoment 0 τ)
  have n1 := norm_nonneg (thetaMoment 1 τ)
  have n2 := norm_nonneg (thetaMoment 2 τ)
  have n3 := norm_nonneg (thetaMoment 3 τ)
  have c0 : ‖thetaMoment 0 τ‖ ≤ 2 * L := by linarith [b0]
  have c1 : ‖thetaMoment 1 τ‖ ≤ 4 * L ^ 3 := by linarith [b1]
  have c2 : ‖thetaMoment 2 τ‖ ≤ 48 * L ^ 5 := by linarith [b2]
  have c3 : ‖thetaMoment 3 τ‖ ≤ 1440 * L ^ 7 := by linarith [b3]
  have t1 : ‖thetaMoment 0 τ ^ 3 * thetaMoment 3 τ‖ ≤ (2 * L) ^ 3 * (1440 * L ^ 7) := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ n0 c0 3) c3 n3 (by positivity)
  have t2 : ‖15 * thetaMoment 0 τ ^ 2 * thetaMoment 1 τ * thetaMoment 2 τ‖ ≤
      15 * (2 * L) ^ 2 * (4 * L ^ 3) * (48 * L ^ 5) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have h15 : ‖(15 : ℂ)‖ = 15 := by norm_num
    rw [h15]
    have ha : 15 * ‖thetaMoment 0 τ‖ ^ 2 ≤ 15 * (2 * L) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n0 c0 2) (by norm_num)
    exact mul_le_mul (mul_le_mul ha c1 n1 (by positivity)) c2 n2 (by positivity)
  have t3 : ‖30 * thetaMoment 0 τ * thetaMoment 1 τ ^ 3‖ ≤ 30 * (2 * L) * (4 * L ^ 3) ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow]
    have h30 : ‖(30 : ℂ)‖ = 30 := by norm_num
    rw [h30]
    have ha : 30 * ‖thetaMoment 0 τ‖ ≤ 30 * (2 * L) := mul_le_mul_of_nonneg_left c0 (by norm_num)
    exact mul_le_mul ha (pow_le_pow_left₀ n1 c1 3) (by positivity) (by positivity)
  have htot : ‖thetaSix τ‖ ≤ ‖thetaMoment 0 τ ^ 3 * thetaMoment 3 τ‖
      + ‖15 * thetaMoment 0 τ ^ 2 * thetaMoment 1 τ * thetaMoment 2 τ‖
      + ‖30 * thetaMoment 0 τ * thetaMoment 1 τ ^ 3‖ := by
    unfold thetaSix
    have e1 := norm_add_le (thetaMoment 0 τ ^ 3 * thetaMoment 3 τ
      - 15 * thetaMoment 0 τ ^ 2 * thetaMoment 1 τ * thetaMoment 2 τ)
      (30 * thetaMoment 0 τ * thetaMoment 1 τ ^ 3)
    have e2 := norm_sub_le (thetaMoment 0 τ ^ 3 * thetaMoment 3 τ)
      (15 * thetaMoment 0 τ ^ 2 * thetaMoment 1 τ * thetaMoment 2 τ)
    linarith
  have hsum : (2 * L) ^ 3 * (1440 * L ^ 7) + 15 * (2 * L) ^ 2 * (4 * L ^ 3) * (48 * L ^ 5)
      + 30 * (2 * L) * (4 * L ^ 3) ^ 3 = 26880 * L ^ 10 := by ring
  linarith

end

end Aperanton.ThetaMoments
