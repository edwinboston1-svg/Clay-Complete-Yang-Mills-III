/-
  Aperanton/EtaProductEight.lean

  THE PRODUCT `η(z)⁸ η(2z)⁸` ON THE UNIT DISC AND ITS COEFFICIENTS: module D of the thirty-fourth stake
  (Langlands page, section 75, staked at `60328daa43` before any line of this file).

  WHAT THIS FILE PROVES.
    EP1  `etaEight_mul_eq`: `η(z)⁸ η(2z)⁸ = etaF (e^(2πiz))` with
         `etaF q = q (∏ (1 - q^m))⁸ (∏ (1 - q^(2m)))⁸`, differentiable on the open unit disc.
    EP2  `diskExp_etaCoeff`: `etaF q = ∑ etaCoeff n * q ^ n` on the disc, where `etaCoeff n` is the
         coefficient of `X^n` in `etaPoly n = X ∏_{m=1}^{n} (1 - X^m)⁸ (1 - X^(2m))⁸`;
         `coeff_etaPoly_of_le`: it is the coefficient of `X^n` in `etaPoly N` for every `N ≥ n`;
         `etaCoeff 0 = 0`, `etaCoeff 1 = 1`, `etaCoeff 2 = -8`.
    EP3  `etaEight_S`: `η(-1/z)⁸ = z⁴ η(z)⁸`; `etaEight_add_one`: `η(z + 1)⁸ = e^(2πi/3) η(z)⁸`;
         `etaEight_cube`: `(η⁸)³ = Δ`.
    With them: `exp_le_norm_etaEight_pow_six`, a lower bound of `‖η(z)⁸‖⁶` far up.

  The road of EP2: `etaF = (the truncated product) * (the tail)`, the tail is `1 + O(‖q‖^(N+1))` by
  `‖∏ (1 + f) - 1‖ ≤ exp (∑ ‖f‖) - 1`, the truncated product is `O(‖q‖)`, and DS2 of `DiskSeries`.
  EP3 is Mathlib's law of `η` at `-1/z` at the eighth power.  Textbook mathematics: W = 0.
-/
module

public import Mathlib
public import Aperanton.DiskSeries

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.EtaProductEight

open Complex Filter Topology Finset
open scoped Real
open Aperanton.DiskSeries

noncomputable section

/-! ### The product of Euler and its tails -/

/-- The product `∏ (1 - q^(n+1))`. -/
def eulerProd (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

/-- The tail `∏ (1 - q^(n+N+1))`. -/
def eulerTail (N : ℕ) (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + N + 1))

theorem eulerTail_zero (q : ℂ) : eulerTail 0 q = eulerProd q := rfl

theorem summable_norm_tail (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖-q ^ (n + N + 1)‖ := by
  have h := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ (N + 1))
  refine h.congr fun n ↦ ?_
  rw [norm_neg, norm_pow, add_assoc, pow_add]
  ring

theorem multipliable_tail (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + N + 1) := by
  have h := multipliable_one_add_of_summable (summable_norm_tail N hq)
  simpa [sub_eq_add_neg] using h

/-- The distance to `1` of an infinite product, by the sum of the norms. -/
theorem norm_tprod_one_add_sub_one_le {f : ℕ → ℂ} (hf : Summable fun n ↦ ‖f n‖) :
    ‖∏' n, (1 + f n) - 1‖ ≤ Real.exp (∑' n, ‖f n‖) - 1 := by
  have hm : Multipliable fun n ↦ 1 + f n := multipliable_one_add_of_summable hf
  have ht := hm.hasProd.tendsto_prod_nat
  have ht' : Tendsto (fun n ↦ ‖∏ i ∈ range n, (1 + f i) - 1‖) atTop
      (𝓝 ‖∏' n, (1 + f n) - 1‖) := (ht.sub_const 1).norm
  refine le_of_tendsto' ht' fun n ↦ ?_
  have h1 := Finset.norm_prod_one_add_sub_one_le (range n) f
  have h2 : ∑ i ∈ range n, ‖f i‖ ≤ ∑' i, ‖f i‖ :=
    hf.sum_le_tsum (range n) (fun i _ ↦ norm_nonneg _)
  have h3 := Real.exp_le_exp.mpr h2
  linarith

theorem pow_succ_le_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) : r ^ (N + 1) ≤ r := by
  calc r ^ (N + 1) = r ^ N * r := pow_succ r N
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) hr0
    _ = r := one_mul r

/-- The tail of the product of Euler is `1 + O(‖q‖^(N+1))`. -/
theorem norm_eulerTail_sub_one_le (N : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖eulerTail N q - 1‖ ≤ 2 * ‖q‖ ^ (N + 1) := by
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq (by norm_num)
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hsum := summable_norm_tail N hq1
  have h1 := norm_tprod_one_add_sub_one_le hsum
  have he : eulerTail N q = ∏' n : ℕ, (1 + -q ^ (n + N + 1)) := by
    unfold eulerTail
    simp only [sub_eq_add_neg]
  rw [← he] at h1
  have hS : HasSum (fun n : ℕ ↦ ‖-q ^ (n + N + 1)‖) (‖q‖ ^ (N + 1) * (1 - ‖q‖)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one hr0 hq1).mul_left (‖q‖ ^ (N + 1))
    have hfun : (fun n : ℕ ↦ ‖-q ^ (n + N + 1)‖) = fun n ↦ ‖q‖ ^ (N + 1) * ‖q‖ ^ n := by
      funext n
      rw [norm_neg, norm_pow, add_assoc, pow_add]
      ring
    rw [hfun]
    exact h
  rw [hS.tsum_eq] at h1
  have hpow : ‖q‖ ^ (N + 1) ≤ ‖q‖ := pow_succ_le_self hr0 hq1.le N
  have hpow0 : 0 ≤ ‖q‖ ^ (N + 1) := pow_nonneg hr0 _
  have hinv : (1 - ‖q‖)⁻¹ ≤ 4 / 3 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith : (3 / 4 : ℝ) ≤ 1 - ‖q‖)
    calc (1 - ‖q‖)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := h
      _ = 4 / 3 := by norm_num
  have hinv0 : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.mpr (by linarith)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ‖q‖ ^ (N + 1) * (1 - ‖q‖)⁻¹ := ⟨_, rfl⟩
  rw [← hSdef] at h1
  have hS0 : 0 ≤ S := by rw [hSdef]; exact mul_nonneg hpow0 hinv0
  have hS1 : S ≤ 4 / 3 * ‖q‖ ^ (N + 1) := by
    rw [hSdef, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv hpow0
  have hS2 : S ≤ 1 / 3 := by linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval hS0 (by linarith : S < 1)
  have hdiv : 1 / (1 - S) ≤ 1 + 3 / 2 * S := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - S)]
    nlinarith [mul_nonneg hS0 (by linarith : (0 : ℝ) ≤ 1 - 3 * S)]
  linarith

/-- If `u` is within `ε ≤ 1` of `1`, its `k`-th power is within `(2^k - 1) ε` of `1`. -/
theorem norm_pow_sub_one_le {u : ℂ} {ε : ℝ} (h : ‖u - 1‖ ≤ ε) (hε : ε ≤ 1) :
    ∀ k : ℕ, ‖u ^ k - 1‖ ≤ (2 ^ k - 1) * ε := by
  have hu : ‖u‖ ≤ 2 := by
    have h1 := norm_add_le (u - 1) 1
    rw [sub_add_cancel, norm_one] at h1
    linarith
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have he : u ^ (k + 1) - 1 = u * (u ^ k - 1) + (u - 1) := by ring
    have h1 : ‖u * (u ^ k - 1)‖ ≤ 2 * ((2 ^ k - 1) * ε) := by
      rw [norm_mul]
      exact mul_le_mul hu ih (norm_nonneg _) (by norm_num)
    have h2 := norm_add_le (u * (u ^ k - 1)) (u - 1)
    have h3 : ((2 : ℝ) ^ (k + 1) - 1) * ε = 2 * ((2 ^ k - 1) * ε) + ε := by ring
    rw [he, h3]
    linarith

/-- The two tails at the eighth power are `1 + O(‖q‖^(N+1))`. -/
theorem norm_tailEight_sub_one_le (N : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    ‖eulerTail N q ^ 8 * eulerTail N (q ^ 2) ^ 8 - 1‖ ≤ 131070 * ‖q‖ ^ (N + 1) := by
  have hr0 := norm_nonneg q
  have hsq : ‖q ^ 2‖ ≤ ‖q‖ := by
    rw [norm_pow]
    nlinarith
  have hq2 : ‖q ^ 2‖ ≤ 1 / 4 := hsq.trans hq
  have hx := norm_eulerTail_sub_one_le N hq
  have hy0 := norm_eulerTail_sub_one_le N hq2
  have hpowle : ‖q ^ 2‖ ^ (N + 1) ≤ ‖q‖ ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg _) hsq _
  have hy : ‖eulerTail N (q ^ 2) - 1‖ ≤ 2 * ‖q‖ ^ (N + 1) := by linarith
  have hpow : ‖q‖ ^ (N + 1) ≤ ‖q‖ := pow_succ_le_self hr0 (by linarith) N
  have hε : 2 * ‖q‖ ^ (N + 1) ≤ 1 := by linarith
  have e1 : ((2 : ℝ) ^ 8 - 1) * (2 * ‖q‖ ^ (N + 1)) = 510 * ‖q‖ ^ (N + 1) := by ring
  have hx8 := norm_pow_sub_one_le hx hε 8
  have hy8 := norm_pow_sub_one_le hy hε 8
  rw [e1] at hx8 hy8
  have hnx : ‖eulerTail N q ^ 8‖ ≤ 256 := by
    have h1 := norm_add_le (eulerTail N q ^ 8 - 1) 1
    rw [sub_add_cancel, norm_one] at h1
    linarith
  have he : eulerTail N q ^ 8 * eulerTail N (q ^ 2) ^ 8 - 1 =
      eulerTail N q ^ 8 * (eulerTail N (q ^ 2) ^ 8 - 1) + (eulerTail N q ^ 8 - 1) := by ring
  have h1 : ‖eulerTail N q ^ 8 * (eulerTail N (q ^ 2) ^ 8 - 1)‖ ≤
      256 * (510 * ‖q‖ ^ (N + 1)) := by
    rw [norm_mul]
    exact mul_le_mul hnx hy8 (norm_nonneg _) (by norm_num)
  have h2 := norm_add_le (eulerTail N q ^ 8 * (eulerTail N (q ^ 2) ^ 8 - 1))
    (eulerTail N q ^ 8 - 1)
  rw [he]
  linarith

theorem eulerProd_split (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    eulerProd q = (∏ i ∈ range N, (1 - q ^ (i + 1))) * eulerTail N q := by
  unfold eulerProd eulerTail
  exact (Multipliable.prod_mul_tprod_nat_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1)) (k := N)
    (multipliable_tail N hq)).symm

theorem half_le_norm_eulerProd {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) : 1 / 2 ≤ ‖eulerProd q‖ := by
  have h := norm_eulerTail_sub_one_le 0 hq
  rw [eulerTail_zero, zero_add, pow_one] at h
  have h1 := norm_add_le (eulerProd q) (1 - eulerProd q)
  rw [add_sub_cancel, norm_one, norm_sub_rev] at h1
  linarith

/-! ### EP1: the function on the disc -/

/-- **EP1.** `F̃(q) = q (∏ (1 - q^m))⁸ (∏ (1 - q^(2m)))⁸`. -/
def etaF (q : ℂ) : ℂ := q * eulerProd q ^ 8 * eulerProd (q ^ 2) ^ 8

theorem norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

/-- **EP1.** `etaF` is differentiable on the open unit disc. -/
theorem differentiableOn_etaF : DifferentiableOn ℂ etaF (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ eulerProd (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow
  have hsq : DifferentiableOn ℂ (fun q : ℂ ↦ q ^ 2) (Metric.ball 0 1) :=
    (differentiable_pow 2).differentiableOn
  have hmaps : Set.MapsTo (fun q : ℂ ↦ q ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    have hq' : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    show q ^ 2 ∈ Metric.ball (0 : ℂ) 1
    exact mem_ball_zero_iff.mpr (norm_sq_lt_one hq')
  have h2 : DifferentiableOn ℂ (fun q : ℂ ↦ eulerProd (q ^ 2)) (Metric.ball 0 1) :=
    h1.comp hsq hmaps
  have hid : DifferentiableOn ℂ (fun q : ℂ ↦ q) (Metric.ball 0 1) := differentiableOn_id
  exact (hid.mul (h1.pow 8)).mul (h2.pow 8)

/-! ### EP2: the coefficients -/

/-- The truncated product `X ∏_{m=1}^{N} (1 - X^m)⁸ (1 - X^(2m))⁸`, in `ℤ[X]`. -/
def etaPoly (N : ℕ) : Polynomial ℤ :=
  Polynomial.X * ∏ m ∈ range N,
    ((1 - Polynomial.X ^ (m + 1)) ^ 8 * (1 - Polynomial.X ^ (2 * (m + 1))) ^ 8)

/-- The truncated product, with complex coefficients. -/
def etaPolyC (N : ℕ) : Polynomial ℂ := (etaPoly N).map (Int.castRingHom ℂ)

theorem eval_etaPolyC (N : ℕ) (q : ℂ) :
    (etaPolyC N).eval q =
      q * (∏ i ∈ range N, (1 - q ^ (i + 1))) ^ 8 *
        (∏ i ∈ range N, (1 - (q ^ 2) ^ (i + 1))) ^ 8 := by
  unfold etaPolyC etaPoly
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, mul_assoc]
  simp only [pow_mul]

theorem coeff_etaPolyC (N k : ℕ) : (etaPolyC N).coeff k = ((etaPoly N).coeff k : ℂ) := by
  unfold etaPolyC
  rw [Polynomial.coeff_map]
  simp

theorem coeff_etaPolyC_zero (N : ℕ) : (etaPolyC N).coeff 0 = 0 := by
  unfold etaPolyC etaPoly
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.coeff_X_mul_zero]

/-- `etaF` is the truncated product times the two tails at the eighth power. -/
theorem etaF_eq_mul (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    etaF q = (etaPolyC N).eval q * (eulerTail N q ^ 8 * eulerTail N (q ^ 2) ^ 8) := by
  unfold etaF
  rw [eval_etaPolyC, eulerProd_split N hq, eulerProd_split N (norm_sq_lt_one hq)]
  ring

theorem exists_norm_etaPolyC_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖(etaPolyC N).eval q‖ ≤ C * ‖q‖ := by
  obtain ⟨C, hC0, hC⟩ := (diskExp_polynomial (etaPolyC N)).norm_le_of_coeff_zero (N := 1)
    (fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      exact coeff_etaPolyC_zero N)
  refine ⟨C, hC0, fun q hq ↦ ?_⟩
  have h := hC q hq
  rwa [pow_one] at h

/-- The Taylor coefficients of `etaF` at `0`. -/
def etaTaylor (n : ℕ) : ℂ := iteratedDeriv n etaF 0 / (n.factorial : ℂ)

theorem diskExp_etaTaylor : DiskExp etaTaylor etaF :=
  diskExp_of_differentiableOn differentiableOn_etaF

/-- The Taylor coefficient of index `k` of `etaF` is the coefficient of `X^k` in the truncated product
to any `N` with `k < N + 2`. -/
theorem etaTaylor_eq_coeff (N k : ℕ) (hk : k < N + 2) :
    etaTaylor k = ((etaPoly N).coeff k : ℂ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_etaPolyC_le N
  have hsub := diskExp_etaTaylor.sub (diskExp_polynomial (etaPolyC N))
  have hbound : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ ≤ 1 / 4 →
      ‖etaF q - (etaPolyC N).eval q‖ ≤ (131070 * C) * ‖q‖ ^ (N + 2) := by
    intro q _ hq
    have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq (by norm_num)
    have he : etaF q - (etaPolyC N).eval q =
        (etaPolyC N).eval q * (eulerTail N q ^ 8 * eulerTail N (q ^ 2) ^ 8 - 1) := by
      rw [etaF_eq_mul N hq1]
      ring
    rw [he, norm_mul]
    have h1 := hC q (by linarith)
    have h2 := norm_tailEight_sub_one_le N hq
    calc ‖(etaPolyC N).eval q‖ * ‖eulerTail N q ^ 8 * eulerTail N (q ^ 2) ^ 8 - 1‖
        ≤ (C * ‖q‖) * (131070 * ‖q‖ ^ (N + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg q))
      _ = (131070 * C) * ‖q‖ ^ (N + 2) := by ring
  have hz := DiskExp.coeff_eq_zero_of_bound (C := 131070 * C) (r₀ := 1 / 4) (by norm_num)
    (N + 2) _ _ hsub hbound k hk
  have hz' : etaTaylor k - (etaPolyC N).coeff k = 0 := hz
  rw [coeff_etaPolyC] at hz'
  exact sub_eq_zero.mp hz'

/-- **EP2.** The coefficient of `X^n` in `X ∏_{m=1}^{n} (1 - X^m)⁸ (1 - X^(2m))⁸`. -/
def etaCoeff (n : ℕ) : ℤ := (etaPoly n).coeff n

theorem etaTaylor_eq (n : ℕ) : etaTaylor n = (etaCoeff n : ℂ) :=
  etaTaylor_eq_coeff n n (by omega)

/-- **EP2.** `etaF q = ∑ etaCoeff n * q ^ n` on the open unit disc. -/
theorem diskExp_etaCoeff : DiskExp (fun n ↦ (etaCoeff n : ℂ)) etaF := by
  have he : (fun n ↦ (etaCoeff n : ℂ)) = etaTaylor := funext fun n ↦ (etaTaylor_eq n).symm
  rw [he]
  exact diskExp_etaTaylor

/-- **EP2.** `etaCoeff n` is the coefficient of `X^n` in the truncated product to any `N ≥ n`. -/
theorem coeff_etaPoly_of_le {n N : ℕ} (h : n ≤ N) : (etaPoly N).coeff n = etaCoeff n := by
  have h1 := etaTaylor_eq_coeff N n (by omega)
  have h2 := etaTaylor_eq n
  have h3 : (((etaPoly N).coeff n : ℤ) : ℂ) = ((etaCoeff n : ℤ) : ℂ) := h1.symm.trans h2
  exact_mod_cast h3

theorem etaCoeff_zero : etaCoeff 0 = 0 := by
  unfold etaCoeff etaPoly
  rw [Polynomial.coeff_X_mul_zero]

theorem etaCoeff_one : etaCoeff 1 = 1 := by
  have h1 := etaTaylor_eq_coeff 0 1 (by norm_num)
  have h2 := etaTaylor_eq 1
  have h3 : ((etaCoeff 1 : ℤ) : ℂ) = (((etaPoly 0).coeff 1 : ℤ) : ℂ) := h2.symm.trans h1
  have h4 : etaCoeff 1 = (etaPoly 0).coeff 1 := by exact_mod_cast h3
  rw [h4]
  unfold etaPoly
  simp

theorem etaCoeff_two : etaCoeff 2 = -8 := by
  have h1 := etaTaylor_eq_coeff 1 2 (by norm_num)
  have h2 := etaTaylor_eq 2
  have h3 : ((etaCoeff 2 : ℤ) : ℂ) = (((etaPoly 1).coeff 2 : ℤ) : ℂ) := h2.symm.trans h1
  have h4 : etaCoeff 2 = (etaPoly 1).coeff 2 := by exact_mod_cast h3
  have hp : etaPoly 1 =
      Polynomial.X * ((1 - Polynomial.X) ^ 8 * (1 - Polynomial.X ^ 2) ^ 8) := by
    unfold etaPoly
    simp
  rw [h4, hp, Polynomial.coeff_X_mul]
  have hd := Polynomial.coeff_derivative
    ((1 - Polynomial.X : Polynomial ℤ) ^ 8 * (1 - Polynomial.X ^ 2) ^ 8) 0
  rw [Polynomial.coeff_zero_eq_eval_zero] at hd
  have he : (Polynomial.derivative
      ((1 - Polynomial.X : Polynomial ℤ) ^ 8 * (1 - Polynomial.X ^ 2) ^ 8)).eval 0 = -8 := by
    norm_num [Polynomial.derivative_mul, Polynomial.derivative_pow]
  rw [he] at hd
  simp only [zero_add, Nat.cast_zero, mul_one] at hd
  exact hd.symm

/-! ### The variable `q = e^(2πiz)` -/

/-- `q(z) = e^(2πiz)`. -/
def qq (z : ℂ) : ℂ := cexp (2 * π * I * z)

theorem qParam_one (z : ℂ) : Function.Periodic.qParam 1 z = qq z := by
  unfold Function.Periodic.qParam qq
  rw [Complex.ofReal_one, div_one]

theorem norm_qq (z : ℂ) : ‖qq z‖ = Real.exp (-2 * π * z.im) := by
  rw [← qParam_one, Function.Periodic.norm_qParam, div_one]

theorem qq_ne_zero (z : ℂ) : qq z ≠ 0 := Complex.exp_ne_zero _

theorem exists_qq_eq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : ∃ z : ℂ, 0 < z.im ∧ qq z = q :=
  ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0, by
      rw [← qParam_one]
      exact Function.Periodic.qParam_right_inv one_ne_zero hq0⟩

theorem exp_neg_two_le : Real.exp (-2) ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [h2]
    nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

/-- Far up, `q` is small. -/
theorem norm_qq_le {z : ℂ} (hz : 1 / 2 ≤ z.im) : ‖qq z‖ ≤ 1 / 4 := by
  rw [norm_qq]
  refine (Real.exp_le_exp.mpr ?_).trans exp_neg_two_le
  nlinarith [Real.pi_gt_three]

theorem norm_qq_lt_one {z : ℂ} (hz : 0 < z.im) : ‖qq z‖ < 1 := by
  rw [norm_qq, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-! ### EP1 and EP3: the eighth power of `η` -/

/-- `h = η⁸`. -/
def etaEight (z : ℂ) : ℂ := ModularForm.eta z ^ 8

theorem eta_eq (z : ℂ) :
    ModularForm.eta z =
      Function.Periodic.qParam 24 z * eulerProd (Function.Periodic.qParam 1 z) := rfl

theorem qParam24_pow (z : ℂ) :
    Function.Periodic.qParam 24 z ^ 8 * Function.Periodic.qParam 24 (2 * z) ^ 8 = qq z := by
  unfold Function.Periodic.qParam qq
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **EP1.** `η(z)⁸ η(2z)⁸ = etaF (e^(2πiz))`. -/
theorem etaEight_mul_eq (z : ℂ) : etaEight z * etaEight (2 * z) = etaF (qq z) := by
  have h2 : Function.Periodic.qParam 1 (2 * z) = qq z ^ 2 := by
    unfold Function.Periodic.qParam qq
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h24 := qParam24_pow z
  unfold etaEight etaF
  rw [eta_eq, eta_eq, h2, qParam_one, mul_pow, mul_pow]
  linear_combination (eulerProd (qq z) ^ 8 * eulerProd (qq z ^ 2) ^ 8) * h24

theorem eta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (2 * π * I / 24) * ModularForm.eta z := by
  have h1 : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
    rw [qParam_one, qParam_one]
    unfold qq
    have he : 2 * (π : ℂ) * I * (z + 1) = 2 * π * I * z + 2 * π * I := by ring
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Function.Periodic.qParam 24 (z + 1) =
      cexp (2 * π * I / 24) * Function.Periodic.qParam 24 z := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eta_eq, eta_eq, h1, h2]
  ring

/-- **EP3.** `η(z + 1)⁸ = e^(2πi/3) η(z)⁸`. -/
theorem etaEight_add_one (z : ℂ) : etaEight (z + 1) = cexp (2 * π * I / 3) * etaEight z := by
  unfold etaEight
  rw [eta_add_one, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The cube of `e^(2πi/3)` is `1`. -/
theorem omega_cube : cexp (2 * π * I / 3) ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  have he : ((3 : ℕ) : ℂ) * (2 * π * I / 3) = 2 * π * I := by
    push_cast
    ring
  rw [he, Complex.exp_two_pi_mul_I]

theorem csqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
  have he : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by
    push_cast
    ring
  rw [he, Complex.exp_log hz]

theorem ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at hz

/-- **EP3.** `η(-1/z)⁸ = z⁴ η(z)⁸` on the upper half plane. -/
theorem etaEight_S {z : ℂ} (hz : 0 < z.im) : etaEight (-1 / z) = z ^ 4 * etaEight z := by
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have hI : Complex.sqrt I ^ 8 = 1 := by
    have h8 : Complex.sqrt I ^ 8 = (Complex.sqrt I ^ 2) ^ 4 := by ring
    rw [h8, csqrt_sq I_ne_zero, I_pow_four]
  have hzz : Complex.sqrt z ^ 8 = z ^ 4 := by
    have h8 : Complex.sqrt z ^ 8 = (Complex.sqrt z ^ 2) ^ 4 := by ring
    rw [h8, csqrt_sq hz0]
  unfold etaEight
  rw [h, mul_pow, mul_pow, inv_pow, hI, hzz, inv_one, one_mul]

/-- **EP3.** `(η⁸)³` is the discriminant. -/
theorem etaEight_cube (z : UpperHalfPlane) :
    etaEight (z : ℂ) ^ 3 = ModularForm.discriminant z := by
  unfold etaEight
  rw [← pow_mul]
  rfl

theorem differentiableAt_etaEight {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ etaEight z :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8

theorem etaEight_ne_zero {z : ℂ} (hz : 0 < z.im) : etaEight z ≠ 0 :=
  pow_ne_zero 8 (ModularForm.eta_ne_zero hz)

/-- Far up, `‖η(z)⁸‖⁶` is at least `e^(-4π Im z) / 2^48`. -/
theorem exp_le_norm_etaEight_pow_six {z : ℂ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-4 * π * z.im) ≤ 2 ^ 48 * ‖etaEight z‖ ^ 6 := by
  have hP := half_le_norm_eulerProd (norm_qq_le hz)
  have hn : ‖etaEight z‖ =
      Real.exp (-2 * π * z.im / 24) ^ 8 * ‖eulerProd (qq z)‖ ^ 8 := by
    unfold etaEight
    rw [eta_eq, qParam_one, norm_pow, norm_mul, Function.Periodic.norm_qParam, mul_pow]
  have he : ((8 * 6 : ℕ) : ℝ) * (-2 * π * z.im / 24) = -4 * π * z.im := by
    push_cast
    ring
  rw [hn, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, he]
  have hP48 : (1 / 2 : ℝ) ^ (8 * 6) ≤ ‖eulerProd (qq z)‖ ^ (8 * 6) :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h1 : (1 : ℝ) ≤ 2 ^ 48 * ‖eulerProd (qq z)‖ ^ (8 * 6) := by
    calc (1 : ℝ) = 2 ^ 48 * (1 / 2) ^ (8 * 6) := by norm_num
      _ ≤ 2 ^ 48 * ‖eulerProd (qq z)‖ ^ (8 * 6) :=
          mul_le_mul_of_nonneg_left hP48 (by positivity)
  have hpos := Real.exp_pos (-4 * π * z.im)
  calc Real.exp (-4 * π * z.im) = Real.exp (-4 * π * z.im) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-4 * π * z.im) * (2 ^ 48 * ‖eulerProd (qq z)‖ ^ (8 * 6)) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = 2 ^ 48 * (Real.exp (-4 * π * z.im) * ‖eulerProd (qq z)‖ ^ (8 * 6)) := by ring

end

end Aperanton.EtaProductEight
