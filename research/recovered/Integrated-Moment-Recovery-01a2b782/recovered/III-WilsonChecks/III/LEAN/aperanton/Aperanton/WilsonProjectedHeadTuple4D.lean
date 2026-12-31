import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tuple onset for the two projected Wilson heads

The density and the common event can be absorbed into the measure. The
one-site input is an integrated stretched exponential, with the power of
the coupling divided out as in the companion proof. No independent-site
assumption is used. The Wilson current and projection estimates themselves
are paper inputs.
-/

namespace Aperanton.WilsonProjectedHeadTuple4D

open MeasureTheory

private theorem exp_mean_le {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    Real.exp ((∑ i, u i) / n) ≤ (∑ i, Real.exp (u i)) / n := by
  let v := (∑ i, u i) / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : (n : ℝ) * v = ∑ i, u i := mul_div_cancel₀ _ hn'.ne'
  have h (i : Fin n) : (u i - v + 1) * Real.exp v ≤ Real.exp (u i) := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u i - v)) (Real.exp_pos v).le
    rwa [← Real.exp_add, sub_add_cancel] at h1
  apply (le_div_iff₀ hn').2
  calc
    Real.exp v * n = ∑ i, (u i - v + 1) * Real.exp v := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ h i

/-- The coupling threshold is exactly β ≥ n^(a/d). The exponential rate
    stays fixed as the tuple length changes. -/
theorem projected_tuple {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 0 < n) (U : Fin n → Ω → ℝ)
    {K β t a d p q b : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hb : b * d = a) (hβ : (n : ℝ) ^ b ≤ β)
    (hp : a * p = 1) (hpq : Real.HolderConjugate p q)
    (hu : ∀ i x, 0 ≤ U i x)
    (hI : ∀ i, Integrable (fun x ↦ Real.exp (U i x)) μ)
    (hK : ∀ i, ∫ x, Real.exp (U i x) ∂μ ≤ K)
    (hS : Integrable (fun x ↦ Real.exp (∑ i, t * β ^ (-d) * (U i x) ^ a)) μ) :
    (∫ x, Real.exp (∑ i, t * β ^ (-d) * (U i x) ^ a) ∂μ) ≤
      Real.exp (n * t ^ q / q) * K := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hβ' : β ^ (-d) ≤ ((n : ℝ) ^ a)⁻¹ := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn' b) hβ (neg_nonpos.mpr hd)
    rwa [← Real.rpow_mul hn'.le, mul_neg, hb, Real.rpow_neg hn'.le] at h
  have small (i : Fin n) (x : Ω) :
      t * β ^ (-d) * (U i x) ^ a ≤ t ^ q / q + U i x / n := by
    have hu' := hu i x
    have h := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (div_nonneg hu' hn'.le) a) ht hpq
    rw [← Real.rpow_mul (div_nonneg hu' hn'.le), hp, Real.rpow_one] at h
    calc
      _ ≤ t * ((n : ℝ) ^ a)⁻¹ * (U i x) ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' ht) (Real.rpow_nonneg hu' a)
      _ = (U i x / n) ^ a * t := by rw [Real.div_rpow hu' hn'.le, div_eq_mul_inv]; ring
      _ ≤ _ := h.trans (by
        have hp1 := (Real.holderConjugate_iff.mp hpq).1.le
        linarith only [div_le_self (div_nonneg hu' hn'.le) hp1])
  let c := Real.exp (n * t ^ q / q)
  have hsum : Integrable (fun x ↦ ∑ i, Real.exp (U i x)) μ :=
    integrable_finsetSum _ fun i _ ↦ hI i
  refine (integral_mono hS ((hsum.div_const (n : ℝ)).const_mul c) ?_).trans ?_
  · intro x
    calc
      _ ≤ Real.exp (n * t ^ q / q + (∑ i, U i x) / n) := by
        apply Real.exp_le_exp.mpr
        refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ small i x).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ c * ((∑ i, Real.exp (U i x)) / n) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (exp_mean_le hn (fun i ↦ U i x)) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_div, integral_finsetSum _ (fun i _ ↦ hI i)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply (div_le_iff₀ hn').2
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hK i).trans_eq ?_
    simp [mul_comm]


/-- The 17/10 marginal at the 5/6 square-root scale. -/
theorem onset_fifty_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 0 < n) (U : Fin n → Ω → ℝ)
    {K β t : ℝ} (ht : 0 ≤ t) (hβ : (n : ℝ) ^ (51 : ℕ) ≤ β)
    (hu : ∀ i x, 0 ≤ U i x)
    (hI : ∀ i, Integrable (fun x ↦ Real.exp (U i x)) μ)
    (hK : ∀ i, ∫ x, Real.exp (U i x) ∂μ ≤ K)
    (hS : Integrable (fun x ↦ Real.exp
      (∑ i, t * β ^ (-(1/60 : ℝ)) * (U i x) ^ (17/20 : ℝ))) μ) :
    (∫ x, Real.exp (∑ i, t * β ^ (-(1/60 : ℝ)) * (U i x) ^ (17/20 : ℝ)) ∂μ) ≤
      Real.exp (n * t ^ (20/3 : ℝ) / (20/3)) * K := by
  exact projected_tuple μ hn U (p := 20/17) (b := (↑(51 : ℕ) : ℝ)) ht (by norm_num)
    (by norm_num) (by rw [Real.rpow_natCast]; exact hβ) (by norm_num)
    (by rw [Real.holderConjugate_iff]; norm_num) hu hI hK hS

/-- The improved 47/25 marginal at the 17/20 square-root scale. -/
theorem onset_endpoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 0 < n) (U : Fin n → Ω → ℝ)
    {K β t : ℝ} (ht : 0 ≤ t) (hβ : (n : ℝ) ^ (94/9 : ℝ) ≤ β)
    (hu : ∀ i x, 0 ≤ U i x)
    (hI : ∀ i, Integrable (fun x ↦ Real.exp (U i x)) μ)
    (hK : ∀ i, ∫ x, Real.exp (U i x) ∂μ ≤ K)
    (hS : Integrable (fun x ↦ Real.exp
      (∑ i, t * β ^ (-(9/100 : ℝ)) * (U i x) ^ (47/50 : ℝ))) μ) :
    (∫ x, Real.exp (∑ i, t * β ^ (-(9/100 : ℝ)) * (U i x) ^ (47/50 : ℝ)) ∂μ) ≤
      Real.exp (n * t ^ (50/3 : ℝ) / (50/3)) * K := by
  exact projected_tuple μ hn U (p := 50/47) ht (by norm_num)
    (by norm_num) hβ (by norm_num) (by rw [Real.holderConjugate_iff]; norm_num)
    hu hI hK hS

open Filter Topology in
/-- Closing the alternating component of the difference of two curvature
    correlators. The two contrasts come from polarizing the repeated rows.
    The cyclic sum comes from the vanishing four-form coefficient. -/
theorem curvature_of_two_contrasts (x y z : ℕ → ℂ)
    (hcyc : ∀ᶠ m in atTop, x m + y m + z m = 0)
    (hxy : Tendsto (fun m ↦ x m - y m) atTop (𝓝 0))
    (hxz : Tendsto (fun m ↦ x m - z m) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hh := ((hxy.add hxz).div_const (3 : ℂ))
  rw [zero_add, zero_div] at hh
  refine hh.congr' (hcyc.mono ?_)
  intro m hm
  rw [div_eq_iff (by norm_num : (3 : ℂ) ≠ 0)]
  calc
    _ = x m * 3 - (x m + y m + z m) := by ring
    _ = _ := by rw [hm, sub_zero]

/-- The sign-adjusted reflected polynomials on the negative ray.
    The parameter c is the signed contact divided by the coupling. -/
def cutPoly (w c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => w - c
  | i + 2 => (w - (2 * ((i : ℝ) + 1) + 1) * c) * cutPoly w c (i + 1) -
      (((i : ℝ) + 1) * c) ^ 2 * cutPoly w c i

private theorem cut_step {w a b x y : ℝ} (hw : 0 ≤ w)
    (ha : a ≤ w / 4) (hb : |b| ≤ w / 8) (hx : 0 ≤ x) (hy : w / 2 * x ≤ y) :
    w / 2 * y ≤ (w - a) * y - b ^ 2 * x := by
  have hy0 := (mul_nonneg (div_nonneg hw (by norm_num : (0 : ℝ) ≤ 2)) hx).trans hy
  have hb2 : b ^ 2 ≤ (w / 8) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  nlinarith only [mul_le_mul_of_nonneg_right ha hy0, mul_le_mul_of_nonneg_right hb2 hx,
    mul_le_mul_of_nonneg_left hy hw, mul_nonneg (sq_nonneg w) hx]

/-- The lower bound for the contact polynomial in (16b) at any order.
    Undoing the sign at odd orders gives a negative upper bound. -/
theorem cutPoly_lower {w c : ℝ} {k : ℕ} (hw : 0 ≤ w)
    (h : 8 * (k : ℝ) * |c| ≤ w) :
    (w / 2) ^ k ≤ cutPoly w c k := by
  have hw2 : 0 ≤ w / 2 := div_nonneg hw (by norm_num : (0 : ℝ) ≤ 2)
  have aux (i : ℕ) (hi : i + 1 ≤ k) :
      (w / 2) ^ i ≤ cutPoly w c i ∧
      w / 2 * cutPoly w c i ≤ cutPoly w c (i + 1) := by
    induction i with
    | zero =>
      have hi' : (1 : ℝ) ≤ k := by exact_mod_cast hi
      simp only [pow_zero, cutPoly, mul_one]
      exact ⟨le_rfl, by nlinarith [le_abs_self c, abs_nonneg c]⟩
    | succ i ih =>
      obtain ⟨hx, hy⟩ := ih (by omega)
      have hk : (i : ℝ) + 1 + 1 ≤ k := by exact_mod_cast hi
      have h1 : (2 * ((i : ℝ) + 1) + 1) * c ≤ w / 4 := by
        have hc := mul_le_mul_of_nonneg_left (le_abs_self c)
          (show 0 ≤ 2 * ((i : ℝ) + 1) + 1 by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hk (abs_nonneg c), abs_nonneg c]
      have h2 : |((i : ℝ) + 1) * c| ≤ w / 8 := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hk (abs_nonneg c), abs_nonneg c]
      constructor
      · rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hx hw2).trans hy
      · rw [cutPoly]
        exact cut_step hw h1 h2 ((pow_nonneg hw2 _).trans hx) hy
  cases k with
  | zero => simp [cutPoly]
  | succ k =>
    obtain ⟨hx, hy⟩ := aux k le_rfl
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hx hw2).trans hy


private theorem taylor (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : x / (n.succ : ℝ) ≤ 1 / 2) :
    Real.exp x ≤ (∑ k ∈ Finset.range n, x ^ k / k.factorial) +
      x ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := n) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
    exact hn)
  rw [Complex.norm_real, Real.norm_of_nonneg hx] at h
  have h' : |Real.exp x - (∑ k ∈ Finset.range n, x ^ k / k.factorial)| ≤
      x ^ n / n.factorial * 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact h
  linarith only [(abs_le.mp h').2]

/-- For a bounded nonnegative Wilson score, the exponential estimate needs
    only the moments through a cutoff N with 2U ≤ N+1. The remainder uses
    the last moment again. This applies also to a restricted measure. -/
theorem exp_of_finite_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → ℝ) (N : ℕ) (hu : ∀ x, 0 ≤ U x)
    (hb : ∀ x, U x / (N.succ : ℝ) ≤ 1 / 2)
    (he : Integrable (fun x ↦ Real.exp (U x)) μ)
    (hi : ∀ k ≤ N, Integrable (fun x ↦ U x ^ k) μ)
    (hm : ∀ k ≤ N, (∫ x, U x ^ k ∂μ) ≤ ((k : ℝ) / (2 * Real.exp 1)) ^ k) :
    (∫ x, Real.exp (U x) ∂μ) ≤ 2 := by
  let f (k : ℕ) (x : Ω) := U x ^ k / (k.factorial : ℝ)
  have hf (k : ℕ) (hk : k ≤ N) : Integrable (f k) μ :=
    (hi k hk).div_const _
  have cost (k : ℕ) (hk : k ≤ N) : (∫ x, f k x ∂μ) ≤ (1 / 2 : ℝ) ^ k := by
    unfold f
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (hm k hk) (by positivity : 0 ≤ (k.factorial : ℝ))).trans ?_
    have h := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    rw [← mul_one (k : ℝ), Real.exp_nat_mul, mul_one] at h
    rw [div_pow, mul_pow, div_pow, one_pow]
    have hp : 0 < Real.exp 1 ^ k := by positivity
    have hk' : 0 < (k.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hk'] at h
    field_simp
    nlinarith only [h]
  have hfs (k : ℕ) (hk : k ∈ Finset.range N) := hf k (Finset.mem_range.mp hk).le
  have major := (integrable_finsetSum _ hfs).add ((hf N le_rfl).mul_const (2 : ℝ))
  refine (integral_mono he major (fun x ↦ taylor (U x) (hu x) N (hb x))).trans ?_
  change (∫ x, (∑ k ∈ Finset.range N, f k x) + f N x * 2 ∂μ) ≤ 2
  rw [integral_add (integrable_finsetSum _ hfs) ((hf N le_rfl).mul_const (2 : ℝ)),
    integral_finsetSum _ hfs, integral_mul_const]
  refine (add_le_add (Finset.sum_le_sum (fun k hk ↦ cost k (Finset.mem_range.mp hk).le))
    (mul_le_mul_of_nonneg_right (cost N le_rfl) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  suffices ∀ j : ℕ, (∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ k) +
      (1 / 2 : ℝ) ^ j * 2 = 2 from this N
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, pow_succ]; linarith


/-- Successive signed differences in the normal direction in §6 of the
    ordinary cell note. The successor can be a periodic translation. -/
noncomputable def normalRemainder {ι : Type*} (next : ι → ι) (w : ι → ℝ) : ℕ → ι → ℝ
  | 0 => w
  | j + 1 => fun i ↦ (normalRemainder next w j i - normalRemainder next w j (next i)) / 2

noncomputable def pairedWeights {ι : Type*} (next : ι → ι) (w : ι → ℝ) (j : ℕ) (i : ι) : ℝ :=
  ∑ k ∈ Finset.range j, normalRemainder next w k i

/-- Coordinatewise splitting of a one-sided electric average. Apply with
    j = 6 to the terminal kernel or to its magnetic time difference.
    The final term vanishes when the two transports coincide. -/
theorem paired_split {ι : Type*} (s : Finset ι) (next : ι → ι)
    (w lower upper : ι → ℝ) (j : ℕ) :
    ∑ i ∈ s, w i * lower i =
      (∑ i ∈ s, (pairedWeights next w j i * lower i +
        pairedWeights next w j (next i) * upper i) / 2) +
      (∑ i ∈ s, normalRemainder next w j i * lower i) +
      ∑ i ∈ s, pairedWeights next w j (next i) * (lower i - upper i) / 2 := by
  have h (i : ι) : ∀ k : ℕ, (pairedWeights next w k i +
      pairedWeights next w k (next i)) / 2 + normalRemainder next w k i = w i := by
    intro k
    induction k with
    | zero => simp [pairedWeights, normalRemainder]
    | succ k ih =>
      unfold pairedWeights at *
      rw [Finset.sum_range_succ, Finset.sum_range_succ, normalRemainder]
      linarith only [ih]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linarith only [congrArg (fun z : ℝ ↦ z * lower i) (h i j)]

/-- Joint square prices for the two vector norms give a product price
    with the same base. The normalization can be split as sqrt β times
    r² on the electric leg and sqrt β times r³ on the differentiated leg. -/
theorem joint_product {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (a b y : Fin n → Ω → ℝ) {K : ℝ}
    (h : ∀ i x, |y i x| ≤ a i x * b i x)
    (ha : Integrable (fun x ↦ Real.exp (∑ i, (a i x)^2)) μ)
    (hb : Integrable (fun x ↦ Real.exp (∑ i, (b i x)^2)) μ)
    (hy : Integrable (fun x ↦ Real.exp (∑ i, |y i x|)) μ)
    (ha' : (∫ x, Real.exp (∑ i, (a i x)^2) ∂μ) ≤ K)
    (hb' : (∫ x, Real.exp (∑ i, (b i x)^2) ∂μ) ≤ K) :
    (∫ x, Real.exp (∑ i, |y i x|) ∂μ) ≤ K := by
  have mid (u v z : ℝ) (hz : 2 * z ≤ u + v) :
      Real.exp z ≤ (Real.exp u + Real.exp v) / 2 := by
    have est (r : ℝ) : (r - z + 1) * Real.exp z ≤ Real.exp r := by
      have p := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r - z)) (Real.exp_pos z).le
      rwa [← Real.exp_add, sub_add_cancel] at p
    linarith only [est u, est v, mul_le_mul_of_nonneg_right hz (Real.exp_pos z).le]
  refine (integral_mono hy ((ha.add hb).div_const (2 : ℝ)) ?_).trans ?_
  · intro x
    apply mid
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith only [h i x, sq_nonneg (a i x - b i x)]
  · change (∫ x, (Real.exp (∑ i, (a i x)^2) + Real.exp (∑ i, (b i x)^2)) / 2 ∂μ) ≤ K
    rw [integral_div, integral_add ha hb]
    linarith only [ha', hb']


/-- Two successive Wilson integrations by parts at a face. Here h is
    the half-trace, λ = 4β, bf is the outer average dotted into the
    sharp face, nf is the first nonlinear term, bn the second one and
    bb the product on disjoint shells. The two integral identities are
    inputs. This checks the sign, scalar equations and absorption in (15k). -/
theorem weighted_cell {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h bf nf bn bb : Ω → ℝ) (g dg k dk : ℝ → ℝ) (lam c : ℝ)
    (hg : ∀ x, (1 - h x ^ 2) * (g (h x) + dg (h x) / lam) -
      3 * h x * g (h x) / lam = h x - c)
    (hk : ∀ x, k (h x) + dk (h x) / lam = g (h x))
    (ho : (∫ x, ((1 - h x ^ 2) * g (h x) -
      (3 * h x * g (h x) - (1 - h x ^ 2) * dg (h x)) / lam) ∂μ) =
      ∫ x, (bf x + nf x) * g (h x) ∂μ)
    (hi : (∫ x, (bf x * k (h x) + bf x * dk (h x) / lam) ∂μ) =
      ∫ x, (bb x + bn x) * k (h x) ∂μ)
    (hbf : Integrable (fun x ↦ bf x * g (h x)) μ)
    (hnf : Integrable (fun x ↦ nf x * g (h x)) μ)
    (hs : Integrable (fun x ↦ (bb x + bn x) * k (h x)) μ) :
    (∫ x, (h x - c) ∂μ) =
      ∫ x, (k (h x) * bb x + g (h x) * nf x + k (h x) * bn x) ∂μ := by
  have move : (∫ x, bf x * g (h x) ∂μ) = ∫ x, (bb x + bn x) * k (h x) ∂μ := by
    refine Eq.trans ?_ hi
    apply integral_congr_ae
    filter_upwards with x
    rw [← hk x]
    ring
  calc
    _ = ∫ x, (bf x + nf x) * g (h x) ∂μ := by
      refine Eq.trans ?_ ho
      apply integral_congr_ae
      filter_upwards with x
      rw [← hg x]
      ring
    _ = (∫ x, bf x * g (h x) ∂μ) + ∫ x, nf x * g (h x) ∂μ := by
      simp only [add_mul]
      exact integral_add hbf hnf
    _ = _ := by
      rw [move, ← integral_add hs hnf]
      apply integral_congr_ae
      filter_upwards with x
      ring

end Aperanton.WilsonProjectedHeadTuple4D
