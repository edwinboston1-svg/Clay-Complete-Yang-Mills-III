/-
  Aperanton/SliceTimeContinuity4D.lean -- THE TWO-POINT FUNCTIONS OF THE DATUM OF THE VOLUME ARE
  CONTINUOUS AT TIME ZERO; SO ITS REAL-TIME EVOLUTION IS A UNITARY GROUP WITH NO HYPOTHESIS, AND
  A CONNECTED CORRELATION THAT VANISHES AT ONE POSITIVE TIME VANISHES AT EVERY TIME.

  Lane A7 (`OSRealTimeReconstruction`) proves `osRealTime_zero` and `osRealTime_unitary` for any
  `OSData` under ONE hypothesis: the continuity of the two-point functions at time zero.  This
  module proves that hypothesis for the datum of the volume and for the datum of its box fields,
  and reads what it gives for the connected correlations.

  What is proved.
   1. For ANY `OSData`, with `osConn D x t = S x (shift t x) - (S x u0)²`:
      `osConn_nonneg`; `osConn_sq_le` (Cauchy-Schwarz in the time:
      `osConn (s + t)² ≤ osConn (2s) · osConn (2t)`); `osConn_eq_zero_of_eq_zero` (if it vanishes
      at one positive time it vanishes at every positive time); `osConn_zero_of_eq_zero` (and,
      when the two-point function of `x` is continuous at time zero, at time zero too);
      `osConn_pos`; `osConn_pow_le` (`osConn τ ^ (n+1) ≤ osConn ((n+1) τ) · osConn 0 ^ n`);
      `osConn_ge_exp` (if `osConn 0 - K τ ≤ osConn τ` for `τ ≥ 0` and `osConn 0 > 0`, then
      `osConn 0 · exp(-(K / osConn 0) t) ≤ osConn t`); `gap_mul_osConn_le` (with a gap `Δ` and
      the same `K`, `Δ · osConn 0 ≤ K`).
   2. `vrep_transV_bounds`: the lattice images of an observable of the volume are bounded, and
      move by at most a constant times `|s - s'|` plus the spacing under the time translations,
      with ONE pair of constants on every torus `2^r M`.  `evV_mul_transV_sub_le`,
      `continuous_evV_mul_transV`.
   3. `volDatum_hcont`, `boxDatum_hcont`: lane A7's hypothesis, for every gauge carrier, every
      schedule, every `M ≠ 0` and `a_UV > 0`.  So, with no hypothesis:
      `volDatum_semigroup_tendsto`, `boxDatum_semigroup_tendsto` (the semigroup of the Euclidean
      time is strongly continuous at zero), `volDatum_realTime_unitary`,
      `boxDatum_realTime_unitary` (the real-time evolution is a unitary group).
   4. `volDatum_conn_zero_of_zero`, `volDatum_conn_pos`: for an observable `x` of positive time,
      if `ev(θx · τ_t x) = (ev x)²` at ONE time `t > 0` then `ev(θx · x) = (ev x)²`; and if
      `ev(θx · x) ≠ (ev x)²` then `(ev x)² < ev(θx · τ_t x)` at EVERY time `t ≥ 0`.
      `volDatum_conn_lipschitz`: the two-point function of `x` falls from its value at time
      zero at most at a finite rate `K`.  `volDatum_conn_ge_exp`: for every such `K`, a
      connected correlation with the value `c₀ > 0` at time zero is at least
      `c₀ exp(-(K/c₀) t)` at every time.  `volDatum_gap_mul_conn_le`: under the gap `Δ`, for
      every such `K`, `Δ c₀ ≤ K`.

  What this does to the open statement.  "A nonzero connected correlation at a positive time" is
  the same statement as "one observable `x` of positive time with `ev(θx · x) ≠ (ev x)²`": the
  Osterwalder-Schrader space of the datum is not the line of the vacuum.  That statement is NOT
  proved here; on the zero schedule it is false (`su2_volDatum_trivial_zero_schedule` and item
  4).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceBoxDatum4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.SliceTimeContinuity4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.ClayYangMillsDefs Aperanton.LastColdCoupling Aperanton.SliceGapAlongLastCold
open Aperanton.SliceGapEveryVolume Aperanton.SliceVolumeDatum4D Aperanton.SliceVolumeSpace4D
open Aperanton.SliceSpaceShift4D Aperanton.SliceBoxDatum4D Aperanton.OSRealTime

noncomputable section

/-! ## Part 1. The connected two-point function of an Osterwalder-Schrader datum -/

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The connected two-point function of the vector `x` at the Euclidean time `t`. -/
def osConn (D : OSData E) (x : E) (t : ℝ) : ℝ := D.S x (D.shift t x) - (D.S x D.u0) ^ 2

/-- The vector with its vacuum component removed. -/
def osTrunc (D : OSData E) (x : E) : E := x - (D.S x D.u0) • D.u0

lemma osConn_eq_trunc (D : OSData E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    osConn D x t = D.S (osTrunc D x) (D.shift t (osTrunc D x)) := by
  have hu0x : D.S D.u0 x = D.S x D.u0 := D.S_symm D.u0 x
  have hSu0s : D.S D.u0 (D.shift t x) = D.S x D.u0 := by
    have h1 := D.shift_symm ht D.u0 x
    rw [D.shift_u0 ht] at h1
    rw [← h1, hu0x]
  have hsy : D.shift t (osTrunc D x) = D.shift t x - (D.S x D.u0) • D.u0 := by
    show D.shift t (x - (D.S x D.u0) • D.u0) = _
    rw [map_sub, map_smul, D.shift_u0 ht]
  rw [hsy]
  show D.S x (D.shift t x) - (D.S x D.u0) ^ 2 =
    D.S (x - (D.S x D.u0) • D.u0) (D.shift t x - (D.S x D.u0) • D.u0)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hSu0s, D.S_u0]
  ring

lemma osConn_zero (D : OSData E) (x : E) : osConn D x 0 = D.S x x - (D.S x D.u0) ^ 2 := by
  unfold osConn
  rw [D.shift_zero]

lemma osConn_nonneg (D : OSData E) (x : E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ osConn D x t := by
  rw [osConn_eq_trunc D x ht]
  have ht2 : 0 ≤ t / 2 := by linarith
  have e : D.shift t (osTrunc D x) = D.shift (t / 2) (D.shift (t / 2) (osTrunc D x)) := by
    have h2 := D.shift_add ht2 ht2 (osTrunc D x)
    rwa [add_halves] at h2
  rw [e, ← D.shift_symm ht2]
  exact D.S_nonneg _

/-- **CAUCHY-SCHWARZ IN THE TIME.** -/
lemma osConn_sq_le (D : OSData E) (x : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    osConn D x (s + t) ^ 2 ≤ osConn D x (2 * s) * osConn D x (2 * t) := by
  have h2s : (0 : ℝ) ≤ 2 * s := by linarith
  have h2t : (0 : ℝ) ≤ 2 * t := by linarith
  rw [osConn_eq_trunc D x (add_nonneg hs ht), osConn_eq_trunc D x h2s, osConn_eq_trunc D x h2t]
  have e1 : D.S (osTrunc D x) (D.shift (s + t) (osTrunc D x)) =
      D.S (D.shift s (osTrunc D x)) (D.shift t (osTrunc D x)) := by
    rw [D.shift_add hs ht]
    exact (D.shift_symm hs (osTrunc D x) (D.shift t (osTrunc D x))).symm
  have e2 : D.S (osTrunc D x) (D.shift (2 * s) (osTrunc D x)) =
      D.S (D.shift s (osTrunc D x)) (D.shift s (osTrunc D x)) := by
    rw [two_mul, D.shift_add hs hs]
    exact (D.shift_symm hs (osTrunc D x) (D.shift s (osTrunc D x))).symm
  have e3 : D.S (osTrunc D x) (D.shift (2 * t) (osTrunc D x)) =
      D.S (D.shift t (osTrunc D x)) (D.shift t (osTrunc D x)) := by
    rw [two_mul, D.shift_add ht ht]
    exact (D.shift_symm ht (osTrunc D x) (D.shift t (osTrunc D x))).symm
  rw [e1, e2, e3]
  exact os_cauchy_schwarz D _ _

/-- If the connected function vanishes at `a > 0`, it vanishes from `a / 2` on. -/
lemma osConn_eq_zero_of_half (D : OSData E) (x : E) {a : ℝ} (ha : 0 < a)
    (h : osConn D x a = 0) {u : ℝ} (hu : a / 2 ≤ u) : osConn D x u = 0 := by
  have hs : 0 ≤ u - a / 2 := by linarith
  have ha2 : (0 : ℝ) ≤ a / 2 := by linarith
  have h1 := osConn_sq_le D x hs ha2
  have e1 : u - a / 2 + a / 2 = u := by ring
  have e2 : 2 * (a / 2) = a := by ring
  rw [e1, e2, h, mul_zero] at h1
  have h2 : osConn D x u ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
  exact (pow_eq_zero_iff two_ne_zero).mp h2

/-- **A CONNECTED CORRELATION THAT VANISHES AT ONE POSITIVE TIME VANISHES AT EVERY POSITIVE
TIME.** -/
theorem osConn_eq_zero_of_eq_zero (D : OSData E) (x : E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : osConn D x t₀ = 0) {t : ℝ} (ht : 0 < t) : osConn D x t = 0 := by
  have hn : ∀ n : ℕ, osConn D x (t₀ / 2 ^ n) = 0 := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hpos : 0 < t₀ / 2 ^ n := by positivity
      refine osConn_eq_zero_of_half D x hpos ih (le_of_eq ?_)
      rw [pow_succ, div_div]
  obtain ⟨n, hn2⟩ : ∃ n : ℕ, t₀ / 2 ^ n < t := by
    obtain ⟨n, hn1⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < t / t₀ by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    have h2 := mul_lt_mul_of_pos_left hn1 ht₀
    have e3 : t₀ * (t / t₀) = t := by field_simp
    have e4 : t₀ * (1 / 2 : ℝ) ^ n = t₀ / 2 ^ n := by
      rw [one_div_pow, mul_one_div]
    rw [e3, e4] at h2
    exact h2
  have hpos : 0 < t₀ / 2 ^ n := by positivity
  refine osConn_eq_zero_of_half D x hpos (hn n) ?_
  linarith

/-- **AND AT TIME ZERO TOO**, when the two-point function of `x` is continuous at time zero. -/
theorem osConn_zero_of_eq_zero (D : OSData E) (x : E)
    (hcont : Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (h : osConn D x t₀ = 0) : D.S x x = (D.S x D.u0) ^ 2 := by
  have h1 : Tendsto (fun ε : ℝ ↦ osConn D x ε) (𝓝[>] (0 : ℝ))
      (𝓝 (D.S x x - (D.S x D.u0) ^ 2)) := hcont.sub tendsto_const_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ osConn D x ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (osConn_eq_zero_of_eq_zero D x ht₀ h (Set.mem_Ioi.mp hε)).symm
  have h3 := tendsto_nhds_unique h1 h2
  linarith

/-- **A CONNECTED CORRELATION THAT IS NOT ZERO AT TIME ZERO IS POSITIVE AT EVERY TIME.** -/
theorem osConn_pos (D : OSData E) (x : E)
    (hcont : Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    (hx : D.S x x ≠ (D.S x D.u0) ^ 2) {t : ℝ} (ht : 0 ≤ t) : 0 < osConn D x t := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0, osConn_zero]
    have hnn := osConn_nonneg D x (le_refl (0 : ℝ))
    rw [osConn_zero] at hnn
    rcases eq_or_lt_of_le hnn with he | hlt
    · exact absurd (by linarith) hx
    · exact hlt
  · rcases eq_or_lt_of_le (osConn_nonneg D x ht) with he | hlt
    · exact absurd (osConn_zero_of_eq_zero D x hcont hpos he.symm) hx
    · exact hlt

/-- A nonnegative sequence with `a (k+1)² ≤ a k · a (k+2)` has nondecreasing ratios. -/
lemma logconvex_seq {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k)
    (h : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2)) : ∀ k, a k * a 1 ≤ a (k + 1) * a 0 := by
  intro k
  induction k with
  | zero =>
    rw [zero_add, mul_comm]
  | succ k ih =>
    show a (k + 1) * a 1 ≤ a (k + 2) * a 0
    by_cases hz : a (k + 1) = 0
    · rw [hz, zero_mul]
      exact mul_nonneg (h0 _) (h0 _)
    · have hpos : 0 < a (k + 1) := lt_of_le_of_ne (h0 _) (Ne.symm hz)
      have hk : 0 < a k := by
        by_contra hk
        have hk0 : a k = 0 := le_antisymm (not_lt.mp hk) (h0 k)
        have h1 := h k
        rw [hk0, zero_mul] at h1
        have h2 : a (k + 1) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
        exact hz ((pow_eq_zero_iff two_ne_zero).mp h2)
      have h1 : a (k + 1) * a 1 * a k ≤ a (k + 2) * a 0 * a k := by
        calc a (k + 1) * a 1 * a k = a (k + 1) * (a k * a 1) := by ring
          _ ≤ a (k + 1) * (a (k + 1) * a 0) := mul_le_mul_of_nonneg_left ih hpos.le
          _ = a (k + 1) ^ 2 * a 0 := by ring
          _ ≤ a k * a (k + 2) * a 0 := mul_le_mul_of_nonneg_right (h k) (h0 0)
          _ = a (k + 2) * a 0 * a k := by ring
      exact le_of_mul_le_mul_right h1 hk

lemma logconvex_seq_pow {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k)
    (h : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2)) : ∀ n, a 1 ^ (n + 1) ≤ a (n + 1) * a 0 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := logconvex_seq h0 h (n + 1)
    calc a 1 ^ (n + 1 + 1) = a 1 ^ (n + 1) * a 1 := pow_succ _ _
      _ ≤ a (n + 1) * a 0 ^ n * a 1 := mul_le_mul_of_nonneg_right ih (h0 1)
      _ = a (n + 1) * a 1 * a 0 ^ n := by ring
      _ ≤ a (n + 1 + 1) * a 0 * a 0 ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (h0 0) n)
      _ = a (n + 1 + 1) * a 0 ^ (n + 1) := by ring

/-- **THE LOG-CONVEXITY IN THE TIME, IN POWERS.** -/
theorem osConn_pow_le (D : OSData E) (x : E) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    osConn D x τ ^ (n + 1) ≤ osConn D x (((n + 1 : ℕ) : ℝ) * τ) * osConn D x 0 ^ n := by
  have h0 : ∀ k : ℕ, 0 ≤ osConn D x ((k : ℝ) * τ) := fun k ↦
    osConn_nonneg D x (mul_nonneg (Nat.cast_nonneg k) hτ)
  have h : ∀ k : ℕ, osConn D x (((k + 1 : ℕ) : ℝ) * τ) ^ 2 ≤
      osConn D x ((k : ℝ) * τ) * osConn D x (((k + 2 : ℕ) : ℝ) * τ) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs : 0 ≤ (k : ℝ) * τ / 2 := by positivity
    have ht : 0 ≤ ((k : ℝ) + 2) * τ / 2 := by positivity
    have h1 := osConn_sq_le D x hs ht
    have e1 : (k : ℝ) * τ / 2 + ((k : ℝ) + 2) * τ / 2 = ((k + 1 : ℕ) : ℝ) * τ := by
      push_cast
      ring
    have e2 : 2 * ((k : ℝ) * τ / 2) = (k : ℝ) * τ := by ring
    have e3 : 2 * (((k : ℝ) + 2) * τ / 2) = ((k + 2 : ℕ) : ℝ) * τ := by
      push_cast
      ring
    rw [e1, e2, e3] at h1
    exact h1
  have key := logconvex_seq_pow (a := fun k : ℕ ↦ osConn D x ((k : ℝ) * τ)) h0 h n
  simpa using key

/-- A limit of powers. -/
lemma exp_lower_of_pow {c0 ct K t : ℝ} (hc0 : 0 < c0)
    (h : ∀ m : ℕ, K * t < c0 * ((m + 1 : ℕ) : ℝ) →
      (c0 - K * (t / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) ≤ ct * c0 ^ m) :
    c0 * Real.exp (-(K / c0) * t) ≤ ct := by
  have hlim : Tendsto (fun n : ℕ ↦ c0 * (1 + -(K / c0) * t / (n : ℝ)) ^ n) atTop
      (𝓝 (c0 * Real.exp (-(K / c0) * t))) :=
    (Real.tendsto_one_add_div_pow_exp (-(K / c0) * t)).const_mul c0
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop ⌈K / c0 * t⌉₊, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn0)
  have hlt : K / c0 * t < ((m + 1 : ℕ) : ℝ) := Nat.lt_of_ceil_lt hn
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hc0' : c0 ≠ 0 := ne_of_gt hc0
  have hm' : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmpos
  have hKt : K * t < c0 * ((m + 1 : ℕ) : ℝ) := by
    have h1 : K / c0 * t * c0 < ((m + 1 : ℕ) : ℝ) * c0 := mul_lt_mul_of_pos_right hlt hc0
    have e : K / c0 * t * c0 = K * t := by field_simp
    rw [e] at h1
    linarith [mul_comm c0 ((m + 1 : ℕ) : ℝ)]
  have h1 := h m hKt
  have e2 : c0 * (1 + -(K / c0) * t / ((m + 1 : ℕ) : ℝ)) =
      c0 - K * (t / ((m + 1 : ℕ) : ℝ)) := by
    field_simp
    ring
  have e3 : ∀ A : ℝ, c0 * A ^ (m + 1) * c0 ^ m = (c0 * A) ^ (m + 1) := fun A ↦ by ring
  have h4 : c0 * (1 + -(K / c0) * t / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * c0 ^ m ≤ ct * c0 ^ m := by
    rw [e3, e2]
    exact h1
  exact le_of_mul_le_mul_right h4 (pow_pos hc0 m)

/-- **THE LOWER BOUND.**  If the connected function is positive at time zero and falls at most
linearly from there, it is at least an exponential at every time. -/
theorem osConn_ge_exp (D : OSData E) (x : E) {K : ℝ} (hc0 : 0 < osConn D x 0)
    (hlip : ∀ τ : ℝ, 0 ≤ τ → osConn D x 0 - K * τ ≤ osConn D x τ) {t : ℝ} (ht : 0 ≤ t) :
    osConn D x 0 * Real.exp (-(K / osConn D x 0) * t) ≤ osConn D x t := by
  refine exp_lower_of_pow hc0 fun m hKt ↦ ?_
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hτ : 0 ≤ t / ((m + 1 : ℕ) : ℝ) := div_nonneg ht hmpos.le
  have h1 := osConn_pow_le D x hτ m
  have e : ((m + 1 : ℕ) : ℝ) * (t / ((m + 1 : ℕ) : ℝ)) = t := by
    field_simp
  rw [e] at h1
  have h2 := hlip _ hτ
  have hb : 0 ≤ osConn D x 0 - K * (t / ((m + 1 : ℕ) : ℝ)) := by
    have e5 : K * (t / ((m + 1 : ℕ) : ℝ)) = K * t / ((m + 1 : ℕ) : ℝ) := by ring
    rw [e5, sub_nonneg, div_le_iff₀ hmpos]
    exact hKt.le
  exact (pow_le_pow_left₀ hb h2 (m + 1)).trans h1

/-- Under a gap, the connected function is at most its value at time zero times the
exponential of the gap. -/
lemma osConn_le_of_gap (D : OSData E) {Δ : ℝ} (hgap : OSHasMassGap D Δ) (x : E) {t : ℝ}
    (ht : 0 ≤ t) : osConn D x t ≤ osConn D x 0 * Real.exp (-Δ * t) := by
  have hup := os_conn_bound_of_gap D hgap x ht
  have e0 : D.S x x - (D.S x D.u0) ^ 2 = osConn D x 0 := (osConn_zero D x).symm
  have h := le_trans (le_abs_self _) hup
  rw [e0] at h
  exact h

/-- **UNDER A GAP, THE VALUE AT TIME ZERO IS BOUNDED BY THE RATE OF THE FALL**: if the connected
function falls from its value at time zero at most at the rate `K`, then `Δ · osConn 0 ≤ K`. -/
theorem gap_mul_osConn_le (D : OSData E) {Δ : ℝ} (hgap : OSHasMassGap D Δ) (x : E) {K : ℝ}
    (hlip : ∀ τ : ℝ, 0 ≤ τ → osConn D x 0 - K * τ ≤ osConn D x τ) :
    Δ * osConn D x 0 ≤ K := by
  have hnn := osConn_nonneg D x (le_refl (0 : ℝ))
  rcases eq_or_lt_of_le hnn with hz | hc0
  · have h1 := hlip 1 zero_le_one
    have h2 := osConn_le_of_gap D hgap x (zero_le_one' ℝ)
    rw [← hz] at h1 h2 ⊢
    rw [zero_mul] at h2
    rw [mul_zero]
    linarith
  · have hlow := osConn_ge_exp D x hc0 hlip (zero_le_one' ℝ)
    have hup := osConn_le_of_gap D hgap x (zero_le_one' ℝ)
    have h1 : osConn D x 0 * Real.exp (-(K / osConn D x 0) * 1) ≤
        osConn D x 0 * Real.exp (-Δ * 1) := le_trans hlow hup
    have h2 : Real.exp (-(K / osConn D x 0) * 1) ≤ Real.exp (-Δ * 1) :=
      le_of_mul_le_mul_left h1 hc0
    have h3 := Real.exp_le_exp.mp h2
    have h4 : Δ ≤ K / osConn D x 0 := by linarith
    rwa [le_div_iff₀ hc0] at h4

end General

/-! ## Part 2. The time translations move the lattice images by the displacement -/

section VolumeTime

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ} {a_UV : ℝ}

lemma transV_X (s : ℝ) (σ : VolSym G M) :
    transV s (MvPolynomial.X σ : VObs G M) = MvPolynomial.X (σ.shift s) := by
  simp [transV]

/-- **THE UNIFORM BOUND AND THE ONE-STEP ESTIMATE IN THE VOLUME.** -/
theorem vrep_transV_bounds (ha : 0 < a_UV) (y : VObs G M) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      (∀ (s : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |rep a_UV (2 ^ r * M) m k (vproj r (transV s y)) U| ≤ B) ∧
      (∀ (s s' : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |rep a_UV (2 ^ r * M) m k (vproj r (transV s y)) U -
          rep a_UV (2 ^ r * M) m k (vproj r (transV s' y)) U| ≤
          K * (|s - s'| + spacing a_UV m)) := by
  refine MvPolynomial.induction_on (motive := fun y : VObs G M ↦ ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      (∀ (s : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |rep a_UV (2 ^ r * M) m k (vproj r (transV s y)) U| ≤ B) ∧
      (∀ (s s' : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |rep a_UV (2 ^ r * M) m k (vproj r (transV s y)) U -
          rep a_UV (2 ^ r * M) m k (vproj r (transV s' y)) U| ≤
          K * (|s - s'| + spacing a_UV m))) y ?_ ?_ ?_
  · intro a
    refine ⟨|a|, 0, abs_nonneg a, le_rfl, ?_, ?_⟩
    · intro s r m k U
      simp [transV, vproj, rep_C]
    · intro s s' r m k U
      simp [transV, vproj, rep_C]
  · rintro p q ⟨B₁, K₁, hB₁, hK₁, hb₁, hk₁⟩ ⟨B₂, K₂, hB₂, hK₂, hb₂, hk₂⟩
    refine ⟨B₁ + B₂, K₁ + K₂, add_nonneg hB₁ hB₂, add_nonneg hK₁ hK₂, ?_, ?_⟩
    · intro s r m k U
      have h1 := hb₁ s r m k U
      have h2 := hb₂ s r m k U
      simp only [map_add, Pi.add_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · intro s s' r m k U
      have h1 := hk₁ s s' r m k U
      have h2 := hk₂ s s' r m k U
      simp only [map_add, Pi.add_apply]
      rw [add_mul]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  · rintro p σ ⟨B₁, K₁, hB₁, hK₁, hb₁, hk₁⟩
    have hBσ := σ.B_nonneg
    have hg0 : 0 ≤ (2 * σ.h + a_UV) * σ.B := mul_nonneg (by linarith [σ.hh]) hBσ
    have e1 : ∀ (s : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        rep a_UV (2 ^ r * M) m k (vproj r (transV s (p * MvPolynomial.X σ))) U =
          rep a_UV (2 ^ r * M) m k (vproj r (transV s p)) U *
            genFn a_UV (2 ^ r * M) m k ((σ.shift s).at r) U := by
      intro s r m k U
      rw [map_mul, transV_X, map_mul, vproj_X, rep_mul, rep_X]
    have hG : ∀ (s : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |genFn a_UV (2 ^ r * M) m k ((σ.shift s).at r) U| ≤ (2 * σ.h + a_UV) * σ.B :=
      fun s r m k U ↦ abs_genFn_le (2 ^ r * M) m k ha ((σ.shift s).at r) U
    have hGG : ∀ (s s' : ℝ) (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |genFn a_UV (2 ^ r * M) m k ((σ.shift s).at r) U -
          genFn a_UV (2 ^ r * M) m k ((σ.shift s').at r) U| ≤
          2 * σ.B * (|s - s'| + spacing a_UV m) :=
      fun s s' r m k U ↦ abs_genFn_shift_sub_le (2 ^ r * M) m k ha (σ.at r) s s' U
    refine ⟨B₁ * ((2 * σ.h + a_UV) * σ.B),
      K₁ * ((2 * σ.h + a_UV) * σ.B) + B₁ * (2 * σ.B), mul_nonneg hB₁ hg0,
      add_nonneg (mul_nonneg hK₁ hg0) (mul_nonneg hB₁ (by positivity)), ?_, ?_⟩
    · intro s r m k U
      rw [e1, abs_mul]
      exact mul_le_mul (hb₁ s r m k U) (hG s r m k U) (abs_nonneg _) hB₁
    · intro s s' r m k U
      rw [e1, e1]
      have hΔ : 0 ≤ |s - s'| + spacing a_UV m :=
        add_nonneg (abs_nonneg _) (spacing_pos ha m).le
      have key : rep a_UV (2 ^ r * M) m k (vproj r (transV s p)) U *
            genFn a_UV (2 ^ r * M) m k ((σ.shift s).at r) U -
          rep a_UV (2 ^ r * M) m k (vproj r (transV s' p)) U *
            genFn a_UV (2 ^ r * M) m k ((σ.shift s').at r) U =
          (rep a_UV (2 ^ r * M) m k (vproj r (transV s p)) U -
            rep a_UV (2 ^ r * M) m k (vproj r (transV s' p)) U) *
            genFn a_UV (2 ^ r * M) m k ((σ.shift s).at r) U +
          rep a_UV (2 ^ r * M) m k (vproj r (transV s' p)) U *
            (genFn a_UV (2 ^ r * M) m k ((σ.shift s).at r) U -
              genFn a_UV (2 ^ r * M) m k ((σ.shift s').at r) U) := by ring
      rw [key]
      have hA := mul_le_mul (hk₁ s s' r m k U) (hG s r m k U) (abs_nonneg _)
        (mul_nonneg hK₁ hΔ)
      have hBd := mul_le_mul (hb₁ s' r m k U) (hGG s s' r m k U) (abs_nonneg _) hB₁
      rw [← abs_mul] at hA hBd
      have hsum := (abs_add_le _ _).trans (add_le_add hA hBd)
      have e : K₁ * (|s - s'| + spacing a_UV m) * ((2 * σ.h + a_UV) * σ.B) +
          B₁ * (2 * σ.B * (|s - s'| + spacing a_UV m)) =
          (K₁ * ((2 * σ.h + a_UV) * σ.B) + B₁ * (2 * σ.B)) *
            (|s - s'| + spacing a_UV m) := by ring
      rw [e] at hsum
      exact hsum

end VolumeTime

/-! ## Part 3. The continuity of the expectation in the time, and lane A7's hypothesis -/

section Continuity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- **THE EXPECTATION OF THE VOLUME MOVES BY AT MOST A CONSTANT TIMES THE TIME DISPLACEMENT.** -/
theorem evV_mul_transV_sub_le (ha : 0 < a_UV) (z y : VObs G M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s s' : ℝ,
      |evV C β M ha (z * transV s y) - evV C β M ha (z * transV s' y)| ≤ K * |s - s'| := by
  obtain ⟨Bz, hBz, hbz⟩ := vrep_bound (G := G) (M := M) ha z
  obtain ⟨By, Ky, hBy, hKy, hby, hky⟩ := vrep_transV_bounds (G := G) (M := M) ha y
  refine ⟨Bz * Ky, mul_nonneg hBz hKy, fun s s' ↦ ?_⟩
  have hr : ∀ r : ℕ, |ev C β (2 ^ r * M) ha (vproj r (z * transV s y)) -
      ev C β (2 ^ r * M) ha (vproj r (z * transV s' y))| ≤ Bz * Ky * |s - s'| := by
    intro r
    have hm : ∀ m : ℕ, |evLat C β (2 ^ r * M) ha m (vproj r (z * transV s y)) -
        evLat C β (2 ^ r * M) ha m (vproj r (z * transV s' y))| ≤
        Bz * Ky * (|s - s'| + spacing a_UV m) := by
      intro m
      refine abs_evLat_sub_le C β (2 ^ r * M) ha m _ _ fun k U ↦ ?_
      have e1 : rep a_UV (2 ^ r * M) m k (vproj r (z * transV s y)) U =
          rep a_UV (2 ^ r * M) m k (vproj r z) U *
            rep a_UV (2 ^ r * M) m k (vproj r (transV s y)) U := by
        rw [map_mul, rep_mul]
      have e2 : rep a_UV (2 ^ r * M) m k (vproj r (z * transV s' y)) U =
          rep a_UV (2 ^ r * M) m k (vproj r z) U *
            rep a_UV (2 ^ r * M) m k (vproj r (transV s' y)) U := by
        rw [map_mul, rep_mul]
      rw [e1, e2, ← mul_sub, abs_mul]
      have h := mul_le_mul (hbz r m k U) (hky s s' r m k U) (abs_nonneg _) hBz
      have e : Bz * (Ky * (|s - s'| + spacing a_UV m)) =
          Bz * Ky * (|s - s'| + spacing a_UV m) := by ring
      rw [e] at h
      exact h
    have h1 := tendsto_evLat C β (2 ^ r * M) ha (vproj r (z * transV s y))
    have h2 := tendsto_evLat C β (2 ^ r * M) ha (vproj r (z * transV s' y))
    have hL := (h1.sub h2).abs
    have hg : Tendsto (fun m : ℕ ↦ Bz * Ky * (|s - s'| + spacing a_UV m))
        ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
        (𝓝 (Bz * Ky * (|s - s'| + 0))) :=
      (((tendsto_spacing a_UV).mono_left hyperfilter_le_atTop).const_add |s - s'|).const_mul
        (Bz * Ky)
    have hfin := le_of_tendsto_of_tendsto' hL hg hm
    rwa [add_zero] at hfin
  have hV1 := tendsto_evVseq C β M ha (z * transV s y)
  have hV2 := tendsto_evVseq C β M ha (z * transV s' y)
  exact le_of_tendsto' (hV1.sub hV2).abs hr

/-- **THE EXPECTATION OF THE VOLUME IS CONTINUOUS IN THE TIME.** -/
theorem continuous_evV_mul_transV (ha : 0 < a_UV) (z y : VObs G M) :
    Continuous fun s : ℝ ↦ evV C β M ha (z * transV s y) := by
  obtain ⟨K, hK, hk⟩ := evV_mul_transV_sub_le C β M ha z y
  rw [continuous_iff_continuousAt]
  intro s₀
  have hc : Continuous fun s : ℝ ↦ K * |s - s₀| :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have hg : Tendsto (fun s : ℝ ↦ K * |s - s₀|) (𝓝 s₀) (𝓝 0) := by
    have h := hc.tendsto s₀
    simpa using h
  show Tendsto (fun s : ℝ ↦ evV C β M ha (z * transV s y)) (𝓝 s₀)
    (𝓝 (evV C β M ha (z * transV s₀ y)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun s ↦ dist_nonneg) (fun s ↦ ?_) hg
  rw [Real.dist_eq]
  exact hk s s₀

/-- The connected function of the datum of the volume, in its own words. -/
lemma osConn_volDatum (ha : 0 < a_UV) {x : VObs G M} (hx : x ∈ posV G M) {t : ℝ} (ht : 0 ≤ t) :
    osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ t =
      evV C β M ha (reflV x * transV t x) - (evV C β M ha x) ^ 2 := by
  unfold osConn
  have e1 : (volDatum C β M ha).toOSData.S ⟨x, hx⟩
      ((volDatum C β M ha).toOSData.shift t ⟨x, hx⟩) = evV C β M ha (reflV x * transV t x) := by
    show (volDatum C β M ha).rpForm ⟨x, hx⟩ ((volDatum C β M ha).posShift t ⟨x, hx⟩) = _
    rw [TimeAxisDatum.rpForm_apply, (volDatum C β M ha).posShift_coe ht]
    rfl
  have e2 : (volDatum C β M ha).toOSData.S ⟨x, hx⟩ (volDatum C β M ha).toOSData.u0 =
      evV C β M ha x := by
    show (volDatum C β M ha).rpForm ⟨x, hx⟩ 1 = _
    rw [TimeAxisDatum.rpForm_apply]
    show evV C β M ha (reflV x * 1) = evV C β M ha x
    rw [mul_one]
    exact evV_refl C β M ha x
  rw [e1, e2]

/-- **LANE A7'S HYPOTHESIS FOR THE DATUM OF THE VOLUME**: its two-point functions are continuous
at time zero. -/
theorem volDatum_hcont' (ha : 0 < a_UV) (xv : VObs G M) (hxv : xv ∈ posV G M) :
    Tendsto (fun ε : ℝ ↦ (volDatum C β M ha).toOSData.S ⟨xv, hxv⟩
        ((volDatum C β M ha).toOSData.shift ε ⟨xv, hxv⟩)) (𝓝[>] (0 : ℝ))
      (𝓝 ((volDatum C β M ha).toOSData.S ⟨xv, hxv⟩ ⟨xv, hxv⟩)) := by
  have hc := continuous_evV_mul_transV C β M ha (reflV xv) xv
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [transV_zero] at h0
  have elim : evV C β M ha (reflV xv * xv) =
      (volDatum C β M ha).toOSData.S ⟨xv, hxv⟩ ⟨xv, hxv⟩ := rfl
  rw [elim] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show evV C β M ha (reflV xv * transV ε xv) =
    (volDatum C β M ha).rpForm ⟨xv, hxv⟩ ((volDatum C β M ha).posShift ε ⟨xv, hxv⟩)
  rw [TimeAxisDatum.rpForm_apply,
    (volDatum C β M ha).posShift_coe (le_of_lt (Set.mem_Ioi.mp hε))]
  rfl

theorem volDatum_hcont (ha : 0 < a_UV) (x : (volDatum C β M ha).Pos) :
    Tendsto (fun ε : ℝ ↦ (volDatum C β M ha).toOSData.S x
        ((volDatum C β M ha).toOSData.shift ε x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((volDatum C β M ha).toOSData.S x x)) :=
  volDatum_hcont' C β M ha x.1 x.2

/-- **LANE A7'S HYPOTHESIS FOR THE DATUM OF THE BOX FIELDS.** -/
theorem boxDatum_hcont' (ha : 0 < a_UV) (xb : BObs G M) (hxb : xb ∈ posB G M) :
    Tendsto (fun ε : ℝ ↦ (boxDatum C β M ha).toOSData.S ⟨xb, hxb⟩
        ((boxDatum C β M ha).toOSData.shift ε ⟨xb, hxb⟩)) (𝓝[>] (0 : ℝ))
      (𝓝 ((boxDatum C β M ha).toOSData.S ⟨xb, hxb⟩ ⟨xb, hxb⟩)) := by
  have hc := continuous_evV_mul_transV C β M ha (reflV (boxι ha xb)) (boxι ha xb)
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [transV_zero] at h0
  have elim : evV C β M ha (reflV (boxι ha xb) * boxι ha xb) =
      (boxDatum C β M ha).toOSData.S ⟨xb, hxb⟩ ⟨xb, hxb⟩ := by
    show _ = evB C β M ha (reflB xb * xb)
    rw [evB_apply, map_mul (boxι (G := G) (M := M) ha), boxι_reflB]
  rw [elim] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show evV C β M ha (reflV (boxι ha xb) * transV ε (boxι ha xb)) =
    (boxDatum C β M ha).rpForm ⟨xb, hxb⟩ ((boxDatum C β M ha).posShift ε ⟨xb, hxb⟩)
  rw [TimeAxisDatum.rpForm_apply,
    (boxDatum C β M ha).posShift_coe (le_of_lt (Set.mem_Ioi.mp hε))]
  show _ = evB C β M ha (reflB xb * transB ε xb)
  rw [evB_apply, map_mul (boxι (G := G) (M := M) ha), boxι_reflB, boxι_transB]

theorem boxDatum_hcont (ha : 0 < a_UV) (x : (boxDatum C β M ha).Pos) :
    Tendsto (fun ε : ℝ ↦ (boxDatum C β M ha).toOSData.S x
        ((boxDatum C β M ha).toOSData.shift ε x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((boxDatum C β M ha).toOSData.S x x)) :=
  boxDatum_hcont' C β M ha x.1 x.2

/-- **THE SEMIGROUP OF THE EUCLIDEAN TIME IS STRONGLY CONTINUOUS AT ZERO** (the volume). -/
theorem volDatum_semigroup_tendsto (ha : 0 < a_UV) (ψ : OSHilbert (volDatum C β M ha).toOSData) :
    Tendsto (fun ε : ℝ ↦ osSemigroup (volDatum C β M ha).toOSData ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 ψ) :=
  tendsto_osSemigroup_zero _ (volDatum_hcont C β M ha) ψ

/-- **THE REAL-TIME EVOLUTION OF THE DATUM OF THE VOLUME IS A UNITARY GROUP**, with no
hypothesis. -/
theorem volDatum_realTime_unitary (ha : 0 < a_UV) (t : ℝ) :
    star (osRealTime (volDatum C β M ha).toOSData t) * osRealTime (volDatum C β M ha).toOSData t
        = 1 ∧
      osRealTime (volDatum C β M ha).toOSData t * star (osRealTime (volDatum C β M ha).toOSData t)
        = 1 :=
  osRealTime_unitary _ (volDatum_hcont C β M ha) t

/-- The same for the datum of the box fields. -/
theorem boxDatum_semigroup_tendsto (ha : 0 < a_UV) (ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    Tendsto (fun ε : ℝ ↦ osSemigroup (boxDatum C β M ha).toOSData ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 ψ) :=
  tendsto_osSemigroup_zero _ (boxDatum_hcont C β M ha) ψ

/-- **THE REAL-TIME EVOLUTION OF THE DATUM OF THE BOX FIELDS IS A UNITARY GROUP**, with no
hypothesis. -/
theorem boxDatum_realTime_unitary (ha : 0 < a_UV) (t : ℝ) :
    star (osRealTime (boxDatum C β M ha).toOSData t) * osRealTime (boxDatum C β M ha).toOSData t
        = 1 ∧
      osRealTime (boxDatum C β M ha).toOSData t * star (osRealTime (boxDatum C β M ha).toOSData t)
        = 1 :=
  osRealTime_unitary _ (boxDatum_hcont C β M ha) t

/-! ## Part 4. What a nonzero connected correlation is -/

/-- **IF THE CONNECTED CORRELATION OF AN OBSERVABLE OF POSITIVE TIME VANISHES AT ONE POSITIVE
TIME, IT VANISHES AT TIME ZERO.** -/
theorem volDatum_conn_zero_of_zero (ha : 0 < a_UV) {x : VObs G M} (hx : x ∈ posV G M) {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (h : evV C β M ha (reflV x * transV t₀ x) = (evV C β M ha x) ^ 2) :
    evV C β M ha (reflV x * x) = (evV C β M ha x) ^ 2 := by
  have h0 : osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ t₀ = 0 := by
    rw [osConn_volDatum C β M ha hx ht₀.le, h, sub_self]
  have h1 := osConn_zero_of_eq_zero (volDatum C β M ha).toOSData ⟨x, hx⟩
    (volDatum_hcont C β M ha ⟨x, hx⟩) ht₀ h0
  have h2 := osConn_volDatum C β M ha hx (le_refl (0 : ℝ))
  rw [osConn_zero, h1, sub_self, transV_zero] at h2
  linarith

/-- **IF IT IS NOT ZERO AT TIME ZERO, IT IS POSITIVE AT EVERY TIME.** -/
theorem volDatum_conn_pos (ha : 0 < a_UV) {x : VObs G M} (hx : x ∈ posV G M)
    (hne : evV C β M ha (reflV x * x) ≠ (evV C β M ha x) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (evV C β M ha x) ^ 2 < evV C β M ha (reflV x * transV t x) := by
  have hne' : (volDatum C β M ha).toOSData.S ⟨x, hx⟩ ⟨x, hx⟩ ≠
      ((volDatum C β M ha).toOSData.S ⟨x, hx⟩ (volDatum C β M ha).toOSData.u0) ^ 2 := by
    intro hEq
    have h2 := osConn_volDatum C β M ha hx (le_refl (0 : ℝ))
    rw [osConn_zero, hEq, sub_self, transV_zero] at h2
    exact hne (by linarith)
  have hpos := osConn_pos (volDatum C β M ha).toOSData ⟨x, hx⟩
    (volDatum_hcont C β M ha ⟨x, hx⟩) hne' ht
  rw [osConn_volDatum C β M ha hx ht] at hpos
  linarith
/-- The two-point function of an observable falls from its value at time zero at most at a
finite rate. -/
theorem volDatum_conn_lipschitz (ha : 0 < a_UV) (x : VObs G M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 ≤ τ →
      evV C β M ha (reflV x * x) - K * τ ≤ evV C β M ha (reflV x * transV τ x) := by
  obtain ⟨K, hK, hk⟩ := evV_mul_transV_sub_le C β M ha (reflV x) x
  refine ⟨K, hK, fun τ hτ ↦ ?_⟩
  have h := hk τ 0
  rw [transV_zero, sub_zero, abs_of_nonneg hτ, abs_le] at h
  linarith [h.1]

/-- The value at time zero and the rate of the fall, read on the Osterwalder-Schrader datum. -/
lemma osConn_volDatum_lip (ha : 0 < a_UV) {x : VObs G M} (hx : x ∈ posV G M) {K : ℝ}
    (hlip : ∀ τ : ℝ, 0 ≤ τ →
      evV C β M ha (reflV x * x) - K * τ ≤ evV C β M ha (reflV x * transV τ x)) :
    ∀ τ : ℝ, 0 ≤ τ → osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ 0 - K * τ ≤
      osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ τ := by
  intro τ hτ
  rw [osConn_volDatum C β M ha hx (le_refl (0 : ℝ)), transV_zero,
    osConn_volDatum C β M ha hx hτ]
  linarith [hlip τ hτ]

/-- **THE LOWER BOUND OF THE CONNECTED CORRELATION AT EVERY TIME**: if it is positive at time
zero, with the value `c₀`, and the two-point function falls at most at the rate `K`, it is at
least `c₀ exp(-(K/c₀) t)`. -/
theorem volDatum_conn_ge_exp (ha : 0 < a_UV) {x : VObs G M} (hx : x ∈ posV G M) {K : ℝ}
    (hlip : ∀ τ : ℝ, 0 ≤ τ →
      evV C β M ha (reflV x * x) - K * τ ≤ evV C β M ha (reflV x * transV τ x))
    (hc0 : 0 < evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2) *
        Real.exp (-(K / (evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2)) * t) ≤
      evV C β M ha (reflV x * transV t x) - (evV C β M ha x) ^ 2 := by
  have e0 : osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ 0 =
      evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2 := by
    rw [osConn_volDatum C β M ha hx (le_refl (0 : ℝ)), transV_zero]
  have hc0' : 0 < osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ 0 := by
    rw [e0]
    exact hc0
  have hfin := osConn_ge_exp (volDatum C β M ha).toOSData ⟨x, hx⟩ hc0'
    (osConn_volDatum_lip C β M ha hx hlip) ht
  rw [e0, osConn_volDatum C β M ha hx ht] at hfin
  exact hfin

/-- **UNDER THE GAP, THE CONNECTED CORRELATION AT TIME ZERO TIMES THE GAP IS AT MOST THE RATE OF
THE FALL OF THE TWO-POINT FUNCTION.** -/
theorem volDatum_gap_mul_conn_le (ha : 0 < a_UV) {Δ : ℝ}
    (hgap : OSHasMassGap (volDatum C β M ha).toOSData Δ) {x : VObs G M} (hx : x ∈ posV G M)
    {K : ℝ}
    (hlip : ∀ τ : ℝ, 0 ≤ τ →
      evV C β M ha (reflV x * x) - K * τ ≤ evV C β M ha (reflV x * transV τ x)) :
    Δ * (evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2) ≤ K := by
  have e0 : osConn (volDatum C β M ha).toOSData ⟨x, hx⟩ 0 =
      evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2 := by
    rw [osConn_volDatum C β M ha hx (le_refl (0 : ℝ)), transV_zero]
  have h := gap_mul_osConn_le (volDatum C β M ha).toOSData hgap ⟨x, hx⟩
    (osConn_volDatum_lip C β M ha hx hlip)
  rw [e0] at h
  exact h

end Continuity

/-- **FOR SU(2) ALONG THE LAST COLD COUPLINGS, WITH NO HYPOTHESIS**: the real-time evolution of
the datum of the volume is a unitary group. -/
theorem su2_volDatum_realTime_unitary (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) (t : ℝ) :
    star (osRealTime (volDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData t) *
        osRealTime (volDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData t = 1 ∧
      osRealTime (volDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData t *
        star (osRealTime (volDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData t) = 1 :=
  volDatum_realTime_unitary su2GaugeCarrier (lastColdSchedule M) M ha t

/-- THE CONTROL: on the zero schedule every connected correlation of an observable of positive
time vanishes at time zero too. -/
theorem su2_volDatum_conn_zero_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : VObs SU2Group M} (hx : x ∈ posV SU2Group M) :
    evV su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (reflV x * x) =
      (evV su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x) ^ 2 :=
  volDatum_conn_zero_of_zero su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha hx one_pos
    (su2_volDatum_trivial_zero_schedule M ha hx one_pos)

end

end Aperanton.SliceTimeContinuity4D

#print axioms Aperanton.SliceTimeContinuity4D.osConn_eq_zero_of_eq_zero
#print axioms Aperanton.SliceTimeContinuity4D.osConn_pos
#print axioms Aperanton.SliceTimeContinuity4D.osConn_ge_exp
#print axioms Aperanton.SliceTimeContinuity4D.gap_mul_osConn_le
#print axioms Aperanton.SliceTimeContinuity4D.vrep_transV_bounds
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_hcont
#print axioms Aperanton.SliceTimeContinuity4D.boxDatum_hcont
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_realTime_unitary
#print axioms Aperanton.SliceTimeContinuity4D.boxDatum_realTime_unitary
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_conn_zero_of_zero
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_conn_pos
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_conn_lipschitz
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_conn_ge_exp
#print axioms Aperanton.SliceTimeContinuity4D.volDatum_gap_mul_conn_le
#print axioms Aperanton.SliceTimeContinuity4D.su2_volDatum_realTime_unitary
#print axioms Aperanton.SliceTimeContinuity4D.su2_volDatum_conn_zero_zero_schedule
