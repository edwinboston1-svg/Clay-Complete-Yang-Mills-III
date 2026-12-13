/-
  Aperanton/SliceSlowFunction4D.lean -- A NONZERO CONNECTED CORRELATION OF THE DATUM OF THE
  TIME-SLICE FIELDS FROM ONE SLOW SLICE FUNCTION.

  `SliceConnectedCriterion.conn_ne_zero_iff` reads a nonzero connected correlation of the limit
  datum at the lattice as a lower bound, uniform in the rung, of a connected correlation across a
  PHYSICAL time: a statement about many transfer steps.  This module replaces it by a statement
  about ONE transfer step.

  The objects.  For a symbol `σ` (a time window and a family of slice functions `f m`, bounded
  uniformly in the rung), `pt σ` is the symbol with the same slice functions and the window `{0}`.
  In the lattice state of the rung `m` (spacing `a_m`), with `x₀ = X (pt σ)`:
    `connLat x₀ 0 m      = a_m² · Var (f m (slice))`,
    `connLat x₀ a_m m    = a_m² · Cov (f m (slice 0), f m (slice 1))`,
  so their difference is `a_m² · ½ E[(f m (slice 1) − f m (slice 0))²]`.

  What is proved, for every gauge carrier, every schedule, every base side `M ≠ 0`, `a_UV > 0`.
   0. `RPShift`: a positive semidefinite symmetric form with a discrete semigroup of symmetric
      shifts with bounded orbits.  `RPShift.contraction`: the shift contracts the form.
      `RPShift.diff_le`: the decrements `c(n) − c(n+1)` of a two-point function `c(n) = S(v, Tⁿ v)`
      are at most the first one.  `RPShift.twoPt_ge`: `c(n) ≥ c(0) − n (c(0) − c(1))`.
      `RPShift.window_bound`: the form of a sum of translates is bounded below by it.
   1. `latRP`: the lattice state of every rung, with the form `(x, y) ↦ evLat (θx · y)` on the
      observables of positive time and the translations by the lattice, is such an `RPShift`
      (`evLat_rp`: reflection positivity of the lattice state of the rung).
   2. `window_connLat_ge`: at every rung, the connected correlation at time zero of the symbol with
      a window is bounded below by the variance and the one-step decrement of its slice function.
   3. THE CRITERION, `conn_ge_of_slow`: if along the rungs the slice functions of `σ` have
        `Var ≥ v₀ > 0`   and   `½ E[(f(slice 1) − f(slice 0))²] ≤ κ · a_m · Var`,
      with `κ (c + h) ≤ 1` for the window `[c − h, c + h]`, `0 < h ≤ c`, then
        `h² v₀ (1 − κ (c + h))² ≤ conn (X σ) 0`.
      `conn_pos_of_slow`: with `κ (c + h) < 1` the limit datum then has a strictly positive
      connected correlation `conn (X σ) t` at EVERY time `t ≥ 0`.
   4. `continuous_ev_mul_transAlg`, `sliceDatum_hcont`: the two-point functions of the datum on
      the finite torus are continuous in the time (lane A7's hypothesis for `sliceDatum`).
   5. THE CONTROL, `su2_zero_schedule_not_slow`: along the zero schedule no symbol satisfies the
      two hypotheses of the criterion.
   6. `volDatum_conn_ge_of_slow`, `volDatum_conn_pos_of_slow`: the same criterion for the datum
      of the limit in the spatial volume (`SliceVolumeDatum4D.volDatum`), the two hypotheses
      asked at every volume level with one `v₀` and one `κ`.

  What is NOT proved.  No family of slice functions is proved to satisfy the two hypotheses at any
  schedule other than by the control's refutation at the zero schedule; so no nonzero connected
  correlation of any datum is proved here.  The criterion says what such a proof must deliver:
  ONE family of slice functions, bounded uniformly in the rung, whose variance stays away from
  `0` and whose mean square increment over ONE lattice step is at most a constant times the
  spacing times the variance.  The rate of the schedule, the rotations and a coherent subalgebra
  are not touched.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceConnectedCriterion
import Aperanton.SliceTimeContinuity4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.SliceSlowFunction4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.SliceConnectedCriterion Aperanton.ClayYangMillsDefs
open Aperanton.SliceTimeContinuity4D

noncomputable section

/-! ## Part 0. A positive form with a symmetric discrete shift -/

section Abstract

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A positive semidefinite symmetric form `S` with a discrete semigroup `T` of shifts that are
symmetric for `S` and have orbits bounded in `S`. -/
structure RPShift (S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : ℕ → E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y : E, S x y = S y x
  nonneg : ∀ x : E, 0 ≤ S x x
  zero : ∀ x : E, T 0 x = x
  add : ∀ (n k : ℕ) (x : E), T (n + k) x = T n (T k x)
  shift_symm : ∀ (n : ℕ) (x y : E), S (T n x) y = S x (T n y)
  bdd : ∀ x : E, ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ n : ℕ, S (T n x) (T n x) ≤ Mb

/-- The two-point function of the vector `v` along the shift. -/
def twoPt (S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : ℕ → E →ₗ[ℝ] E) (v : E) (n : ℕ) : ℝ := S v (T n v)

namespace RPShift

variable {S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {T : ℕ → E →ₗ[ℝ] E}

/-- The Cauchy-Schwarz inequality of the form. -/
theorem cs (R : RPShift S T) (x y : E) : (S x y) ^ 2 ≤ S x x * S y y := by
  have hquad : ∀ r : ℝ, 0 ≤ S x x + 2 * r * S x y + r ^ 2 * S y y := by
    intro r
    have h := R.nonneg (x + r • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    have hsym := R.symm y x
    rw [hsym] at h
    have hring : (S x) x + r * (S x) y + r * ((S x) y + r * (S y) y) =
        S x x + 2 * r * S x y + r ^ 2 * S y y := by ring
    linarith
  rcases eq_or_lt_of_le (R.nonneg y) with hy0 | hypos
  · have hxy0 : S x y = 0 := by
      by_contra hne
      have hq := hquad (-(S x x + 1) / (2 * S x y))
      rw [← hy0, mul_zero, add_zero] at hq
      have h2ne : 2 * S x y ≠ 0 := mul_ne_zero two_ne_zero hne
      have hmul : 2 * (-(S x x + 1) / (2 * S x y)) * S x y = -(S x x + 1) := by
        field_simp [h2ne]
      linarith
    rw [hxy0, ← hy0]
    norm_num
  · have hq := hquad (-(S x y / S y y))
    have hmul : 0 ≤ S y y * (S x x + 2 * (-(S x y / S y y)) * S x y +
        (-(S x y / S y y)) ^ 2 * S y y) := mul_nonneg hypos.le hq
    have hid : S y y * (S x x + 2 * (-(S x y / S y y)) * S x y +
        (-(S x y / S y y)) ^ 2 * S y y) = S x x * S y y - (S x y) ^ 2 := by
      field_simp [hypos.ne']
      ring
    linarith

theorem self_eq (R : RPShift S T) (n : ℕ) (x : E) :
    S (T n x) (T n x) = S x (T (2 * n) x) := by
  rw [R.shift_symm n x (T n x), ← R.add n n x, two_mul]

/-- The dyadic iterated Cauchy-Schwarz bound. -/
theorem dyadic (R : RPShift S T) (n : ℕ) (x : E) :
    ∀ r : ℕ, (S (T n x) (T n x)) ^ (2 ^ r) ≤
      (S x x) ^ (2 ^ r - 1) * S (T (2 ^ r * n) x) (T (2 ^ r * n) x) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep1 : (S (T (2 ^ r * n) x) (T (2 ^ r * n) x)) ^ 2 ≤
        S x x * S (T (2 ^ (r + 1) * n) x) (T (2 ^ (r + 1) * n) x) := by
      rw [R.self_eq (2 ^ r * n) x]
      have hmul : 2 * (2 ^ r * n) = 2 ^ (r + 1) * n := by
        rw [pow_succ']
        ring
      rw [hmul]
      exact R.cs x (T (2 ^ (r + 1) * n) x)
    have hnn_lhs : 0 ≤ (S (T n x) (T n x)) ^ (2 ^ r) := pow_nonneg (R.nonneg _) _
    have hsq : ((S (T n x) (T n x)) ^ (2 ^ r)) ^ 2 ≤
        ((S x x) ^ (2 ^ r - 1) * S (T (2 ^ r * n) x) (T (2 ^ r * n) x)) ^ 2 :=
      pow_le_pow_left₀ hnn_lhs ih 2
    have hpow_lhs : ((S (T n x) (T n x)) ^ (2 ^ r)) ^ 2 =
        (S (T n x) (T n x)) ^ (2 ^ (r + 1)) := by
      rw [← pow_mul, pow_succ]
    have hexp_eq : (2 ^ r - 1) + (2 ^ r - 1) + 1 = 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    calc
      (S (T n x) (T n x)) ^ (2 ^ (r + 1))
          = ((S (T n x) (T n x)) ^ (2 ^ r)) ^ 2 := hpow_lhs.symm
      _ ≤ ((S x x) ^ (2 ^ r - 1)) ^ 2 *
            (S (T (2 ^ r * n) x) (T (2 ^ r * n) x)) ^ 2 := by
          linarith [mul_pow ((S x x) ^ (2 ^ r - 1))
            (S (T (2 ^ r * n) x) (T (2 ^ r * n) x)) 2]
      _ ≤ ((S x x) ^ (2 ^ r - 1)) ^ 2 *
            (S x x * S (T (2 ^ (r + 1) * n) x) (T (2 ^ (r + 1) * n) x)) := by
          exact mul_le_mul_of_nonneg_left hstep1 (sq_nonneg _)
      _ = (S x x) ^ ((2 ^ r - 1) + (2 ^ r - 1) + 1) *
            S (T (2 ^ (r + 1) * n) x) (T (2 ^ (r + 1) * n) x) := by
          rw [sq, ← pow_add, ← mul_assoc, ← pow_succ]
      _ = (S x x) ^ (2 ^ (r + 1) - 1) *
            S (T (2 ^ (r + 1) * n) x) (T (2 ^ (r + 1) * n) x) := by
          rw [hexp_eq]

/-- **THE SHIFT CONTRACTS THE FORM.** -/
theorem contraction (R : RPShift S T) (n : ℕ) (x : E) : S (T n x) (T n x) ≤ S x x := by
  obtain ⟨Mb, hM0, hMbdd⟩ := R.bdd x
  rcases eq_or_lt_of_le (R.nonneg x) with hx0 | hxpos
  · have hd1 := R.dyadic n x 1
    simp only [pow_one, Nat.reduceSub, ← hx0, zero_mul] at hd1
    have h0 : S (T n x) (T n x) = 0 := by
      nlinarith [R.nonneg (T n x)]
    linarith
  · refine le_of_pow_two_pow_le_mul (R.nonneg _) hxpos (div_nonneg hM0 hxpos.le) fun r ↦ ?_
    have hd := R.dyadic n x r
    have hM := hMbdd (2 ^ r * n)
    have hle1 : (S (T n x) (T n x)) ^ (2 ^ r) ≤ (S x x) ^ (2 ^ r - 1) * Mb :=
      le_trans hd (mul_le_mul_of_nonneg_left hM (pow_nonneg hxpos.le _))
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow : (S x x) ^ (2 ^ r) * (Mb / S x x) = (S x x) ^ (2 ^ r - 1) * Mb := by
      have hsplit : (S x x) ^ (2 ^ r) = (S x x) ^ (2 ^ r - 1) * S x x := by
        rw [← pow_succ, Nat.sub_add_cancel h1]
      rw [hsplit]
      field_simp [hxpos.ne']
    linarith

theorem sq_step_le (R : RPShift S T) (z : E) : (S z (T 1 z)) ^ 2 ≤ (S z z) ^ 2 := by
  have h1 := R.cs z (T 1 z)
  have h2 := R.contraction 1 z
  have h3 := R.nonneg z
  calc (S z (T 1 z)) ^ 2 ≤ S z z * S (T 1 z) (T 1 z) := h1
    _ ≤ S z z * S z z := mul_le_mul_of_nonneg_left h2 h3
    _ = (S z z) ^ 2 := by ring

theorem neg_le_step (R : RPShift S T) (z : E) : 0 ≤ S z z + S z (T 1 z) := by
  have h3 := R.nonneg z
  have h4 := R.sq_step_le z
  by_contra hlt
  rw [not_le] at hlt
  have hp : (0 : ℝ) < -(S z z) - S z (T 1 z) := by linarith
  nlinarith [mul_pos hp hp, mul_nonneg h3 hp.le]

theorem step_le (R : RPShift S T) (z : E) : S z (T 1 z) ≤ S z z := by
  have h3 := R.nonneg z
  have h4 := R.sq_step_le z
  by_contra hlt
  rw [not_le] at hlt
  have hp : (0 : ℝ) < S z (T 1 z) - S z z := by linarith
  nlinarith [mul_pos hp hp, mul_nonneg h3 hp.le]

theorem twoPt_zero (R : RPShift S T) (v : E) : twoPt S T v 0 = S v v := by
  unfold twoPt
  rw [R.zero]

theorem diff_eq (R : RPShift S T) (v : E) (n : ℕ) :
    twoPt S T v n - twoPt S T v (n + 1) = S v (T n (v - T 1 v)) := by
  unfold twoPt
  rw [map_sub, map_sub, ← R.add n 1 v]

theorem diff_zero (R : RPShift S T) (v : E) :
    twoPt S T v 0 - twoPt S T v 1 = S v (v - T 1 v) := by
  unfold twoPt
  rw [R.zero, map_sub]

theorem move_one (R : RPShift S T) (v u : E) : S v (u - T 1 u) = S (v - T 1 v) u := by
  rw [map_sub, map_sub, LinearMap.sub_apply, R.shift_symm 1 v u]

theorem tele (R : RPShift S T) (v w : E) (hw : ∀ u : E, S v (u - T 1 u) = S w u) (n : ℕ) :
    ∑ j ∈ Finset.range n, S w (T j w) = S v w - S v (T n w) := by
  induction n with
  | zero => simp [R.zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← hw (T n w), map_sub, ← R.add 1 n w, add_comm 1 n]
    ring

/-- The partial sums of `j ↦ S (w, Tʲ w)` are nonnegative: each even term dominates the odd term
after it, by the contraction. -/
theorem sum_nonneg (R : RPShift S T) (w : E) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, S w (T j w) := by
  have hpair : ∀ i : ℕ, 0 ≤ S w (T (2 * i) w) + S w (T (2 * i + 1) w) := by
    intro i
    have h1 : S w (T (2 * i) w) = S (T i w) (T i w) := (R.self_eq i w).symm
    have h2 : S w (T (2 * i + 1) w) = S (T i w) (T 1 (T i w)) := by
      rw [R.shift_symm i w, ← R.add 1 i w, ← R.add i (1 + i) w]
      have e : i + (1 + i) = 2 * i + 1 := by ring
      rw [e]
    rw [h1, h2]
    exact R.neg_le_step (T i w)
  have heven : ∀ L : ℕ, 0 ≤ ∑ j ∈ Finset.range (2 * L), S w (T j w) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      have e : 2 * (L + 1) = 2 * L + 1 + 1 := by ring
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hpair L]
  rcases Nat.even_or_odd' n with ⟨L, hL | hL⟩
  · rw [hL]
    exact heven L
  · rw [hL, Finset.sum_range_succ]
    have h1 : S w (T (2 * L) w) = S (T L w) (T L w) := (R.self_eq L w).symm
    have h2 := R.nonneg (T L w)
    linarith [heven L]

/-- **THE DECREMENTS OF A TWO-POINT FUNCTION ARE AT MOST THE FIRST ONE.** -/
theorem diff_le (R : RPShift S T) (v : E) (n : ℕ) :
    twoPt S T v n - twoPt S T v (n + 1) ≤ twoPt S T v 0 - twoPt S T v 1 := by
  have hw : ∀ u : E, S v (u - T 1 u) = S (v - T 1 v) u := fun u ↦ R.move_one v u
  have ht := R.tele v (v - T 1 v) hw n
  have hs := R.sum_nonneg (v - T 1 v) n
  rw [R.diff_eq v n, R.diff_zero v]
  linarith

theorem diff_nonneg (R : RPShift S T) (v : E) : 0 ≤ twoPt S T v 0 - twoPt S T v 1 := by
  unfold twoPt
  rw [R.zero]
  linarith [R.step_le v]

/-- **A TWO-POINT FUNCTION FALLS AT MOST LINEARLY, AT THE RATE OF ITS FIRST DECREMENT.** -/
theorem twoPt_ge (R : RPShift S T) (v : E) (n : ℕ) :
    twoPt S T v 0 - n * (twoPt S T v 0 - twoPt S T v 1) ≤ twoPt S T v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := R.diff_le v n
    have e : ((n + 1 : ℕ) : ℝ) * (twoPt S T v 0 - twoPt S T v 1) =
        (n : ℝ) * (twoPt S T v 0 - twoPt S T v 1) + (twoPt S T v 0 - twoPt S T v 1) := by
      push_cast
      ring
    rw [e]
    linarith

/-- **THE FORM OF A SUM OF TRANSLATES.**  If the shifts `ν i` are at most `N` and
`c(0) − N (c(0) − c(1)) ≥ 0`, then
`(card · (c(0) − N (c(0) − c(1))))² ≤ c(0) · S (Σ T^{ν i} v, Σ T^{ν i} v)`. -/
theorem window_bound (R : RPShift S T) (v : E) {ι : Type*} (s : Finset ι) (ν : ι → ℕ) (N : ℕ)
    (hν : ∀ i ∈ s, ν i ≤ N)
    (hpos : 0 ≤ twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1)) :
    ((s.card : ℝ) * (twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1))) ^ 2 ≤
      twoPt S T v 0 * S (∑ i ∈ s, T (ν i) v) (∑ i ∈ s, T (ν i) v) := by
  have hd := R.diff_nonneg v
  have hsum : S v (∑ i ∈ s, T (ν i) v) = ∑ i ∈ s, twoPt S T v (ν i) := by
    rw [map_sum]
    rfl
  have hlow : (s.card : ℝ) * (twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1)) ≤
      ∑ i ∈ s, twoPt S T v (ν i) := by
    have h1 : ∀ i ∈ s, twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1) ≤
        twoPt S T v (ν i) := by
      intro i hi
      have h2 := R.twoPt_ge v (ν i)
      have h3 : ((ν i : ℕ) : ℝ) * (twoPt S T v 0 - twoPt S T v 1) ≤
          (N : ℝ) * (twoPt S T v 0 - twoPt S T v 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hν i hi) hd
      linarith
    have h4 := Finset.card_nsmul_le_sum s _ _ h1
    rwa [nsmul_eq_mul] at h4
  have hcs := R.cs v (∑ i ∈ s, T (ν i) v)
  have hnn : 0 ≤ (s.card : ℝ) * (twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1)) :=
    mul_nonneg (Nat.cast_nonneg _) hpos
  have hsq : ((s.card : ℝ) * (twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1))) ^ 2 ≤
      (∑ i ∈ s, twoPt S T v (ν i)) ^ 2 := pow_le_pow_left₀ hnn hlow 2
  rw [← hsum] at hsq
  calc ((s.card : ℝ) * (twoPt S T v 0 - N * (twoPt S T v 0 - twoPt S T v 1))) ^ 2
      ≤ (S v (∑ i ∈ s, T (ν i) v)) ^ 2 := hsq
    _ ≤ S v v * S (∑ i ∈ s, T (ν i) v) (∑ i ∈ s, T (ν i) v) := hcs
    _ = twoPt S T v 0 * S (∑ i ∈ s, T (ν i) v) (∑ i ∈ s, T (ν i) v) := by
        rw [R.twoPt_zero v]

end RPShift

end Abstract

/-! ## Part 1. Three facts of real numbers and integers -/

/-- The window `{a j}` has the one lattice time `j`. -/
lemma wsum_point {a : ℝ} (ha : 0 < a) (j : ℤ) (g : ℤ → ℝ) : wsum a (a * j) 0 g = g j := by
  unfold wsum
  have hset : Finset.Ico ⌈(a * j - 0) / a⌉ (⌊(a * j + 0) / a⌋ + 1) = {j} := by
    ext n
    rw [mem_win ha, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : a * (n : ℝ) = a * (j : ℝ) := le_antisymm (by linarith) (by linarith)
      have h4 : (n : ℝ) = (j : ℝ) := mul_left_cancel₀ ha.ne' h3
      exact_mod_cast h4
    · rintro rfl
      constructor <;> linarith
  rw [hset, Finset.sum_singleton]

/-- The number of the lattice times of a window of half width `h` is at least `2 h / a − 1`. -/
lemma card_Ico_ceil_floor_ge {a c h : ℝ} (ha : 0 < a) :
    2 * h - a ≤ a * ((Finset.Ico ⌈(c - h) / a⌉ (⌊(c + h) / a⌋ + 1)).card : ℝ) := by
  rw [Int.card_Ico]
  have h1 := Int.self_le_toNat (⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉)
  have h2 : ((⌊(c + h) / a⌋ : ℤ) : ℝ) + 1 - ((⌈(c - h) / a⌉ : ℤ) : ℝ) ≤
      (((⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉).toNat : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : (c + h) / a - 1 < ((⌊(c + h) / a⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
  have h4 : ((⌈(c - h) / a⌉ : ℤ) : ℝ) < (c - h) / a + 1 := Int.ceil_lt_add_one _
  have h5 : (c + h) / a - (c - h) / a = 2 * h / a := by
    field_simp
    ring
  have h6 : 2 * h / a - 1 ≤ (((⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉).toNat : ℕ) : ℝ) := by
    linarith
  have h7 : 2 * h - a = a * (2 * h / a - 1) := by
    field_simp
  rw [h7]
  exact mul_le_mul_of_nonneg_left h6 ha.le

/-- The last lattice time of a window, as a natural number, is at most the end of the window. -/
lemma mul_floor_toNat_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    a * ((⌊x / a⌋.toNat : ℕ) : ℝ) ≤ x := by
  have h0 : 0 ≤ x / a := div_nonneg hx ha.le
  have h1 : ((⌊x / a⌋.toNat : ℕ) : ℤ) = ⌊x / a⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr h0)
  have h2 : ((⌊x / a⌋.toNat : ℕ) : ℝ) = ((⌊x / a⌋ : ℤ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h1
  have h3 : ((⌊x / a⌋ : ℤ) : ℝ) ≤ x / a := Int.floor_le _
  calc a * ((⌊x / a⌋.toNat : ℕ) : ℝ) = a * ((⌊x / a⌋ : ℤ) : ℝ) := by rw [h2]
    _ ≤ a * (x / a) := mul_le_mul_of_nonneg_left h3 ha.le
    _ = x := by field_simp

lemma real_pos_part {a c h κ V V1 N : ℝ} (hκ : 0 ≤ κ) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (haN : a * N ≤ c + h) (hslow : V - V1 ≤ κ * a * V) :
    V * (1 - κ * (c + h)) ≤ V - N * (V - V1) := by
  have h1 : N * (V - V1) ≤ N * (κ * a * V) := mul_le_mul_of_nonneg_left hslow hN
  have h3 : κ * V * (a * N) ≤ κ * V * (c + h) :=
    mul_le_mul_of_nonneg_left haN (mul_nonneg hκ hV)
  have e1 : N * (κ * a * V) = κ * V * (a * N) := by ring
  have e2 : V * (1 - κ * (c + h)) = V - κ * V * (c + h) := by ring
  rw [e2]
  linarith

/-- The arithmetic of the criterion at one rung. -/
lemma real_final {a c h κ v₀ V V1 W K N : ℝ} (ha : 0 < a) (hh : 0 < h) (hah : a ≤ h)
    (hκ : 0 ≤ κ) (hκc : κ * (c + h) ≤ 1) (hv₀ : 0 < v₀) (hN : 0 ≤ N) (haN : a * N ≤ c + h)
    (hK : 2 * h - a ≤ a * K) (hvar : v₀ * a ^ 2 ≤ V) (hslow : V - V1 ≤ κ * a * V)
    (hwin : (K * (V - N * (V - V1))) ^ 2 ≤ V * W) :
    h ^ 2 * v₀ * (1 - κ * (c + h)) ^ 2 ≤ W := by
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hvar
  have hq : 0 ≤ 1 - κ * (c + h) := by linarith
  have hA := real_pos_part (a := a) (c := c) (h := h) hκ hVpos.le hN haN hslow
  have h4 : h ≤ a * K := by linarith
  have hK0 : 0 < K := by
    by_contra hneg
    rw [not_lt] at hneg
    have := mul_nonneg ha.le (neg_nonneg.mpr hneg)
    linarith
  have hq2 : 0 ≤ (1 - κ * (c + h)) ^ 2 := sq_nonneg _
  have h1 : (K * (V * (1 - κ * (c + h)))) ^ 2 ≤ (K * (V - N * (V - V1))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hK0.le (mul_nonneg hVpos.le hq))
      (mul_le_mul_of_nonneg_left hA hK0.le) 2
  have h2 : V * (K ^ 2 * V * (1 - κ * (c + h)) ^ 2) ≤ V * W := by
    have e : V * (K ^ 2 * V * (1 - κ * (c + h)) ^ 2) = (K * (V * (1 - κ * (c + h)))) ^ 2 := by
      ring
    rw [e]
    exact le_trans h1 hwin
  have h3 : K ^ 2 * V * (1 - κ * (c + h)) ^ 2 ≤ W := le_of_mul_le_mul_left h2 hVpos
  have h5 : h ^ 2 ≤ (a * K) ^ 2 := pow_le_pow_left₀ hh.le h4 2
  have h6 : h ^ 2 * v₀ ≤ K ^ 2 * V := by
    calc h ^ 2 * v₀ ≤ (a * K) ^ 2 * v₀ := mul_le_mul_of_nonneg_right h5 hv₀.le
      _ = K ^ 2 * (v₀ * a ^ 2) := by ring
      _ ≤ K ^ 2 * V := mul_le_mul_of_nonneg_left hvar (sq_nonneg K)
  calc h ^ 2 * v₀ * (1 - κ * (c + h)) ^ 2 ≤ K ^ 2 * V * (1 - κ * (c + h)) ^ 2 :=
        mul_le_mul_of_nonneg_right h6 hq2
    _ ≤ W := h3

/-! ## Part 2. The symbol at the time zero and the window of a symbol -/

section Symbols

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ}

/-- **THE SYMBOL AT THE TIME ZERO**: the slice functions of `σ` with the window `{0}`. -/
def pt (σ : SliceSym G M) : SliceSym G M := { σ with c := 0, h := 0, hh := le_refl 0 }

lemma pt_isPos (σ : SliceSym G M) : (pt σ).IsPos := by
  unfold SliceSym.IsPos pt
  simp

/-- The time-zero symbol as an observable of positive time. -/
def ptObs (σ : SliceSym G M) : ↥(posAlg G M) :=
  ⟨MvPolynomial.X (pt σ), MvPolynomial.X_mem_supported.mpr (pt_isPos σ)⟩

/-- The lattice times of the window of a symbol at the rung `m`. -/
def win (a_UV : ℝ) (m : ℕ) (σ : SliceSym G M) : Finset ℤ :=
  Finset.Ico ⌈(σ.c - σ.h) / spacing a_UV m⌉ (⌊(σ.c + σ.h) / spacing a_UV m⌋ + 1)

lemma mem_win_iff {a_UV : ℝ} (ha : 0 < a_UV) (m : ℕ) (σ : SliceSym G M) (z : ℤ) :
    z ∈ win a_UV m σ ↔
      σ.c - σ.h ≤ spacing a_UV m * z ∧ spacing a_UV m * z ≤ σ.c + σ.h :=
  mem_win (spacing_pos ha m) z

lemma win_nonneg {a_UV : ℝ} (ha : 0 < a_UV) (m : ℕ) (σ : SliceSym G M) (hσ : σ.IsPos) {z : ℤ}
    (hz : z ∈ win a_UV m σ) : 0 ≤ z := by
  obtain ⟨h1, _⟩ := (mem_win_iff ha m σ z).mp hz
  have h3 : 0 ≤ spacing a_UV m * (z : ℝ) := le_trans hσ h1
  have h4 : (0 : ℝ) ≤ (z : ℝ) := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg (spacing_pos ha m) hneg
    linarith
  exact_mod_cast h4

lemma genFn_pt_shift {a_UV : ℝ} (ha : 0 < a_UV) (m k : ℕ) (σ : SliceSym G M) (z : ℤ)
    (U : Link4D (latN M m k) → G) :
    genFn a_UV M m k ((pt σ).shift (spacing a_UV m * z)) U =
      spacing a_UV m * σ.f m (sliceAt ((z : ℤ) : ZMod (2 * (k + 1))) U) := by
  unfold genFn
  show spacing a_UV m * wsum (spacing a_UV m) (0 + spacing a_UV m * z) 0
      (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) = _
  rw [zero_add, wsum_point (spacing_pos ha m) z]

lemma genFn_eq_sum {a_UV : ℝ} (m k : ℕ) (σ : SliceSym G M) (U : Link4D (latN M m k) → G) :
    genFn a_UV M m k σ U =
      ∑ z ∈ win a_UV m σ,
        spacing a_UV m * σ.f m (sliceAt ((z : ℤ) : ZMod (2 * (k + 1))) U) := by
  unfold genFn wsum win
  rw [Finset.mul_sum]

/-- **THE WINDOW IS THE SUM OF THE TIME-ZERO SYMBOL OVER ITS LATTICE TIMES**, at the lattice of
the rung. -/
lemma rep_window {a_UV : ℝ} (ha : 0 < a_UV) (m k : ℕ) (σ : SliceSym G M) (hσ : σ.IsPos)
    (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (∑ z ∈ win a_UV m σ,
        transAlg (spacing a_UV m * ((Int.toNat z : ℕ) : ℝ)) (MvPolynomial.X (pt σ))) U =
      rep a_UV M m k (MvPolynomial.X σ) U := by
  rw [map_sum, Finset.sum_apply, rep_X, genFn_eq_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz0 := win_nonneg ha m σ hσ hz
  have hcast : ((Int.toNat z : ℕ) : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
  rw [hcast]
  show rep a_UV M m k (MvPolynomial.rename (SliceSym.shift (spacing a_UV m * (z : ℝ)))
      (MvPolynomial.X (pt σ))) U = _
  rw [MvPolynomial.rename_X, rep_X, genFn_pt_shift ha]

end Symbols

/-! ## Part 3. The lattice state of a rung is a positive form with a symmetric shift -/

section Lattice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

theorem evLat_one (ha : 0 < a_UV) (m : ℕ) : evLat C β M ha m 1 = 1 := by
  have hK : ∀ k : ℕ, evLatK C a_UV β M m k 1 = 1 := by
    intro k
    rw [evLatK_apply]
    have h : rep a_UV M m k (1 : Obs G M) = fun _ : Link4D (latN M m k) → G ↦ (1 : ℝ) :=
      funext fun U ↦ rep_one (G := G) a_UV M m k U
    rw [h]
    exact ymExpect4D_one G C.continuous_wilsonPlaq _ _
  apply le_antisymm
  · exact hypLim_le _ _ (Filter.Eventually.of_forall fun k ↦ (hK k).le)
  · exact hypLim_ge _ _ (Filter.Eventually.of_forall fun k ↦ (hK k).ge)

theorem evLat_sq_nonneg (ha : 0 < a_UV) (m : ℕ) (p : Obs G M) :
    0 ≤ evLat C β M ha m (p * p) := by
  refine hypLim_ge _ _ (Filter.Eventually.of_forall fun k ↦ ?_)
  show 0 ≤ evLatK C a_UV β M m k (p * p)
  rw [evLatK_apply]
  refine ymExpect4D_nonneg G C.continuous_wilsonPlaq _ _ fun U ↦ ?_
  rw [rep_mul]
  exact mul_self_nonneg _

/-- **REFLECTION POSITIVITY OF THE LATTICE STATE OF THE RUNG.** -/
theorem evLat_rp (ha : 0 < a_UV) (m : ℕ) {p : Obs G M} (hp : p ∈ posAlg G M) :
    0 ≤ evLat C β M ha m (reflAlg p * p) := by
  obtain ⟨k₀, hk₀⟩ := rep_pos_support (G := G) (M := M) ha hp m
  refine hypLim_ge _ _ ((Filter.eventually_ge_atTop k₀).mono fun k hk ↦ ?_)
  show 0 ≤ evLatK C a_UV β M m k (reflAlg p * p)
  rw [evLatK_apply]
  have h : rep a_UV M m k (reflAlg p * p) =
      fun U ↦ rep a_UV M m k p (reflLinkConfig0 U) * rep a_UV M m k p U := by
    funext U
    rw [rep_mul, rep_reflAlg M m k ha]
  rw [h]
  exact ymExpect4D_site_reflection_positive G (N := latN M m k) (n := k + 1) rfl
    (Nat.succ_pos k) C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv _
    (continuous_rep a_UV M m k p) (hk₀ k hk)

/-- The lattice state of the rung reads an observable through its lattice images. -/
theorem evLat_congr (ha : 0 < a_UV) (m : ℕ) {p q : Obs G M}
    (h : ∀ (k : ℕ) (U : Link4D (latN M m k) → G),
      rep a_UV M m k p U = rep a_UV M m k q U) :
    evLat C β M ha m p = evLat C β M ha m q := by
  refine hypLim_congr _ _ fun k ↦ ?_
  show evLatK C a_UV β M m k p = evLatK C a_UV β M m k q
  rw [evLatK_apply, evLatK_apply]
  have e : rep a_UV M m k p = rep a_UV M m k q := funext (h k)
  rw [e]

theorem evLat_transAlg_nat (ha : 0 < a_UV) (m n : ℕ) (p : Obs G M) :
    evLat C β M ha m (transAlg (spacing a_UV m * (n : ℝ)) p) = evLat C β M ha m p := by
  have h := evLat_transAlg_lattice C β M ha m (n : ℤ) p
  rwa [Int.cast_natCast] at h

/-- The form of reflection positivity of the lattice state of the rung, on the observables of
positive time. -/
def latForm (ha : 0 < a_UV) (m : ℕ) : ↥(posAlg G M) →ₗ[ℝ] ↥(posAlg G M) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : ↥(posAlg G M) ↦
      evLat C β M ha m (reflAlg (x : Obs G M) * (y : Obs G M)))
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp)

theorem latForm_apply (ha : 0 < a_UV) (m : ℕ) (x y : ↥(posAlg G M)) :
    latForm C β M ha m x y = evLat C β M ha m (reflAlg (x : Obs G M) * (y : Obs G M)) := rfl

/-- The translation by `n` steps of the lattice of the rung, on the observables of positive
time. -/
def latShift (ha : 0 < a_UV) (m n : ℕ) : ↥(posAlg G M) →ₗ[ℝ] ↥(posAlg G M) where
  toFun x := ⟨transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M),
    transAlg_mem_posAlg (mul_nonneg (spacing_pos ha m).le (Nat.cast_nonneg n)) x.2⟩
  map_add' _ _ := by
    apply Subtype.ext
    simp
  map_smul' _ _ := by
    apply Subtype.ext
    simp

theorem latShift_coe (ha : 0 < a_UV) (m n : ℕ) (x : ↥(posAlg G M)) :
    ((latShift M ha m n x : ↥(posAlg G M)) : Obs G M) =
      transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M) := rfl

theorem latShift_one (ha : 0 < a_UV) (m n : ℕ) :
    latShift (G := G) M ha m n 1 = 1 := by
  apply Subtype.ext
  rw [latShift_coe, OneMemClass.coe_one, map_one]

/-- **THE LATTICE STATE OF EVERY RUNG IS A POSITIVE FORM WITH A SYMMETRIC SHIFT.** -/
theorem latRP (ha : 0 < a_UV) (m : ℕ) :
    RPShift (latForm C β M ha m) (latShift (G := G) M ha m) where
  symm := by
    intro x y
    rw [latForm_apply, latForm_apply]
    calc evLat C β M ha m (reflAlg (x : Obs G M) * (y : Obs G M))
        = evLat C β M ha m (reflAlg (reflAlg (x : Obs G M) * (y : Obs G M))) :=
          (evLat_refl C β M ha m _).symm
      _ = evLat C β M ha m ((x : Obs G M) * reflAlg (y : Obs G M)) := by
          rw [map_mul, reflAlg_reflAlg]
      _ = evLat C β M ha m (reflAlg (y : Obs G M) * (x : Obs G M)) := by rw [mul_comm]
  nonneg := fun x ↦ evLat_rp C β M ha m x.2
  zero := by
    intro x
    apply Subtype.ext
    rw [latShift_coe, Nat.cast_zero, mul_zero, transAlg_zero]
  add := by
    intro n k x
    apply Subtype.ext
    rw [latShift_coe, latShift_coe, latShift_coe, ← transAlg_add, Nat.cast_add, mul_add]
  shift_symm := by
    intro n x y
    rw [latForm_apply, latForm_apply, latShift_coe, latShift_coe, reflAlg_transAlg,
      ← evLat_transAlg_nat C β M ha m n
        (transAlg (-(spacing a_UV m * (n : ℝ))) (reflAlg (x : Obs G M)) * (y : Obs G M)),
      map_mul, ← transAlg_add, add_neg_cancel, transAlg_zero]
  bdd := by
    intro x
    refine ⟨evLat C β M ha m ((x : Obs G M) * (x : Obs G M)), evLat_sq_nonneg C β M ha m _, ?_⟩
    intro n
    rw [latForm_apply, latShift_coe]
    have hbb : evLat C β M ha m (transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M) *
        transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M)) =
        evLat C β M ha m ((x : Obs G M) * (x : Obs G M)) := by
      rw [← map_mul, evLat_transAlg_nat]
    have haa : evLat C β M ha m (reflAlg (transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M)) *
        reflAlg (transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M))) =
        evLat C β M ha m ((x : Obs G M) * (x : Obs G M)) := by
      rw [← map_mul, evLat_refl, hbb]
    have hsq := evLat_sq_nonneg C β M ha m
      (reflAlg (transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M)) -
        transAlg (spacing a_UV m * (n : ℝ)) (x : Obs G M))
    have hexp : ∀ r b : Obs G M, (r - b) * (r - b) = r * r - (r * b + r * b) + b * b := by
      intro r b
      ring
    rw [hexp, map_add, map_sub, map_add, haa, hbb] at hsq
    linarith

/-- The connected part of an observable of positive time in the lattice state of the rung. -/
def latTrunc (ha : 0 < a_UV) (m : ℕ) : ↥(posAlg G M) →ₗ[ℝ] ↥(posAlg G M) where
  toFun x := x - (evLat C β M ha m (x : Obs G M)) • (1 : ↥(posAlg G M))
  map_add' x y := by
    rw [Subalgebra.coe_add, map_add, add_smul]
    abel
  map_smul' c x := by
    rw [Subalgebra.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, smul_sub]

theorem latTrunc_apply (ha : 0 < a_UV) (m : ℕ) (x : ↥(posAlg G M)) :
    latTrunc C β M ha m x = x - (evLat C β M ha m (x : Obs G M)) • (1 : ↥(posAlg G M)) := rfl

theorem latForm_right_one (ha : 0 < a_UV) (m : ℕ) (z : ↥(posAlg G M)) :
    latForm C β M ha m z 1 = evLat C β M ha m (z : Obs G M) := by
  rw [latForm_apply, OneMemClass.coe_one, mul_one, evLat_refl]

theorem latForm_left_one (ha : 0 < a_UV) (m : ℕ) (z : ↥(posAlg G M)) :
    latForm C β M ha m 1 z = evLat C β M ha m (z : Obs G M) := by
  rw [latForm_apply, OneMemClass.coe_one, map_one, one_mul]

theorem latForm_trunc (ha : 0 < a_UV) (m : ℕ) (x y : ↥(posAlg G M)) :
    latForm C β M ha m (latTrunc C β M ha m x) (latTrunc C β M ha m y) =
      evLat C β M ha m (reflAlg (x : Obs G M) * (y : Obs G M)) -
        evLat C β M ha m (x : Obs G M) * evLat C β M ha m (y : Obs G M) := by
  rw [latTrunc_apply, latTrunc_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    latForm_right_one, latForm_left_one, OneMemClass.coe_one, evLat_one]
  rw [latForm_apply]
  ring

theorem latShift_trunc (ha : 0 < a_UV) (m n : ℕ) (x : ↥(posAlg G M)) :
    latShift M ha m n (latTrunc C β M ha m x) =
      latTrunc C β M ha m (latShift M ha m n x) := by
  rw [latTrunc_apply, latTrunc_apply, map_sub, map_smul, latShift_one, latShift_coe,
    evLat_transAlg_nat]

/-- **THE TWO-POINT FUNCTION OF THE CONNECTED PART IS THE LATTICE CONNECTED CORRELATION.** -/
theorem twoPt_trunc (ha : 0 < a_UV) (m n : ℕ) (x : ↥(posAlg G M)) :
    twoPt (latForm C β M ha m) (latShift M ha m) (latTrunc C β M ha m x) n =
      connLat C β M ha (x : Obs G M) (spacing a_UV m * (n : ℝ)) m := by
  unfold twoPt connLat
  rw [latShift_trunc, latForm_trunc, latShift_coe, evLat_transAlg_nat]
  ring

/-- The sum over the window of the translates of the time-zero symbol. -/
def winObs (ha : 0 < a_UV) (m : ℕ) (σ : SliceSym G M) : ↥(posAlg G M) :=
  ∑ z ∈ win a_UV m σ, latShift M ha m (Int.toNat z) (ptObs σ)

lemma rep_winObs (ha : 0 < a_UV) (m k : ℕ) (σ : SliceSym G M) (hσ : σ.IsPos)
    (U : Link4D (latN M m k) → G) :
    rep a_UV M m k ((winObs M ha m σ : ↥(posAlg G M)) : Obs G M) U =
      rep a_UV M m k (MvPolynomial.X σ) U := by
  have hcoe : ((winObs M ha m σ : ↥(posAlg G M)) : Obs G M) =
      ∑ z ∈ win a_UV m σ,
        transAlg (spacing a_UV m * ((Int.toNat z : ℕ) : ℝ)) (MvPolynomial.X (pt σ)) := by
    unfold winObs
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hcoe]
  exact rep_window ha m k σ hσ U

/-- The lattice connected correlation at time zero of the symbol with a window is the form of
the connected part of the sum over the window. -/
theorem latForm_winObs (ha : 0 < a_UV) (m : ℕ) (σ : SliceSym G M) (hσ : σ.IsPos) :
    latForm C β M ha m (latTrunc C β M ha m (winObs M ha m σ))
        (latTrunc C β M ha m (winObs M ha m σ)) =
      connLat C β M ha (MvPolynomial.X σ) 0 m := by
  rw [latForm_trunc]
  have e1 : evLat C β M ha m ((winObs M ha m σ : ↥(posAlg G M)) : Obs G M) =
      evLat C β M ha m (MvPolynomial.X σ) :=
    evLat_congr C β M ha m (rep_winObs M ha m · σ hσ)
  have e2 : evLat C β M ha m (reflAlg ((winObs M ha m σ : ↥(posAlg G M)) : Obs G M) *
      ((winObs M ha m σ : ↥(posAlg G M)) : Obs G M)) =
      evLat C β M ha m (reflAlg (MvPolynomial.X σ) * MvPolynomial.X σ) := by
    refine evLat_congr C β M ha m fun k U ↦ ?_
    rw [rep_mul, rep_mul, rep_reflAlg M m k ha, rep_reflAlg M m k ha,
      rep_winObs M ha m k σ hσ U, rep_winObs M ha m k σ hσ (reflLinkConfig0 U)]
  unfold connLat
  rw [e1, e2, transAlg_zero]
  ring

/-- **THE WINDOW AT ONE RUNG.**  With `V` the lattice connected correlation at time zero of the
time-zero symbol, `V₁` the one across one lattice step, and `N` the last lattice time of the
window: if `V − N (V − V₁) ≥ 0`, then
`(card · (V − N (V − V₁)))² ≤ V · connLat (X σ) 0 m`. -/
theorem window_connLat_ge (ha : 0 < a_UV) (m : ℕ) (σ : SliceSym G M) (hσ : σ.IsPos)
    (hpos : 0 ≤ connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
      ((⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat : ℕ) : ℝ) *
        (connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
          connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m)) :
    ((((win a_UV m σ).card : ℕ) : ℝ) *
        (connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
          ((⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat : ℕ) : ℝ) *
            (connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
              connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m))) ^ 2 ≤
      connLat C β M ha (MvPolynomial.X (pt σ)) 0 m *
        connLat C β M ha (MvPolynomial.X σ) 0 m := by
  have R := latRP C β M ha m
  have h0 : twoPt (latForm C β M ha m) (latShift M ha m)
      (latTrunc C β M ha m (ptObs σ)) 0 =
      connLat C β M ha (MvPolynomial.X (pt σ)) 0 m := by
    have h := twoPt_trunc C β M ha m 0 (ptObs σ)
    rw [Nat.cast_zero, mul_zero] at h
    exact h
  have h1 : twoPt (latForm C β M ha m) (latShift M ha m)
      (latTrunc C β M ha m (ptObs σ)) 1 =
      connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m := by
    have h := twoPt_trunc C β M ha m 1 (ptObs σ)
    rw [Nat.cast_one, mul_one] at h
    exact h
  have hν : ∀ z ∈ win a_UV m σ, Int.toNat z ≤ ⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat := by
    intro z hz
    unfold win at hz
    rw [Finset.mem_Ico, Int.lt_add_one_iff] at hz
    exact Int.toNat_le_toNat hz.2
  have hw := R.window_bound (latTrunc C β M ha m (ptObs σ)) (win a_UV m σ) Int.toNat
    (⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat) hν (by rw [h0, h1]; exact hpos)
  have hsum : ∑ z ∈ win a_UV m σ, latShift M ha m (Int.toNat z)
      (latTrunc C β M ha m (ptObs σ)) = latTrunc C β M ha m (winObs M ha m σ) := by
    unfold winObs
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ ↦ latShift_trunc C β M ha m _ _
  rw [h0, h1, hsum, latForm_winObs C β M ha m σ hσ] at hw
  exact hw

/-! ## Part 4. The criterion -/

/-- The bound at one rung with a spacing at most the half width of the window. -/
theorem rung_bound (ha : 0 < a_UV) (σ : SliceSym G M) (hh : 0 < σ.h) (hσ : σ.h ≤ σ.c)
    {v₀ κ : ℝ} (hv₀ : 0 < v₀) (hκ : 0 ≤ κ) (hκc : κ * (σ.c + σ.h) ≤ 1) (m : ℕ)
    (hm : spacing a_UV m ≤ σ.h)
    (hvar : v₀ * spacing a_UV m ^ 2 ≤ connLat C β M ha (MvPolynomial.X (pt σ)) 0 m)
    (hslow : connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
          connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m ≤
        κ * spacing a_UV m * connLat C β M ha (MvPolynomial.X (pt σ)) 0 m) :
    σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 ≤ connLat C β M ha (MvPolynomial.X σ) 0 m := by
  have ham := spacing_pos ha m
  have hσpos : σ.IsPos := by
    unfold SliceSym.IsPos
    linarith
  have hVpos : 0 < connLat C β M ha (MvPolynomial.X (pt σ)) 0 m :=
    lt_of_lt_of_le (by positivity) hvar
  have hN0 : (0 : ℝ) ≤ ((⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  have haN : spacing a_UV m * ((⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat : ℕ) : ℝ) ≤ σ.c + σ.h :=
    mul_floor_toNat_le ham (by linarith)
  have hK : 2 * σ.h - spacing a_UV m ≤
      spacing a_UV m * (((win a_UV m σ).card : ℕ) : ℝ) :=
    card_Ico_ceil_floor_ge ham
  have hA := real_pos_part (a := spacing a_UV m) (c := σ.c) (h := σ.h) hκ hVpos.le hN0 haN hslow
  have hq : 0 ≤ 1 - κ * (σ.c + σ.h) := by linarith
  have hposw : 0 ≤ connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
      ((⌊(σ.c + σ.h) / spacing a_UV m⌋.toNat : ℕ) : ℝ) *
        (connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
          connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m) :=
    le_trans (mul_nonneg hVpos.le hq) hA
  have hwin := window_connLat_ge C β M ha m σ hσpos hposw
  exact real_final ham hh hm hκ hκc hv₀ hN0 haN hK hvar hslow hwin

/-- **THE CRITERION: ONE SLOW SLICE FUNCTION GIVES A NONZERO CONNECTED CORRELATION.**
Let `σ` have the window `[c − h, c + h]` with `0 < h ≤ c`.  If for every large rung the lattice
connected correlation at time zero of the time-zero symbol is at least `v₀ a_m²` (the variance of
the slice function is at least `v₀`) and falls across one lattice step by at most `κ a_m` times
itself, with `κ (c + h) ≤ 1`, then the limit datum has
`h² v₀ (1 − κ (c + h))² ≤ conn (X σ) 0`. -/
theorem conn_ge_of_slow (ha : 0 < a_UV) (σ : SliceSym G M) (hh : 0 < σ.h) (hσ : σ.h ≤ σ.c)
    {v₀ κ : ℝ} (hv₀ : 0 < v₀) (hκ : 0 ≤ κ) (hκc : κ * (σ.c + σ.h) ≤ 1) (m₀ : ℕ)
    (hvar : ∀ m : ℕ, m₀ ≤ m →
      v₀ * spacing a_UV m ^ 2 ≤ connLat C β M ha (MvPolynomial.X (pt σ)) 0 m)
    (hslow : ∀ m : ℕ, m₀ ≤ m →
      connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
          connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m ≤
        κ * spacing a_UV m * connLat C β M ha (MvPolynomial.X (pt σ)) 0 m) :
    σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 ≤ conn C β M ha (MvPolynomial.X σ) 0 := by
  have hev : ∀ᶠ m in atTop, σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 ≤
      connLat C β M ha (MvPolynomial.X σ) 0 m := by
    have h1 : ∀ᶠ m in atTop, spacing a_UV m ≤ σ.h :=
      (tendsto_spacing a_UV).eventually (Iic_mem_nhds hh)
    filter_upwards [h1, Filter.eventually_ge_atTop m₀] with m hm hm₀
    exact rung_bound C β M ha σ hh hσ hv₀ hκ hκc m hm (hvar m hm₀) (hslow m hm₀)
  exact ge_of_tendsto (tendsto_connLat C β M ha (MvPolynomial.X σ) 0)
    (hev.filter_mono hyperfilter_le_atTop)

/-! ## Part 5. Continuity in the time, and positivity at every time -/

/-- The expectation of the datum on the finite torus is Lipschitz in the time. -/
theorem ev_mul_transAlg_sub_le (ha : 0 < a_UV) (q p : Obs G M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s s' : ℝ,
      |ev C β M ha (q * transAlg s p) - ev C β M ha (q * transAlg s' p)| ≤ L * |s - s'| := by
  obtain ⟨Bq, hBq, hbq⟩ := rep_bound (G := G) (M := M) ha q
  obtain ⟨B, Cc, hB, hC, hb, hc⟩ := rep_trans_bounds (G := G) (M := M) ha p
  refine ⟨Bq * Cc, mul_nonneg hBq hC, fun s s' ↦ ?_⟩
  have hm : ∀ m : ℕ, |evLat C β M ha m (q * transAlg s p) -
      evLat C β M ha m (q * transAlg s' p)| ≤ Bq * Cc * (|s - s'| + spacing a_UV m) := by
    intro m
    refine abs_evLat_sub_le C β M ha m _ _ fun k U ↦ ?_
    rw [rep_mul, rep_mul, ← mul_sub, abs_mul]
    have h := mul_le_mul (hbq m k U) (hc s s' m k U) (abs_nonneg _) hBq
    have e : Bq * (Cc * (|s - s'| + spacing a_UV m)) =
        Bq * Cc * (|s - s'| + spacing a_UV m) := by ring
    rw [e] at h
    exact h
  have h1 := tendsto_evLat C β M ha (q * transAlg s p)
  have h2 := tendsto_evLat C β M ha (q * transAlg s' p)
  have hL := (h1.sub h2).abs
  have hg : Tendsto (fun m : ℕ ↦ Bq * Cc * (|s - s'| + spacing a_UV m))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (Bq * Cc * (|s - s'| + 0))) :=
    (((tendsto_spacing a_UV).mono_left hyperfilter_le_atTop).const_add |s - s'|).const_mul
      (Bq * Cc)
  have hfin := le_of_tendsto_of_tendsto' hL hg hm
  rwa [add_zero] at hfin

/-- **THE EXPECTATION OF THE DATUM ON THE FINITE TORUS IS CONTINUOUS IN THE TIME.** -/
theorem continuous_ev_mul_transAlg (ha : 0 < a_UV) (q p : Obs G M) :
    Continuous fun s : ℝ ↦ ev C β M ha (q * transAlg s p) := by
  obtain ⟨K, hK, hk⟩ := ev_mul_transAlg_sub_le C β M ha q p
  rw [continuous_iff_continuousAt]
  intro s₀
  have hc : Continuous fun s : ℝ ↦ K * |s - s₀| :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have hg : Tendsto (fun s : ℝ ↦ K * |s - s₀|) (𝓝 s₀) (𝓝 0) := by
    have h := hc.tendsto s₀
    simpa using h
  show Tendsto (fun s : ℝ ↦ ev C β M ha (q * transAlg s p)) (𝓝 s₀)
    (𝓝 (ev C β M ha (q * transAlg s₀ p)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun s ↦ dist_nonneg) (fun s ↦ ?_) hg
  rw [Real.dist_eq]
  exact hk s s₀

/-- The connected function of the datum on the finite torus, in its own words. -/
lemma osConn_sliceDatum (ha : 0 < a_UV) {x : Obs G M} (hx : x ∈ posAlg G M) {t : ℝ}
    (ht : 0 ≤ t) :
    osConn (sliceDatum C β M ha).toOSData ⟨x, hx⟩ t = conn C β M ha x t := by
  unfold osConn conn
  have e1 : (sliceDatum C β M ha).toOSData.S ⟨x, hx⟩
      ((sliceDatum C β M ha).toOSData.shift t ⟨x, hx⟩) =
      ev C β M ha (reflAlg x * transAlg t x) := by
    show (sliceDatum C β M ha).rpForm ⟨x, hx⟩ ((sliceDatum C β M ha).posShift t ⟨x, hx⟩) = _
    rw [TimeAxisDatum.rpForm_apply, (sliceDatum C β M ha).posShift_coe ht]
    rfl
  have e2 : (sliceDatum C β M ha).toOSData.S ⟨x, hx⟩ (sliceDatum C β M ha).toOSData.u0 =
      ev C β M ha x := by
    show (sliceDatum C β M ha).rpForm ⟨x, hx⟩ 1 = _
    rw [TimeAxisDatum.rpForm_apply]
    show ev C β M ha (reflAlg x * 1) = ev C β M ha x
    rw [mul_one]
    exact ev_refl C β M ha x
  rw [e1, e2]

/-- **LANE A7'S HYPOTHESIS FOR THE DATUM ON THE FINITE TORUS**: its two-point functions are
continuous at time zero. -/
theorem sliceDatum_hcont (ha : 0 < a_UV) (x : Obs G M) (hx : x ∈ posAlg G M) :
    Tendsto (fun ε : ℝ ↦ (sliceDatum C β M ha).toOSData.S ⟨x, hx⟩
        ((sliceDatum C β M ha).toOSData.shift ε ⟨x, hx⟩)) (𝓝[>] (0 : ℝ))
      (𝓝 ((sliceDatum C β M ha).toOSData.S ⟨x, hx⟩ ⟨x, hx⟩)) := by
  have hc := continuous_ev_mul_transAlg C β M ha (reflAlg x) x
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [transAlg_zero] at h0
  have elim : ev C β M ha (reflAlg x * x) =
      (sliceDatum C β M ha).toOSData.S ⟨x, hx⟩ ⟨x, hx⟩ := rfl
  rw [elim] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show ev C β M ha (reflAlg x * transAlg ε x) =
    (sliceDatum C β M ha).rpForm ⟨x, hx⟩ ((sliceDatum C β M ha).posShift ε ⟨x, hx⟩)
  rw [TimeAxisDatum.rpForm_apply,
    (sliceDatum C β M ha).posShift_coe (le_of_lt (Set.mem_Ioi.mp hε))]
  rfl

/-- **IF IT IS NOT ZERO AT TIME ZERO, IT IS POSITIVE AT EVERY TIME**, for the datum on the finite
torus. -/
theorem conn_pos_of_ne_zero (ha : 0 < a_UV) {x : Obs G M} (hx : x ∈ posAlg G M)
    (hne : conn C β M ha x 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) : 0 < conn C β M ha x t := by
  have h2 := osConn_sliceDatum C β M ha hx (le_refl (0 : ℝ))
  have hne' : (sliceDatum C β M ha).toOSData.S ⟨x, hx⟩ ⟨x, hx⟩ ≠
      ((sliceDatum C β M ha).toOSData.S ⟨x, hx⟩ (sliceDatum C β M ha).toOSData.u0) ^ 2 := by
    intro hEq
    rw [osConn_zero, hEq, sub_self] at h2
    exact hne h2.symm
  have hpos := osConn_pos (sliceDatum C β M ha).toOSData ⟨x, hx⟩
    (sliceDatum_hcont C β M ha x hx) hne' ht
  rwa [osConn_sliceDatum C β M ha hx ht] at hpos

/-- **ONE SLOW SLICE FUNCTION GIVES A POSITIVE CONNECTED CORRELATION AT EVERY TIME.** -/
theorem conn_pos_of_slow (ha : 0 < a_UV) (σ : SliceSym G M) (hh : 0 < σ.h) (hσ : σ.h ≤ σ.c)
    {v₀ κ : ℝ} (hv₀ : 0 < v₀) (hκ : 0 ≤ κ) (hκc : κ * (σ.c + σ.h) < 1) (m₀ : ℕ)
    (hvar : ∀ m : ℕ, m₀ ≤ m →
      v₀ * spacing a_UV m ^ 2 ≤ connLat C β M ha (MvPolynomial.X (pt σ)) 0 m)
    (hslow : ∀ m : ℕ, m₀ ≤ m →
      connLat C β M ha (MvPolynomial.X (pt σ)) 0 m -
          connLat C β M ha (MvPolynomial.X (pt σ)) (spacing a_UV m) m ≤
        κ * spacing a_UV m * connLat C β M ha (MvPolynomial.X (pt σ)) 0 m)
    {t : ℝ} (ht : 0 ≤ t) : 0 < conn C β M ha (MvPolynomial.X σ) t := by
  have hge := conn_ge_of_slow C β M ha σ hh hσ hv₀ hκ hκc.le m₀ hvar hslow
  have hq : 0 < 1 - κ * (σ.c + σ.h) := by linarith
  have hpos : 0 < σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 := by positivity
  have hx : (MvPolynomial.X σ : Obs G M) ∈ posAlg G M := by
    refine MvPolynomial.X_mem_supported.mpr ?_
    show 0 ≤ σ.c - σ.h
    linarith
  exact conn_pos_of_ne_zero C β M ha hx (by linarith) ht

end Lattice

/-! ## Part 6. The control -/

/-- **THE CONTROL**: along the zero schedule no symbol satisfies the two hypotheses of the
criterion.  There the time slices are independent, and the criterion would give a connected
correlation across a positive time. -/
theorem su2_zero_schedule_not_slow (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    (σ : SliceSym SU2Group M) (hh : 0 < σ.h) (hσ : σ.h ≤ σ.c)
    {v₀ κ : ℝ} (hv₀ : 0 < v₀) (hκ : 0 ≤ κ) (hκc : κ * (σ.c + σ.h) < 1) (m₀ : ℕ) :
    ¬ ((∀ m : ℕ, m₀ ≤ m → v₀ * spacing a_UV m ^ 2 ≤
          connLat su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (MvPolynomial.X (pt σ)) 0 m) ∧
        (∀ m : ℕ, m₀ ≤ m →
          connLat su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (MvPolynomial.X (pt σ)) 0 m -
              connLat su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (MvPolynomial.X (pt σ))
                (spacing a_UV m) m ≤
            κ * spacing a_UV m *
              connLat su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (MvPolynomial.X (pt σ)) 0 m)) := by
  rintro ⟨hvar, hslow⟩
  have hpos := conn_pos_of_slow su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha σ hh hσ hv₀ hκ hκc m₀
    hvar hslow (t := 1) zero_le_one
  have hx : (MvPolynomial.X σ : Obs SU2Group M) ∈ posAlg SU2Group M := by
    refine MvPolynomial.X_mem_supported.mpr ?_
    show 0 ≤ σ.c - σ.h
    linarith
  have htriv := ev_trivial_of_defect_tendsto_zero su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (by
      simp only [swapDefect4D_beta_zero]
      exact tendsto_const_nhds)
    hx (zero_lt_one : (0 : ℝ) < 1)
  unfold conn at hpos
  rw [htriv] at hpos
  linarith [hpos]

/-! ## Part 7. The limit in the spatial volume -/

section Volume

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

open Aperanton.SliceVolumeDatum4D Aperanton.SliceGapEveryVolume

/-- **THE CRITERION IN THE LIMIT OF THE SPATIAL VOLUME.**  If at every volume level the slice
functions of the symbol of the volume satisfy the two hypotheses of the criterion with the same
`v₀` and `κ` (the first rung may depend on the level), then the datum of the volume has
`h² v₀ (1 − κ (c + h))² ≤ evV (θx · x) − (evV x)²` for `x = X σ`. -/
theorem volDatum_conn_ge_of_slow (ha : 0 < a_UV) (σ : VolSym G M) (hh : 0 < σ.h)
    (hσ : σ.h ≤ σ.c) {v₀ κ : ℝ} (hv₀ : 0 < v₀) (hκ : 0 ≤ κ) (hκc : κ * (σ.c + σ.h) ≤ 1)
    (hyp : ∀ r : ℕ, ∃ m₀ : ℕ,
      (∀ m : ℕ, m₀ ≤ m → v₀ * spacing a_UV m ^ 2 ≤
        connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) 0 m) ∧
      (∀ m : ℕ, m₀ ≤ m →
        connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) 0 m -
            connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) (spacing a_UV m) m ≤
          κ * spacing a_UV m *
            connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) 0 m)) :
    σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 ≤
      evV C β M ha (reflV (MvPolynomial.X σ) * MvPolynomial.X σ) -
        (evV C β M ha (MvPolynomial.X σ)) ^ 2 := by
  have hr : ∀ r : ℕ, σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 ≤
      ev C β (2 ^ r * M) ha (vproj r (reflV (MvPolynomial.X σ) * MvPolynomial.X σ)) -
        (ev C β (2 ^ r * M) ha (vproj r (MvPolynomial.X σ))) ^ 2 := by
    intro r
    obtain ⟨m₀, h1, h2⟩ := hyp r
    have h := conn_ge_of_slow C β (2 ^ r * M) ha (σ.at r) hh hσ hv₀ hκ hκc m₀ h1 h2
    have hX : vproj r (MvPolynomial.X σ : VObs G M) = MvPolynomial.X (σ.at r) := by
      simp [vproj]
    unfold conn at h
    rw [transAlg_zero] at h
    rw [map_mul (vproj (G := G) (M := M) r), vproj_reflV, hX]
    exact h
  have h1 := tendsto_evVseq C β M ha (reflV (MvPolynomial.X σ) * MvPolynomial.X σ)
  have h2 := tendsto_evVseq C β M ha (MvPolynomial.X σ)
  exact ge_of_tendsto' (h1.sub (h2.pow 2)) hr

/-- **ONE SLOW SLICE FUNCTION AT EVERY VOLUME LEVEL GIVES THE DATUM OF THE VOLUME A POSITIVE
CONNECTED CORRELATION AT EVERY TIME.** -/
theorem volDatum_conn_pos_of_slow (ha : 0 < a_UV) (σ : VolSym G M) (hh : 0 < σ.h)
    (hσ : σ.h ≤ σ.c) {v₀ κ : ℝ} (hv₀ : 0 < v₀) (hκ : 0 ≤ κ) (hκc : κ * (σ.c + σ.h) < 1)
    (hyp : ∀ r : ℕ, ∃ m₀ : ℕ,
      (∀ m : ℕ, m₀ ≤ m → v₀ * spacing a_UV m ^ 2 ≤
        connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) 0 m) ∧
      (∀ m : ℕ, m₀ ≤ m →
        connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) 0 m -
            connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) (spacing a_UV m) m ≤
          κ * spacing a_UV m *
            connLat C β (2 ^ r * M) ha (MvPolynomial.X (pt (σ.at r))) 0 m))
    {t : ℝ} (ht : 0 ≤ t) :
    (evV C β M ha (MvPolynomial.X σ)) ^ 2 <
      evV C β M ha (reflV (MvPolynomial.X σ) * transV t (MvPolynomial.X σ)) := by
  have hge := volDatum_conn_ge_of_slow C β M ha σ hh hσ hv₀ hκ hκc.le hyp
  have hq : 0 < 1 - κ * (σ.c + σ.h) := by linarith
  have hpos : 0 < σ.h ^ 2 * v₀ * (1 - κ * (σ.c + σ.h)) ^ 2 := by positivity
  have hx : (MvPolynomial.X σ : VObs G M) ∈ posV G M := by
    refine MvPolynomial.X_mem_supported.mpr ?_
    show 0 ≤ σ.c - σ.h
    linarith
  refine volDatum_conn_pos C β M ha hx ?_ ht
  intro hEq
  rw [hEq, sub_self] at hge
  linarith

end Volume

end

end Aperanton.SliceSlowFunction4D

#print axioms Aperanton.SliceSlowFunction4D.RPShift.contraction
#print axioms Aperanton.SliceSlowFunction4D.RPShift.diff_le
#print axioms Aperanton.SliceSlowFunction4D.RPShift.twoPt_ge
#print axioms Aperanton.SliceSlowFunction4D.RPShift.window_bound
#print axioms Aperanton.SliceSlowFunction4D.evLat_rp
#print axioms Aperanton.SliceSlowFunction4D.latRP
#print axioms Aperanton.SliceSlowFunction4D.twoPt_trunc
#print axioms Aperanton.SliceSlowFunction4D.window_connLat_ge
#print axioms Aperanton.SliceSlowFunction4D.conn_ge_of_slow
#print axioms Aperanton.SliceSlowFunction4D.continuous_ev_mul_transAlg
#print axioms Aperanton.SliceSlowFunction4D.sliceDatum_hcont
#print axioms Aperanton.SliceSlowFunction4D.conn_pos_of_ne_zero
#print axioms Aperanton.SliceSlowFunction4D.conn_pos_of_slow
#print axioms Aperanton.SliceSlowFunction4D.su2_zero_schedule_not_slow
#print axioms Aperanton.SliceSlowFunction4D.volDatum_conn_ge_of_slow
#print axioms Aperanton.SliceSlowFunction4D.volDatum_conn_pos_of_slow
