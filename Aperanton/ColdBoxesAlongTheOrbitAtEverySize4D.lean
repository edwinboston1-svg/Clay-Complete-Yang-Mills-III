/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.HardPartsProved4D

/-!
# Cold boxes along the orbit of the two-loop step: the statement, its equivalent forms, the
# length of the boxes along the orbit, a model with a cold orbit, and a case with none

Namespace `Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D`. The module imports Mathlib and root
1340 (`HardPartsProved4D`). In it `A` is any function of a real number (a coupling) and a natural
number (a side), `a = c₁ log 2` and `b = (51 / 121) c₁² log 2`.

## What it proves
* `CO1` (`twoLoopStep`, `twoLoopOrbit`, `orbitReading`, `ColdAlongTheOrbit`, `ExistsColdOrbit`,
  `twoLoopOrbit_pos`, `twoLoopOrbit_ge_linear`, `twoLoopOrbit_strictMono_step`,
  `twoLoopOrbit_tendsto_atTop`, `continuousOn_twoLoopStep`, `continuousOn_twoLoopOrbit`).
  `twoLoopStep c₁ y = y + a + b / y`; `twoLoopOrbit c₁ x j` is its `j`-th iterate from `x`;
  `orbitReading A c₁ M x j = A (twoLoopOrbit c₁ x j) (2 ^ j * M)`; `ColdAlongTheOrbit A c₁ M x`
  says that every reading is at most `1 / 80`; `ExistsColdOrbit A c₁ M K` says that some `x` of
  `K` has it. For `c₁ > 0` and `x > 0` the orbit is positive, increases strictly, is at least
  `x + j a` at the rung `j`, tends to infinity, and is continuous in `x > 0` at every rung.
* `CO2` (`existsColdOrbit_iff_finite_horizons`, `twoLoopOrbit_uniform_separation`,
  `OrbitWidthTest`, `existsColdOrbit_of_width_test`, `coldOrbit_or_uniform_failed_slope`). Let
  `A` be continuous in the coupling at every side, `c₁ > 0`, and `K` a compact set of positive
  numbers. Then `ExistsColdOrbit A c₁ M K` holds exactly when, for every `n`, some `x` of `K`
  has every reading up to the rung `n` at most `1 / 80 + 1 / (n + 1)`. For `q > 0` with
  `2 q² ≤ b` and `a q ≤ b`, two seeds `x`, `y` of `(0, q]` have
  `|x - y| ≤ 2 |twoLoopOrbit c₁ x n - twoLoopOrbit c₁ y n|` at every `n`. `OrbitWidthTest A c₁ M q`
  says: for every `n` there are finitely many intervals `[u i, v i]` with rungs `j i`, of total
  length below `q / 4`, such that every seed of `[q / 2, q]` with a reading above
  `1 / 80 + 1 / (n + 1)` up to the rung `n` has `twoLoopOrbit c₁ x (j i)` in `[u i, v i]` for
  some `i`; with the two conditions on `q` it gives `ExistsColdOrbit A c₁ M [q / 2, q]`. If
  `A ≥ 0` is differentiable in the coupling, `A β N ≤ 1 / 60` gives
  `A β (2 N) ≤ 40 (A β N)²`, and `A x M ≤ 1 / 80` on `K`, then either
  `ExistsColdOrbit A c₁ M K`, or there is one `n` such that every `x` of `K` has a reading above
  `1 / 80 + 1 / (n + 1)` at a rung up to `n`, and a rung `j < n` with the readings up to `j` at
  most `1 / 80`, the reading at `j + 1` above `1 / 80`, and a coupling `z` between the `j`-th
  and the `(j + 1)`-th couplings of its orbit with `1 / 160 < A z (2 ^ (j + 1) * M) < 1 / 80`
  and the step of the orbit times the derivative of `A · (2 ^ (j + 1) * M)` at `z` above
  `1 / 160`.
* `CO3` (`twoLoopSpacing`, `twoLoopOrbit_explicit_schedule`,
  `twoLoop_physical_length_converges`, `doubly_exp_coldness_along_orbit`,
  `unboundedCold_of_coldAlongTheOrbit`).
  `twoLoopSpacing c₁ y = (y / c₁) ^ (51 / 121) e ^ (-y / c₁)`.
  For `c₁ > 0` and `x > 0` there are `m₀`, `β₀ ≥ 2 c₁` and `δ` with `δ k ≥ -c₁`, `δ k → 0` and
  `twoLoopOrbit c₁ x (m₀ + k) = β₀ + k a + (51 / 121) c₁ log (β₀ / c₁ + k log 2) + δ k` for every
  `k`; and `2 ^ j * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j)` tends to a number `ℓ > 0` as
  `j → ∞`. If `A ≥ 0`, `A β N ≤ 1 / 80` gives `A β (2 N) ≤ 68 (A β N)²`, and
  `ColdAlongTheOrbit A c₁ M x` holds, then
  `A (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M) ≤ (1 / 68) (17 / 20) ^ (2 ^ r)` for all `j`, `r`.
  If `ColdAlongTheOrbit A c₁ M x` holds with `c₁ > 0`, `x > 0`, `M ≥ 1`, then every `B` has a
  coupling `y ≥ B` and a side `N ≥ 1` with `A y N ≤ 1 / 80`.
* `CO4` (`asympFreeModelDefect`, `existsColdOrbit_asymptotically_free_model`,
  `not_coldAlongTheOrbit_of_terminal_hot_cutoff`).
  `asympFreeModelDefect c₁ β N = (1 / 80) e ^ (1 - N * twoLoopSpacing c₁ β)`, a function of the
  side times the spacing. For `c₁ > 0` and `x > 0` there is `M ≥ 1` with
  `ColdAlongTheOrbit (asympFreeModelDefect c₁) c₁ M x`. If `1 / 80 < A β N` for every `β ≥ β_c`
  and every `N ≥ 1`, then no `c₁ > 0`, `x > 0`, `M ≥ 1` have `ColdAlongTheOrbit A c₁ M x`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators

noncomputable section

/-! ## Section 1 (`CO1`). The step, its orbit and the statement -/

section OrbitDefinitions

/-- The two-loop step `y + c₁ log 2 + (51 / 121) c₁² log 2 / y`. -/
def twoLoopStep (c₁ y : ℝ) : ℝ := y + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / y

/-- The `j`-th iterate of the two-loop step from `x`. -/
def twoLoopOrbit (c₁ x : ℝ) (j : ℕ) : ℝ := (twoLoopStep c₁)^[j] x

/-- The reading of the rung `j`: `A` at the `j`-th coupling of the orbit and the side `2 ^ j * M`. -/
def orbitReading (A : ℝ → ℕ → ℝ) (c₁ : ℝ) (M : ℕ) (x : ℝ) (j : ℕ) : ℝ := A (twoLoopOrbit c₁ x j) (2 ^ j * M)

/-- Every reading along the orbit from `x` is at most `1 / 80`. -/
def ColdAlongTheOrbit (A : ℝ → ℕ → ℝ) (c₁ : ℝ) (M : ℕ) (x : ℝ) : Prop := ∀ j : ℕ, orbitReading A c₁ M x j ≤ 1 / 80

/-- Some `x` of `K` has every reading along its orbit at most `1 / 80`. -/
def ExistsColdOrbit (A : ℝ → ℕ → ℝ) (c₁ : ℝ) (M : ℕ) (K : Set ℝ) : Prop := ∃ x ∈ K, ColdAlongTheOrbit A c₁ M x
lemma twoLoopOrbit_zero (c₁ x : ℝ) : twoLoopOrbit c₁ x 0 = x := rfl
lemma twoLoopOrbit_succ (c₁ x : ℝ) (j : ℕ) : twoLoopOrbit c₁ x (j + 1) = twoLoopStep c₁ (twoLoopOrbit c₁ x j) := Function.iterate_succ_apply' (twoLoopStep c₁) j x
lemma twoLoopOrbit_pos {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) : 0 < twoLoopOrbit c₁ x j := by
  induction' j with j ih
  exact hx
  rw [twoLoopOrbit_succ]
  unfold twoLoopStep
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity
lemma twoLoopOrbit_ge_linear {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) : x + (j : ℝ) * (c₁ * Real.log 2) ≤ twoLoopOrbit c₁ x j := by
  induction' j with j ih
  simp [twoLoopOrbit_zero]
  rw [twoLoopOrbit_succ]
  unfold twoLoopStep
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < twoLoopOrbit c₁ x j := twoLoopOrbit_pos hc₁ hx j
  have hb_pos : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x j
  positivity
  push_cast
  linarith
lemma twoLoopOrbit_strictMono_step {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) (j : ℕ) : twoLoopOrbit c₁ x j < twoLoopOrbit c₁ x (j + 1) := by
  rw [twoLoopOrbit_succ]
  unfold twoLoopStep
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < twoLoopOrbit c₁ x j := twoLoopOrbit_pos hc₁ hx j
  have h1 : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  have h2 : 0 < (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x j
  positivity
  linarith
lemma twoLoopOrbit_tendsto_atTop {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) : Tendsto (twoLoopOrbit c₁ x) atTop atTop := by
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hlin : Tendsto (fun j : ℕ ↦ x + (j : ℝ) * (c₁ * Real.log 2)) atTop atTop := Filter.tendsto_atTop_add_const_left _ x (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  exact tendsto_atTop_mono (twoLoopOrbit_ge_linear hc₁ hx) hlin
lemma continuousOn_twoLoopStep (c₁ : ℝ) : ContinuousOn (twoLoopStep c₁) (Set.Ioi 0) := by
  unfold twoLoopStep
  refine (continuousOn_id.add continuousOn_const).add ?_
  exact continuousOn_const.div continuousOn_id fun y hy ↦ (Set.mem_Ioi.mp hy).ne'
lemma continuousOn_twoLoopOrbit {c₁ : ℝ} (hc₁ : 0 < c₁) (j : ℕ) : ContinuousOn (fun x ↦ twoLoopOrbit c₁ x j) (Set.Ioi 0) := by
  induction' j with j ih
  exact continuousOn_id
  have heq : (fun x ↦ twoLoopOrbit c₁ x (j + 1)) = fun x ↦ twoLoopStep c₁ (twoLoopOrbit c₁ x j) :=
  funext fun x ↦ twoLoopOrbit_succ c₁ x j
  rw [heq]
  exact (continuousOn_twoLoopStep c₁).comp ih fun x hx ↦ twoLoopOrbit_pos hc₁ hx j
end OrbitDefinitions

/-! ## Section 2 (`CO2`). Equivalent forms of a cold orbit on a set of seeds -/

section EquivalenceWeb

/-- **`CO2a` (`existsColdOrbit_iff_finite_horizons`).** For `A` continuous in the coupling at every side, `c₁ > 0` and a compact set `K` of positive numbers: some `x` of `K` has a cold orbit exactly when, for every `n`, some `x` of `K` has every reading up to the rung `n` at most `1 / 80 + 1 / (n + 1)`. -/
theorem existsColdOrbit_iff_finite_horizons {A : ℝ → ℕ → ℝ} (hA_cont : ∀ N : ℕ, Continuous (fun β : ℝ ↦ A β N)) {c₁ : ℝ} (hc₁ : 0 < c₁) (M : ℕ) {K : Set ℝ} (hK : IsCompact K) (hK_pos : ∀ x ∈ K, 0 < x) : ExistsColdOrbit A c₁ M K ↔ ∀ n : ℕ, ∃ x ∈ K, ∀ j ≤ n, orbitReading A c₁ M x j ≤ 1 / 80 + 1 / ((n : ℝ) + 1) := by
  constructor
  rintro ⟨x, hxK, hcold⟩ n
  refine ⟨x, hxK, fun j _ ↦ ?_⟩
  have hpos : 0 < 1 / ((n : ℝ) + 1)
  positivity
  linarith [hcold j]
  intro hfin
  choose x hxK hx_read using hfin
  obtain ⟨x_lim, hx_limK, φ, hφ_mono, hx_tend⟩ := hK.tendsto_subseq hxK
  refine ⟨x_lim, hx_limK, fun j ↦ ?_⟩
  have hcont_j : ContinuousAt (fun y : ℝ ↦ orbitReading A c₁ M y j) x_lim
  unfold orbitReading
  have h1 : ContinuousAt (fun y : ℝ ↦ twoLoopOrbit c₁ y j) x_lim := (continuousOn_twoLoopOrbit hc₁ j).continuousAt (Ioi_mem_nhds (hK_pos x_lim hx_limK))
  exact (hA_cont (2 ^ j * M)).continuousAt.comp h1
  have hlhs : Tendsto (fun k : ℕ ↦ orbitReading A c₁ M (x (φ k)) j) atTop (nhds (orbitReading A c₁ M x_lim j)) := hcont_j.tendsto.comp hx_tend
  have hrhs : Tendsto (fun k : ℕ ↦ (1 / 80 : ℝ) + 1 / ((φ k : ℝ) + 1)) atTop (nhds (1 / 80))
  have hφ_top : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop := (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
  have hc80 : Tendsto (fun _ : ℕ ↦ (1 / 80 : ℝ)) atTop (nhds (1 / 80)) := tendsto_const_nhds
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hadd := hc80.add (hc1.div_atTop hφ_top)
  rw [add_zero] at hadd
  exact hadd
  have hev : ∀ᶠ k : ℕ in atTop, orbitReading A c₁ M (x (φ k)) j ≤ 1 / 80 + 1 / ((φ k : ℝ) + 1)
  refine Filter.eventually_atTop.mpr ⟨j, fun k hk ↦ ?_⟩
  exact hx_read (φ k) j (hk.trans (hφ_mono.id_le k))
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- **`CO2b` (`twoLoopOrbit_uniform_separation`).** For `c₁ > 0` and `q > 0` with `2 q² ≤ (51 / 121) c₁² log 2` and `(c₁ log 2) q ≤ (51 / 121) c₁² log 2`, two seeds `x`, `y` of `(0, q]` have `|x - y| ≤ 2 |twoLoopOrbit c₁ x n - twoLoopOrbit c₁ y n|` at every `n`. -/
theorem twoLoopOrbit_uniform_separation {c₁ q : ℝ} (hc₁ : 0 < c₁) (hq : 0 < q) (hq_sq : 2 * q ^ 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) (hq_lin : (c₁ * Real.log 2) * q ≤ (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) {x y : ℝ} (hx0 : 0 < x) (hxq : x ≤ q) (hy0 : 0 < y) (hyq : y ≤ q) (n : ℕ) : |x - y| ≤ 2 * |twoLoopOrbit c₁ x n - twoLoopOrbit c₁ y n| := by
  set a : ℝ := c₁ * Real.log 2
  set b : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hlog2 : (51 / 121 : ℝ) < Real.log 2
  have := Real.log_two_gt_d9
  linarith
  have ha : 0 < a := mul_pos hc₁ (by linarith)
  have hb : 0 < b
  positivity
  have hb_le_a2 : b ≤ a ^ 2
  dsimp [a, b]
  have : (51 / 121 : ℝ) * (c₁ ^ 2 * Real.log 2) ≤ Real.log 2 * (c₁ ^ 2 * Real.log 2) := mul_le_mul_of_nonneg_right hlog2.le (by positivity)
  linarith
  have hstep_diff : ∀ u v : ℝ, 0 < u → 0 < v → twoLoopStep c₁ u - twoLoopStep c₁ v = (u - v) * (1 - b / (u * v))
  intro u v hu hv
  unfold twoLoopStep
  dsimp [a, b]
  field_simp [hu.ne', hv.ne']
  ring
  have h1_sep : |x - y| ≤ |twoLoopOrbit c₁ x 1 - twoLoopOrbit c₁ y 1|
  rw [twoLoopOrbit_succ, twoLoopOrbit_succ, twoLoopOrbit_zero, twoLoopOrbit_zero, hstep_diff x y hx0 hy0, abs_mul]
  have hxy_le : x * y ≤ q ^ 2
  nlinarith
  have h2_le : 2 ≤ b / (x * y)
  rw [le_div_iff₀ (mul_pos hx0 hy0)]
  linarith
  have habs_ge : 1 ≤ |1 - b / (x * y)|
  rw [abs_of_nonpos (by linarith)]
  linarith
  nlinarith [abs_nonneg (x - y)]
  have hge_lin : ∀ z : ℝ, 0 < z → z ≤ q → ∀ m : ℕ, 1 ≤ m → ((m : ℝ) + 1) * a ≤ twoLoopOrbit c₁ z m
  intro z hz0 hzq m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction' k with k ih
  rw [twoLoopOrbit_succ, twoLoopOrbit_zero]
  unfold twoLoopStep
  have hbz : a ≤ b / z
  rw [le_div_iff₀ hz0]
  refine (calc a * z ≤ a * q := mul_le_mul_of_nonneg_left hzq ha.le
      _ ≤ b := hq_lin)
  dsimp [a, b] at hbz ⊢
  push_cast
  linarith
  have hk := ih (Nat.succ_pos k)
  rw [twoLoopOrbit_succ]
  unfold twoLoopStep
  have hzpos : 0 < twoLoopOrbit c₁ z (k + 1) := twoLoopOrbit_pos hc₁ hz0 (k + 1)
  have hdiv : 0 < b / twoLoopOrbit c₁ z (k + 1) := div_pos hb hzpos
  dsimp [a, b] at hk hdiv ⊢
  push_cast at hk ⊢
  linarith
  have hmain : ∀ m : ℕ, 1 ≤ m → (((m : ℝ) + 1) / (2 * (m : ℝ))) * |x - y| ≤ |twoLoopOrbit c₁ x m - twoLoopOrbit c₁ y m|
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction' k with k ih
  simpa using h1_sep
  set m' : ℕ := k + 1
  have hm' : 1 ≤ m' := Nat.succ_pos k
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hm'1_pos : (0 : ℝ) < (m' : ℝ) + 1
  positivity
  have hih := ih hm'
  set u : ℝ := twoLoopOrbit c₁ x m'
  set v : ℝ := twoLoopOrbit c₁ y m'
  have hu : ((m' : ℝ) + 1) * a ≤ u := hge_lin x hx0 hxq m' hm'
  have hv : ((m' : ℝ) + 1) * a ≤ v := hge_lin y hy0 hyq m' hm'
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hm'1_pos ha) hu
  have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos hm'1_pos ha) hv
  have huv_ge : (((m' : ℝ) + 1) ^ 2) * a ^ 2 ≤ u * v
  have hmul := mul_le_mul hu hv (mul_pos hm'1_pos ha).le hu_pos.le
  linarith [show ((m' : ℝ) + 1) * a * (((m' : ℝ) + 1) * a) = ((m' : ℝ) + 1) ^ 2 * a ^ 2 by ring]
  have hbuv_le : b / (u * v) ≤ 1 / ((m' : ℝ) + 1) ^ 2
  rw [div_le_div_iff₀ (mul_pos hu_pos hv_pos) (sq_pos_of_pos hm'1_pos), one_mul]
  refine (calc b * ((m' : ℝ) + 1) ^ 2 ≤ a ^ 2 * ((m' : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hb_le_a2 (sq_nonneg _)
      _ ≤ u * v := ?_)
  linarith
  have hfactor_ge : 1 - 1 / ((m' : ℝ) + 1) ^ 2 ≤ 1 - b / (u * v)
  linarith
  have hfactor_nn : 0 ≤ 1 - 1 / ((m' : ℝ) + 1) ^ 2
  have h1 : (1 : ℝ) ≤ ((m' : ℝ) + 1) ^ 2
  nlinarith
  have h2 : 1 / ((m' : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hm'1_pos)).mpr h1
  linarith
  rw [twoLoopOrbit_succ c₁ x m', twoLoopOrbit_succ c₁ y m', hstep_diff u v hu_pos hv_pos, abs_mul, abs_of_nonneg (hfactor_nn.trans hfactor_ge)]
  have htele : (((m' : ℝ) + 1) / (2 * (m' : ℝ))) * (1 - 1 / ((m' : ℝ) + 1) ^ 2) = (((m' + 1 : ℕ) : ℝ) + 1) / (2 * ((m' + 1 : ℕ) : ℝ))
  push_cast
  field_simp [hm'_pos.ne', hm'1_pos.ne']
  ring
  refine (calc (((m' + 1 : ℕ) : ℝ) + 1) / (2 * ((m' + 1 : ℕ) : ℝ)) * |x - y| = ((((m' : ℝ) + 1) / (2 * (m' : ℝ))) * |x - y|) * (1 - 1 / ((m' : ℝ) + 1) ^ 2) := ?_
      _ ≤ |u - v| * (1 - 1 / ((m' : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_right hih hfactor_nn
      _ ≤ |u - v| * (1 - b / (u * v)) := mul_le_mul_of_nonneg_left hfactor_ge (abs_nonneg _))
  rw [← htele]
  ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  rw [twoLoopOrbit_zero, twoLoopOrbit_zero]
  linarith [abs_nonneg (x - y)]
  have h1 := hmain n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf : (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / (2 * (n : ℝ))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith
  have h2 : (1 / 2 : ℝ) * |x - y| ≤ |twoLoopOrbit c₁ x n - twoLoopOrbit c₁ y n| := (mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)).trans h1
  linarith

/-- The width test on `[q / 2, q]`: for every `n` there are finitely many intervals `[u i, v i]` with rungs `j i`, of total length below `q / 4`, such that every seed with a reading above `1 / 80 + 1 / (n + 1)` up to the rung `n` has the coupling of its orbit at the rung `j i` in `[u i, v i]` for some `i`. -/
def OrbitWidthTest (A : ℝ → ℕ → ℝ) (c₁ : ℝ) (M : ℕ) (q : ℝ) : Prop := ∀ n : ℕ, ∃ (k : ℕ) (u v : Fin k → ℝ) (j : Fin k → ℕ), (∀ i, u i ≤ v i) ∧ (∑ i : Fin k, (v i - u i)) < q / 4 ∧ ∀ x ∈ Set.Icc (q / 2) q, (∃ m ≤ n, 1 / 80 + 1 / ((n : ℝ) + 1) < orbitReading A c₁ M x m) → ∃ i : Fin k, twoLoopOrbit c₁ x (j i) ∈ Set.Icc (u i) (v i)

/-- **`CO2c` (`existsColdOrbit_of_width_test`).** With the two conditions of `CO2b` on `q` and `A` continuous in the coupling at every side, the width test gives a seed of `[q / 2, q]` with a cold orbit. -/
theorem existsColdOrbit_of_width_test {A : ℝ → ℕ → ℝ} (hA_cont : ∀ N : ℕ, Continuous (fun β : ℝ ↦ A β N)) {c₁ q : ℝ} (hc₁ : 0 < c₁) (hq : 0 < q) (hq_sq : 2 * q ^ 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) (hq_lin : (c₁ * Real.log 2) * q ≤ (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) (M : ℕ) (hwidth : OrbitWidthTest A c₁ M q) : ExistsColdOrbit A c₁ M (Set.Icc (q / 2) q) := by
  rw [existsColdOrbit_iff_finite_horizons hA_cont hc₁ M isCompact_Icc (fun x hx ↦ by linarith [hx.1])]
  intro n
  obtain ⟨k, u, v, j, huv, hsum_lt, hcov⟩ := hwidth n
  let S : Fin k → Set ℝ := fun i ↦ { x ∈ Set.Icc (q / 2) q | twoLoopOrbit c₁ x (j i) ∈ Set.Icc (u i) (v i) }
  have hvol_i : ∀ i : Fin k, volume (S i) ≤ ENNReal.ofReal (2 * (v i - u i))
  intro i
  rcases (S i).eq_empty_or_nonempty with hemp | hne
  rw [hemp, measure_empty]
  simp
  have hbdd_lo : BddBelow (S i) := ⟨q / 2, fun x hx ↦ hx.1.1⟩
  have hbdd_hi : BddAbove (S i) := ⟨q, fun x hx ↦ hx.1.2⟩
  set a_i : ℝ := sInf (S i)
  set b_i : ℝ := sSup (S i)
  have hsub : S i ⊆ Set.Icc a_i b_i := fun x hx ↦ ⟨csInf_le hbdd_lo hx, le_csSup hbdd_hi hx⟩
  have hdiam : b_i - a_i ≤ 2 * (v i - u i)
  have hpair : ∀ x ∈ S i, ∀ y ∈ S i, y ≤ x + 2 * (v i - u i)
  intro x hx y hy
  have hsep := twoLoopOrbit_uniform_separation hc₁ hq hq_sq hq_lin (by linarith [hx.1.1]) hx.1.2 (by linarith [hy.1.1]) hy.1.2 (j i)
  have hdiff : |twoLoopOrbit c₁ x (j i) - twoLoopOrbit c₁ y (j i)| ≤ v i - u i
  rw [abs_le]
  constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  have hxy : |x - y| ≤ 2 * (v i - u i)
  linarith
  linarith [(abs_le.mp hxy).1]
  have h1 : ∀ x ∈ S i, b_i - 2 * (v i - u i) ≤ x
  intro x hx
  have hb : b_i ≤ x + 2 * (v i - u i) := csSup_le hne fun y hy ↦ hpair x hx y hy
  linarith
  have h2 : b_i - 2 * (v i - u i) ≤ a_i := le_csInf hne h1
  linarith
  refine (calc volume (S i) ≤ volume (Set.Icc a_i b_i) := measure_mono hsub
      _ = ENNReal.ofReal (b_i - a_i) := Real.volume_Icc
      _ ≤ ENNReal.ofReal (2 * (v i - u i)) := ENNReal.ofReal_le_ofReal hdiam)
  have hvol_union : volume (⋃ i : Fin k, S i) < volume (Set.Icc (q / 2) q)
  have h1 : volume (⋃ i : Fin k, S i) ≤ ∑ i : Fin k, volume (S i)
  simpa using measure_biUnion_finset_le (μ := (volume : Measure ℝ)) (Finset.univ : Finset (Fin k)) S
  have h2 : ∑ i : Fin k, volume (S i) ≤ ∑ i : Fin k, ENNReal.ofReal (2 * (v i - u i)) := Finset.sum_le_sum fun i _ ↦ hvol_i i
  have h3 : ∑ i : Fin k, ENNReal.ofReal (2 * (v i - u i)) = ENNReal.ofReal (2 * ∑ i : Fin k, (v i - u i))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by linarith [huv i]), Finset.mul_sum]
  have h4 : ENNReal.ofReal (2 * ∑ i : Fin k, (v i - u i)) < ENNReal.ofReal (q / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have h5 : volume (Set.Icc (q / 2) q) = ENNReal.ofReal (q / 2)
  rw [Real.volume_Icc]
  congr 1
  ring
  rw [h5]
  exact (h1.trans h2).trans_lt (by rwa [h3])
  have hnot_sub : ¬ (Set.Icc (q / 2) q ⊆ ⋃ i : Fin k, S i) := fun hsub ↦ not_le.mpr hvol_union (measure_mono hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hxIcc, hx_not⟩ := hnot_sub
  refine ⟨x, hxIcc, fun m hm ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨i, hi⟩ := hcov x hxIcc ⟨m, hm, hgt⟩
  exact hx_not (Set.mem_iUnion.mpr ⟨i, hxIcc, hi⟩)

/-- **`CO2d` (`coldOrbit_or_uniform_failed_slope`).** For `A ≥ 0` differentiable in the coupling with `A β (2 N) ≤ 40 (A β N)²` where `A β N ≤ 1 / 60`, `c₁ > 0`, and a compact set `K` of positive numbers with `A x M ≤ 1 / 80` on it: either some `x` of `K` has a cold orbit, or one `n` is such that every `x` of `K` has a reading above `1 / 80 + 1 / (n + 1)` up to the rung `n` and a first rung `j < n` whose doubling fails, with a coupling `z` between the two couplings of the orbit at which `1 / 160 < A z (2 ^ (j + 1) * M) < 1 / 80` and the step times the derivative at `z` is above `1 / 160`. -/
theorem coldOrbit_or_uniform_failed_slope {A : ℝ → ℕ → ℝ} (hA_nn : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N) (hA_diff : ∀ N : ℕ, Differentiable ℝ (fun β : ℝ ↦ A β N)) (hA_doub40 : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 60 → A β (2 * N) ≤ 40 * (A β N) ^ 2) {c₁ : ℝ} (hc₁ : 0 < c₁) (M : ℕ) {K : Set ℝ} (hK : IsCompact K) (hK_pos : ∀ x ∈ K, 0 < x) (hK_entry : ∀ x ∈ K, A x M ≤ 1 / 80) : ExistsColdOrbit A c₁ M K ∨ ∃ n : ℕ, ∀ x ∈ K, (∃ i ≤ n, 1 / 80 + 1 / ((n : ℝ) + 1) < orbitReading A c₁ M x i) ∧ ∃ j < n, (∀ i ≤ j, orbitReading A c₁ M x i ≤ 1 / 80) ∧ 1 / 80 < orbitReading A c₁ M x (j + 1) ∧ ∃ z ∈ Set.Ioo (twoLoopOrbit c₁ x j) (twoLoopOrbit c₁ x (j + 1)), 1 / 160 < A z (2 ^ (j + 1) * M) ∧ A z (2 ^ (j + 1) * M) < 1 / 80 ∧ 1 / 160 < (twoLoopOrbit c₁ x (j + 1) - twoLoopOrbit c₁ x j) * deriv (fun β : ℝ ↦ A β (2 ^ (j + 1) * M)) z := by
  by_cases hex : ExistsColdOrbit A c₁ M K
  exact Or.inl hex
  right
  have hnot_fin : ¬ ∀ n : ℕ, ∃ x ∈ K, ∀ j ≤ n, orbitReading A c₁ M x j ≤ 1 / 80 + 1 / ((n : ℝ) + 1) := fun h ↦ hex ((existsColdOrbit_iff_finite_horizons (fun N ↦ (hA_diff N).continuous) hc₁ M hK hK_pos).mpr h)
  push Not at hnot_fin
  obtain ⟨n, hn⟩ := hnot_fin
  refine ⟨n, fun x hxK ↦ ?_⟩
  obtain ⟨i₀, hi₀_le, hi₀_gt⟩ := hn x hxK
  refine ⟨⟨i₀, hi₀_le, hi₀_gt⟩, ?_⟩
  have hex_fail : ∃ m : ℕ, 1 / 80 < orbitReading A c₁ M x m := ⟨i₀, lt_trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hi₀_gt⟩
  classical
  set m_fail : ℕ := Nat.find hex_fail
  have hm_gt : 1 / 80 < orbitReading A c₁ M x m_fail := Nat.find_spec hex_fail
  have hm_le_i0 : m_fail ≤ i₀ := Nat.find_min' hex_fail (lt_trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hi₀_gt)
  have hm_ne_zero : m_fail ≠ 0
  intro h0
  rw [h0] at hm_gt
  have h0read : orbitReading A c₁ M x 0 = A x M
  simp [orbitReading, twoLoopOrbit_zero]
  linarith [hK_entry x hxK]
  obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  have hj_lt_n : j < n
  omega
  have hj_cold : ∀ i ≤ j, orbitReading A c₁ M x i ≤ 1 / 80
  intro i hi
  by_contra hgt
  push Not at hgt
  have hle : m_fail ≤ i := Nat.find_min' hex_fail hgt
  omega
  have hj1_hot : 1 / 80 < orbitReading A c₁ M x (j + 1)
  have hm_gt' := hm_gt
  rw [hj_eq] at hm_gt'
  exact hm_gt'
  refine ⟨j, hj_lt_n, hj_cold, hj1_hot, ?_⟩
  let f : ℝ → ℝ := fun β ↦ A β (2 ^ (j + 1) * M)
  have hf_diff : Differentiable ℝ f := hA_diff (2 ^ (j + 1) * M)
  have hf_cont : Continuous f := hf_diff.continuous
  set x₀ : ℝ := twoLoopOrbit c₁ x j
  set y₀ : ℝ := twoLoopOrbit c₁ x (j + 1)
  have hx₀_lt_y₀ : x₀ < y₀ := twoLoopOrbit_strictMono_step hc₁ (hK_pos x hxK) j
  have hfy₀ : 1 / 80 < f y₀ := hj1_hot
  have hfx₀ : f x₀ ≤ 1 / 160
  have hcold_j : A x₀ (2 ^ j * M) ≤ 1 / 80 := hj_cold j le_rfl
  have hsq : (A x₀ (2 ^ j * M)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ (hA_nn x₀ (2 ^ j * M)) hcold_j 2
  have hpow : 2 ^ (j + 1) * M = 2 * (2 ^ j * M)
  ring
  have h1 := hA_doub40 x₀ (2 ^ j * M) (by linarith)
  dsimp [f]
  rw [hpow]
  linarith [h1, hsq, show (40 : ℝ) * (1 / 80) ^ 2 = 1 / 160 by norm_num]
  let S_hi : Set ℝ := { t ∈ Set.Icc x₀ y₀ | 1 / 80 ≤ f t }
  have hS_hi_closed : IsClosed S_hi := isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
  have hS_hi_ne : S_hi.Nonempty := ⟨y₀, ⟨hx₀_lt_y₀.le, le_rfl⟩, hj1_hot.le⟩
  have hS_hi_bdd : BddBelow S_hi := ⟨x₀, fun t ht ↦ ht.1.1⟩
  set t_hi : ℝ := sInf S_hi
  have ht_hi_mem : t_hi ∈ S_hi := hS_hi_closed.csInf_mem hS_hi_ne hS_hi_bdd
  have ht_hi_lt_y₀ : t_hi < y₀
  rcases ht_hi_mem.1.2.eq_or_lt with heq | hlt
  exfalso
  have hivt := intermediate_value_Icc hx₀_lt_y₀.le hf_cont.continuousOn (⟨by linarith, hj1_hot.le⟩ : (1 / 80 : ℝ) ∈ Set.Icc (f x₀) (f y₀))
  rcases hivt with ⟨t, htIcc, hft⟩
  have ht_le : t_hi ≤ t := csInf_le hS_hi_bdd ⟨htIcc, hft.ge⟩
  have ht_eq : t = y₀ := le_antisymm htIcc.2 (heq ▸ ht_le)
  rw [ht_eq] at hft
  linarith
  exact hlt
  have hft_hi : f t_hi = 1 / 80
  rcases ht_hi_mem.2.eq_or_lt with heq | hgt
  exact heq.symm
  exfalso
  have hivt := intermediate_value_Icc ht_hi_mem.1.1 hf_cont.continuousOn (⟨by linarith, hgt.le⟩ : (1 / 80 : ℝ) ∈ Set.Icc (f x₀) (f t_hi))
  rcases hivt with ⟨t, htIcc, hft⟩
  have hle : t_hi ≤ t := csInf_le hS_hi_bdd ⟨⟨htIcc.1, htIcc.2.trans ht_hi_mem.1.2⟩, hft.ge⟩
  have heq : t = t_hi := le_antisymm htIcc.2 hle
  rw [heq] at hft
  linarith
  let S_lo : Set ℝ := { t ∈ Set.Icc x₀ t_hi | f t ≤ 1 / 160 }
  have hS_lo_closed : IsClosed S_lo := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hS_lo_ne : S_lo.Nonempty := ⟨x₀, ⟨le_rfl, ht_hi_mem.1.1⟩, hfx₀⟩
  have hS_lo_bdd : BddAbove S_lo := ⟨t_hi, fun t ht ↦ ht.1.2⟩
  set t_lo : ℝ := sSup S_lo
  have ht_lo_mem : t_lo ∈ S_lo := hS_lo_closed.csSup_mem hS_lo_ne hS_lo_bdd
  have ht_lo_lt_hi : t_lo < t_hi
  rcases ht_lo_mem.1.2.eq_or_lt with heq | hlt
  exfalso
  have h160 : f t_lo ≤ 1 / 160 := ht_lo_mem.2
  rw [heq, hft_hi] at h160
  norm_num at h160
  exact hlt
  have hft_lo : f t_lo = 1 / 160
  rcases ht_lo_mem.2.eq_or_lt with heq | hlt
  exact heq
  exfalso
  have hivt := intermediate_value_Icc ht_lo_lt_hi.le hf_cont.continuousOn (⟨hlt.le, by linarith⟩ : (1 / 160 : ℝ) ∈ Set.Icc (f t_lo) (f t_hi))
  rcases hivt with ⟨t, htIcc, hft⟩
  have hle : t ≤ t_lo := le_csSup hS_lo_bdd ⟨⟨ht_lo_mem.1.1.trans htIcc.1, htIcc.2⟩, hft.le⟩
  have heq : t = t_lo := le_antisymm hle htIcc.1
  rw [heq] at hft
  linarith
  obtain ⟨z, hz_mem, hz_deriv⟩ := exists_deriv_eq_slope f ht_lo_lt_hi hf_cont.continuousOn (fun t _ ↦ (hf_diff t).differentiableWithinAt)
  have hz_Ioo : z ∈ Set.Ioo x₀ y₀ := ⟨lt_of_le_of_lt ht_lo_mem.1.1 hz_mem.1, lt_trans hz_mem.2 ht_hi_lt_y₀⟩
  have hfz_lo : 1 / 160 < f z
  by_contra hle
  push Not at hle
  have h1 : z ≤ t_lo := le_csSup hS_lo_bdd ⟨⟨ht_lo_mem.1.1.trans hz_mem.1.le, hz_mem.2.le⟩, hle⟩
  linarith [hz_mem.1]
  have hfz_hi : f z < 1 / 80
  by_contra hle
  push Not at hle
  have h1 : t_hi ≤ z := csInf_le hS_hi_bdd ⟨⟨hz_Ioo.1.le, hz_Ioo.2.le⟩, hle⟩
  linarith [hz_mem.2]
  have hslope_gt : 1 / 160 < (y₀ - x₀) * deriv f z
  rw [hz_deriv, hft_hi, hft_lo]
  have hsub : (1 / 80 : ℝ) - 1 / 160 = 1 / 160
  norm_num
  rw [hsub]
  have hlen_pos : 0 < t_hi - t_lo := sub_pos.mpr ht_lo_lt_hi
  have hlen_lt : t_hi - t_lo < y₀ - x₀
  linarith [ht_lo_mem.1.1, ht_hi_lt_y₀]
  have h1 : (t_hi - t_lo) * ((1 / 160 : ℝ) / (t_hi - t_lo)) < (y₀ - x₀) * ((1 / 160 : ℝ) / (t_hi - t_lo)) := mul_lt_mul_of_pos_right hlen_lt (div_pos (by norm_num) hlen_pos)
  rwa [mul_div_cancel₀ _ hlen_pos.ne'] at h1
  exact ⟨z, hz_Ioo, hfz_lo, hfz_hi, hslope_gt⟩
end EquivalenceWeb

/-! ## Section 3 (`CO3`). The length of the boxes along the orbit, and what a cold orbit gives -/

section PhysicalConsequences

/-- The two-loop spacing `(y / c₁) ^ (51 / 121) * exp (-y / c₁)`. -/
def twoLoopSpacing (c₁ y : ℝ) : ℝ := (y / c₁) ^ (51 / 121 : ℝ) * Real.exp (-y / c₁)

/-- **`CO3a` (`twoLoopOrbit_explicit_schedule`).** For `c₁ > 0` and `x > 0` there are `m₀`, `β₀ ≥ 2 c₁` and `δ` with `δ k ≥ -c₁`, `δ k → 0` and `twoLoopOrbit c₁ x (m₀ + k) = β₀ + k (c₁ log 2) + (51 / 121) c₁ log (β₀ / c₁ + k log 2) + δ k` for every `k`. -/
theorem twoLoopOrbit_explicit_schedule {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) : ∃ (m₀ : ℕ) (β₀ : ℝ) (δ : ℕ → ℝ), 2 * c₁ ≤ β₀ ∧ (∀ k, -c₁ ≤ δ k) ∧ Tendsto δ atTop (nhds 0) ∧ ∀ k : ℕ, twoLoopOrbit c₁ x (m₀ + k) = β₀ + (k : ℝ) * (c₁ * Real.log 2) + (51 / 121 : ℝ) * c₁ * Real.log (β₀ / c₁ + (k : ℝ) * Real.log 2) + δ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 0 < c₁ * Real.log 2 := mul_pos hc₁ hlog2
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (c₁ / (c₁ * Real.log 2))
  have hj₀' : c₁ ≤ (j₀ : ℝ) * (c₁ * Real.log 2) := ((div_lt_iff₀ ha).mp hj₀).le
  have hy_ge : ∀ m : ℕ, c₁ ≤ twoLoopOrbit c₁ x (j₀ + m)
  intro m
  have h1 := twoLoopOrbit_ge_linear hc₁ hx (j₀ + m)
  have h2 : (j₀ : ℝ) * (c₁ * Real.log 2) ≤ ((j₀ + m : ℕ) : ℝ) * (c₁ * Real.log 2)
  refine mul_le_mul_of_nonneg_right ?_ ha.le
  exact_mod_cast Nat.le_add_right j₀ m
  linarith
  have hstep : ∀ m : ℕ, |twoLoopOrbit c₁ x (j₀ + (m + 1)) - (twoLoopOrbit c₁ x (j₀ + m) + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x (j₀ + m))| ≤ (0 : ℝ)
  intro m
  have hs : twoLoopOrbit c₁ x (j₀ + (m + 1)) = twoLoopOrbit c₁ x (j₀ + m) + c₁ * Real.log 2 + (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / twoLoopOrbit c₁ x (j₀ + m) := twoLoopOrbit_succ c₁ x (j₀ + m)
  rw [hs, sub_self, abs_zero]
  obtain ⟨m₀, β₀, δ, hβ₀, hδ, hδ0, hsched⟩ := Aperanton.HardPartsProved4D.twoLoop_summable_to_explicit_schedule hc₁ (y := fun m ↦ twoLoopOrbit c₁ x (j₀ + m)) (err := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl) summable_zero hy_ge hstep
  refine ⟨j₀ + m₀, β₀, δ, hβ₀, hδ, hδ0, fun k ↦ ?_⟩
  rw [Nat.add_assoc]
  exact hsched k

/-- **`CO3b` (`twoLoop_physical_length_converges`).** For `c₁ > 0` and `x > 0`, `2 ^ j * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j)` tends to a positive number as `j → ∞`. -/
theorem twoLoop_physical_length_converges {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) : ∃ ℓ_star : ℝ, 0 < ℓ_star ∧ Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j)) atTop (nhds ℓ_star) := by
  obtain ⟨m₀, β₀, δ, hβ₀, _, hδ_zero, hsched⟩ := twoLoopOrbit_explicit_schedule hc₁ hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set ℓ_star : ℝ := (2 : ℝ) ^ m₀ * Real.exp (-β₀ / c₁)
  have hℓ_pos : 0 < ℓ_star
  positivity
  refine ⟨ℓ_star, hℓ_pos, ?_⟩
  rw [← tendsto_add_atTop_iff_nat m₀]
  let s : ℕ → ℝ := fun k ↦ β₀ / c₁ + (k : ℝ) * Real.log 2
  have hs_pos : ∀ k : ℕ, 0 < s k
  intro k
  dsimp [s]
  have : 0 < β₀ / c₁ := div_pos (by linarith) hc₁
  have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
  linarith
  have hs_top : Tendsto s atTop atTop := Filter.tendsto_atTop_add_const_left _ (β₀ / c₁) (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
  have hrewrite : ∀ k : ℕ, (2 : ℝ) ^ (m₀ + k) * twoLoopSpacing c₁ (twoLoopOrbit c₁ x (m₀ + k)) = ℓ_star * ((twoLoopOrbit c₁ x (m₀ + k) / c₁) / s k) ^ (51 / 121 : ℝ) * Real.exp (-δ k / c₁)
  intro k
  unfold twoLoopSpacing
  have hy_pos : 0 < twoLoopOrbit c₁ x (m₀ + k) / c₁ := div_pos (twoLoopOrbit_pos hc₁ hx (m₀ + k)) hc₁
  have hexp_split : Real.exp (-(twoLoopOrbit c₁ x (m₀ + k)) / c₁) = Real.exp (-β₀ / c₁) * ((2 : ℝ) ^ k)⁻¹ * (s k) ^ (-(51 / 121 : ℝ)) * Real.exp (-δ k / c₁)
  rw [hsched k]
  have harg : -(β₀ + (k : ℝ) * (c₁ * Real.log 2) + (51 / 121 : ℝ) * c₁ * Real.log (s k) + δ k) / c₁ = (-β₀ / c₁) + (-((k : ℝ) * Real.log 2)) + (-(51 / 121 : ℝ) * Real.log (s k)) + (-δ k / c₁)
  field_simp [hc₁.ne']
  ring
  rw [harg, Real.exp_add, Real.exp_add, Real.exp_add]
  have h2k : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsr : Real.exp (-(51 / 121 : ℝ) * Real.log (s k)) = (s k) ^ (-(51 / 121 : ℝ))
  rw [Real.rpow_def_of_pos (hs_pos k), mul_comm]
  rw [h2k, hsr]
  rw [hexp_split, pow_add, Real.div_rpow hy_pos.le (hs_pos k).le, Real.rpow_neg (hs_pos k).le, div_eq_mul_inv]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0
  positivity
  dsimp [ℓ_star]
  field_simp [h2k_ne]
  have hw : ∀ k : ℕ, twoLoopOrbit c₁ x (m₀ + k) / c₁ = s k + (51 / 121 : ℝ) * Real.log (s k) + δ k / c₁
  intro k
  rw [hsched k]
  have hgen : ∀ X d : ℝ, (β₀ + (k : ℝ) * (c₁ * Real.log 2) + (51 / 121 : ℝ) * c₁ * X + d) / c₁ = (β₀ / c₁ + (k : ℝ) * Real.log 2) + (51 / 121 : ℝ) * X + d / c₁
  intro X d
  field_simp [hc₁.ne']
  exact hgen (Real.log (s k)) (δ k)
  have hrat_eq : ∀ k : ℕ, (twoLoopOrbit c₁ x (m₀ + k) / c₁) / s k = 1 + (51 / 121 : ℝ) * (Real.log (s k) / s k) + (δ k / c₁) / s k
  intro k
  rw [hw k]
  have hgen : ∀ S X e : ℝ, S ≠ 0 → (S + (51 / 121 : ℝ) * X + e) / S = 1 + (51 / 121 : ℝ) * (X / S) + e / S
  intro S X e hS
  rw [add_div, add_div, div_self hS, mul_div_assoc]
  exact hgen (s k) (Real.log (s k)) (δ k / c₁) (hs_pos k).ne'
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (s k) / s k) atTop (nhds 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs_top
  have hδ_c : Tendsto (fun k : ℕ ↦ δ k / c₁) atTop (nhds (0 / c₁)) := hδ_zero.div_const c₁
  rw [zero_div] at hδ_c
  have hδ_div : Tendsto (fun k : ℕ ↦ (δ k / c₁) / s k) atTop (nhds 0) := hδ_c.div_atTop hs_top
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hsum : Tendsto (fun k : ℕ ↦ 1 + (51 / 121 : ℝ) * (Real.log (s k) / s k) + (δ k / c₁) / s k) atTop (nhds (1 + (51 / 121 : ℝ) * 0 + 0)) := (hc1.add (hlog_div.const_mul (51 / 121 : ℝ))).add hδ_div
  rw [mul_zero, add_zero, add_zero] at hsum
  have hrat_lim : Tendsto (fun k : ℕ ↦ (twoLoopOrbit c₁ x (m₀ + k) / c₁) / s k) atTop (nhds 1)
  refine hsum.congr fun k ↦ ?_
  exact (hrat_eq k).symm
  have hrpow_lim : Tendsto (fun k : ℕ ↦ ((twoLoopOrbit c₁ x (m₀ + k) / c₁) / s k) ^ (51 / 121 : ℝ)) atTop (nhds ((1 : ℝ) ^ (51 / 121 : ℝ))) := (Real.continuousAt_rpow_const 1 (51 / 121 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hrat_lim
  rw [Real.one_rpow] at hrpow_lim
  have hneg : Tendsto (fun k : ℕ ↦ -δ k / c₁) atTop (nhds (-0 / c₁)) := hδ_zero.neg.div_const c₁
  rw [neg_zero, zero_div] at hneg
  have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-δ k / c₁)) atTop (nhds (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hneg
  rw [Real.exp_zero] at hexp_lim
  have hconst : Tendsto (fun _ : ℕ ↦ ℓ_star) atTop (nhds ℓ_star) := tendsto_const_nhds
  have hprod : Tendsto (fun k : ℕ ↦ ℓ_star * ((twoLoopOrbit c₁ x (m₀ + k) / c₁) / s k) ^ (51 / 121 : ℝ) * Real.exp (-δ k / c₁)) atTop (nhds (ℓ_star * 1 * 1)) := (hconst.mul hrpow_lim).mul hexp_lim
  rw [mul_one, mul_one] at hprod
  refine hprod.congr fun k ↦ ?_
  rw [Nat.add_comm k m₀]
  exact (hrewrite k).symm

/-- **`CO3c` (`doubly_exp_coldness_along_orbit`).** If `A ≥ 0`, `A β (2 N) ≤ 68 (A β N)²` where `A β N ≤ 1 / 80`, and the orbit from `x` is cold, then `A (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M) ≤ (1 / 68) (17 / 20) ^ (2 ^ r)` for all `j`, `r`. -/
theorem doubly_exp_coldness_along_orbit {A : ℝ → ℕ → ℝ} (hA_nn : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N) (hA_doub68 : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 80 → A β (2 * N) ≤ 68 * (A β N) ^ 2) {c₁ x : ℝ} {M : ℕ} (hcold : ColdAlongTheOrbit A c₁ M x) (j r : ℕ) : A (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r) := by
  induction' r with r ih
  have h := hcold j
  unfold orbitReading at h
  norm_num at h ⊢
  linarith
  have hle1 : (17 / 20 : ℝ) ^ (2 ^ r) ≤ 17 / 20
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
  simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 17 / 20) (by norm_num : (17 / 20 : ℝ) ≤ 1) h1
  have hcold_r : A (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M) ≤ 1 / 80
  linarith [ih, hle1]
  have hdoub := hA_doub68 (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M) hcold_r
  have hpow : 2 ^ (j + (r + 1)) * M = 2 * (2 ^ (j + r) * M)
  rw [← Nat.add_assoc, pow_succ]
  ring
  rw [hpow]
  have hsq := pow_le_pow_left₀ (hA_nn _ _) ih 2
  refine (calc A (twoLoopOrbit c₁ x j) (2 * (2 ^ (j + r) * M)) ≤ 68 * (A (twoLoopOrbit c₁ x j) (2 ^ (j + r) * M)) ^ 2 := hdoub
      _ ≤ 68 * ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ (r + 1)) := ?_)
  rw [mul_pow, ← pow_mul, pow_succ]
  ring

/-- **`CO3d` (`unboundedCold_of_coldAlongTheOrbit`).** A cold orbit with `c₁ > 0`, `x > 0`, `M ≥ 1` gives, for every `B`, a coupling `y ≥ B` and a side `N ≥ 1` with `A y N ≤ 1 / 80`. -/
theorem unboundedCold_of_coldAlongTheOrbit {A : ℝ → ℕ → ℝ} {c₁ x : ℝ} {M : ℕ} (hc₁ : 0 < c₁) (hx : 0 < x) (hM : 1 ≤ M) (hcold : ColdAlongTheOrbit A c₁ M x) : ∀ B : ℝ, ∃ y : ℝ, B ≤ y ∧ ∃ N : ℕ, 1 ≤ N ∧ A y N ≤ 1 / 80 := by
  intro B
  obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp (twoLoopOrbit_tendsto_atTop hc₁ hx) B).exists
  exact ⟨twoLoopOrbit c₁ x j, hj, 2 ^ j * M, Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos j) (by omega)).ne', hcold j⟩
end PhysicalConsequences

/-! ## Section 4 (`CO4`). A model with a cold orbit, and a case with none -/

section Controls

/-- The model `(1 / 80) * exp (1 - N * twoLoopSpacing c₁ β)`, a function of the side times the two-loop spacing. -/
def asympFreeModelDefect (c₁ β : ℝ) (N : ℕ) : ℝ := (1 / 80 : ℝ) * Real.exp (1 - (N : ℝ) * twoLoopSpacing c₁ β)

/-- **`CO4a` (`existsColdOrbit_asymptotically_free_model`).** For `c₁ > 0` and `x > 0` there is `M ≥ 1` such that the orbit from `x` is cold for the model `asympFreeModelDefect c₁`. -/
theorem existsColdOrbit_asymptotically_free_model {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) : ∃ M : ℕ, 1 ≤ M ∧ ColdAlongTheOrbit (asympFreeModelDefect c₁) c₁ M x := by
  obtain ⟨ℓ_star, hℓ_pos, hℓ_lim⟩ := twoLoop_physical_length_converges hc₁ hx
  let f : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j)
  have hf_pos : ∀ j : ℕ, 0 < f j
  intro j
  dsimp [f, twoLoopSpacing]
  have hy : 0 < twoLoopOrbit c₁ x j / c₁ := div_pos (twoLoopOrbit_pos hc₁ hx j) hc₁
  exact mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hℓ_lim.eventually (lt_mem_nhds (by linarith : ℓ_star / 2 < ℓ_star)))
  have hne : (Finset.range (J + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image (Finset.range (J + 1)) f hne
  set c_min : ℝ := min (ℓ_star / 2) (f j₀)
  have hc_min_pos : 0 < c_min := lt_min (by positivity) (hf_pos j₀)
  have hf_ge : ∀ j : ℕ, c_min ≤ f j
  intro j
  by_cases hj : j < J + 1
  exact (min_le_right _ _).trans (hj₀_min j (Finset.mem_range.mpr hj))
  exact (min_le_left _ _).trans (hJ j (by omega)).le
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / c_min))
  have hM1 : 1 ≤ M
  have : (1 : ℝ) < (M : ℝ) := (le_max_left 1 (1 / c_min)).trans_lt hM
  exact_mod_cast this.le
  refine ⟨M, hM1, fun j ↦ ?_⟩
  unfold orbitReading asympFreeModelDefect
  have h1_le : 1 ≤ ((2 ^ j * M : ℕ) : ℝ) * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j)
  have hM_ge : 1 / c_min ≤ (M : ℝ) := ((le_max_right 1 (1 / c_min)).trans_lt hM).le
  have hprod : ((2 ^ j * M : ℕ) : ℝ) * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j) = (M : ℝ) * f j
  dsimp [f]
  push_cast
  ring
  rw [hprod]
  refine (calc (1 : ℝ) = (1 / c_min) * c_min := (one_div_mul_cancel hc_min_pos.ne').symm
      _ ≤ (M : ℝ) * f j := mul_le_mul hM_ge (hf_ge j) hc_min_pos.le (by positivity))
  have hexp_le : Real.exp (1 - ((2 ^ j * M : ℕ) : ℝ) * twoLoopSpacing c₁ (twoLoopOrbit c₁ x j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- **`CO4b` (`not_coldAlongTheOrbit_of_terminal_hot_cutoff`).** If `1 / 80 < A β N` for every `β ≥ β_c` and every `N ≥ 1`, then no `c₁ > 0`, `x > 0`, `M ≥ 1` have a cold orbit. -/
theorem not_coldAlongTheOrbit_of_terminal_hot_cutoff {A : ℝ → ℕ → ℝ} {β_c : ℝ} (hhot : ∀ β : ℝ, β_c ≤ β → ∀ N : ℕ, 1 ≤ N → 1 / 80 < A β N) {c₁ x : ℝ} (hc₁ : 0 < c₁) (hx : 0 < x) {M : ℕ} (hM : 1 ≤ M) : ¬ ColdAlongTheOrbit A c₁ M x := by
  intro hcold
  obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp (twoLoopOrbit_tendsto_atTop hc₁ hx) β_c).exists
  have hN : 1 ≤ 2 ^ j * M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (pow_pos two_pos j) (by omega)).ne'
  exact not_le.mpr (hhot (twoLoopOrbit c₁ x j) hj (2 ^ j * M) hN) (hcold j)
end Controls
end
end Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
