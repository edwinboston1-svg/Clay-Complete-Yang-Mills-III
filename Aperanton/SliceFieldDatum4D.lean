/-
  Aperanton/SliceFieldDatum4D.lean -- the continuum time-axis datum of the time-slice fields, as a
  limit of Wilson expectations.

  For a compact group `G` with a gauge carrier `C`, a spacing `a_UV > 0`, ANY coupling schedule
  `β : ℕ → ℝ` and a base side `M ≥ 1`:
    * the lattice of the rung `m` has the spacing `a_UV / 13^m`, the spatial sides
      `2 · 13^m · M` (the full box of the swap defect at the rung) and the time extent `2 (k + 1)`;
    * a SYMBOL is a physical time window `[c - h, c + h]` and, for every rung, a continuous
      gauge-invariant function of the spatial links of one time slice, bounded uniformly in the
      rung; its lattice image is the Riemann sum over the slices of the window;
    * `Obs` is the polynomial algebra in the symbols; `evLatK m k` is the Wilson expectation
      `ymExpect4D` of the lattice image at the coupling `max (β m) 0`; `evLat m` is its limit along
      the hyperfilter in the time extent (the Wilson state of infinite time extent on the spatial
      torus of the rung); `ev` is the limit of `evLat m` along the hyperfilter in the rung.
  PROVED, with no hypothesis beyond `0 < a_UV` and `M ≠ 0`: `sliceDatum` is a `TimeAxisDatum`
  (normalisation, positivity, reflection invariance, invariance under EVERY real time translation,
  reflection positivity on the observables of positive time); the lattice expectations converge
  to it along the hyperfilter (`tendsto_evLat`), jointly in a translation that converges
  (`tendsto_evLat_shift`).
-/
import Aperanton.WilsonTimeSymmetries4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.SliceFieldDatum4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D

noncomputable section

/-! ## Part 0. Limits along the hyperfilter -/

lemma hyperfilter_le_atTop : ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.hyperfilter_le_cofinite

/-- The limit along the hyperfilter of a pointwise bounded sequence of linear functionals
(`ultrafilter_expectation_cluster_limit`). -/
def hypLim {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) : V →ₗ[ℝ] ℝ :=
  Classical.choose (ultrafilter_expectation_cluster_limit (Filter.hyperfilter ℕ) φ hb).exists

lemma hypLim_tendsto {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) (a : V) :
    Tendsto (fun n ↦ φ n a) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (hypLim φ hb a)) :=
  Classical.choose_spec (ultrafilter_expectation_cluster_limit (Filter.hyperfilter ℕ) φ hb).exists a

lemma hypLim_le {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) {a : V} {c : ℝ}
    (h : ∀ᶠ n in atTop, φ n a ≤ c) : hypLim φ hb a ≤ c :=
  le_of_tendsto (hypLim_tendsto φ hb a) (h.filter_mono hyperfilter_le_atTop)

lemma hypLim_ge {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) {a : V} {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ φ n a) : c ≤ hypLim φ hb a :=
  ge_of_tendsto (hypLim_tendsto φ hb a) (h.filter_mono hyperfilter_le_atTop)

lemma hypLim_abs_le {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) {a : V} {c : ℝ}
    (h : ∀ᶠ n in atTop, |φ n a| ≤ c) : |hypLim φ hb a| ≤ c :=
  abs_le.mpr ⟨hypLim_ge φ hb (h.mono fun _ hn ↦ (abs_le.mp hn).1),
    hypLim_le φ hb (h.mono fun _ hn ↦ (abs_le.mp hn).2)⟩

lemma hypLim_abs_sub_le {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) {a b : V} {c : ℝ}
    (h : ∀ᶠ n in atTop, |φ n a - φ n b| ≤ c) :
    |hypLim φ hb a - hypLim φ hb b| ≤ c :=
  le_of_tendsto ((hypLim_tendsto φ hb a).sub (hypLim_tendsto φ hb b)).abs
    (h.filter_mono hyperfilter_le_atTop)

lemma hypLim_congr {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) {a b : V}
    (h : ∀ n, φ n a = φ n b) : hypLim φ hb a = hypLim φ hb b := by
  have h1 := hypLim_tendsto φ hb a
  have h2 := hypLim_tendsto φ hb b
  have hfun : (fun n ↦ φ n a) = fun n ↦ φ n b := funext h
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

lemma hypLim_eq_of_tendsto_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hb : ∀ a : V, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |φ n a| ≤ B) {a b : V}
    (h : Tendsto (fun n ↦ φ n a - φ n b) atTop (𝓝 0)) : hypLim φ hb a = hypLim φ hb b := by
  have h1 := (hypLim_tendsto φ hb a).sub (hypLim_tendsto φ hb b)
  have h2 := h.mono_left hyperfilter_le_atTop
  have h3 := tendsto_nhds_unique h1 h2
  linarith

/-! ## Part 1. Window sums: the integers `n` with `c - h ≤ a n ≤ c + h` -/

/-- The sum of `g` over the integers `n` with `c - h ≤ a * n ≤ c + h` (for `0 < a`). -/
def wsum (a c h : ℝ) (g : ℤ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico ⌈(c - h) / a⌉ (⌊(c + h) / a⌋ + 1), g n

lemma mem_win {a c h : ℝ} (ha : 0 < a) (n : ℤ) :
    n ∈ Finset.Ico ⌈(c - h) / a⌉ (⌊(c + h) / a⌋ + 1) ↔ c - h ≤ a * n ∧ a * n ≤ c + h := by
  rw [Finset.mem_Ico, Int.lt_add_one_iff, Int.ceil_le, Int.le_floor, div_le_iff₀ ha,
    le_div_iff₀ ha, mul_comm (n : ℝ) a]

lemma wsum_congr {a c h : ℝ} (ha : 0 < a) {g g' : ℤ → ℝ}
    (hg : ∀ n : ℤ, c - h ≤ a * n → a * n ≤ c + h → g n = g' n) :
    wsum a c h g = wsum a c h g' := by
  unfold wsum
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨h1, h2⟩ := (mem_win ha n).mp hn
  exact hg n h1 h2

lemma wsum_neg {a c h : ℝ} (ha : 0 < a) (g : ℤ → ℝ) :
    wsum a (-c) h g = wsum a c h (fun n ↦ g (-n)) := by
  unfold wsum
  refine Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := (mem_win ha n).mp hn
    refine (mem_win ha (-n)).mpr ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · intro n hn
    obtain ⟨h1, h2⟩ := (mem_win ha n).mp hn
    refine (mem_win ha (-n)).mpr ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · intro n _; exact neg_neg n
  · intro n _; exact neg_neg n
  · intro n _; simp

lemma wsum_shift {a c h : ℝ} (ha : 0 < a) (g : ℤ → ℝ) (j : ℤ) :
    wsum a (c + a * j) h g = wsum a c h (fun n ↦ g (n + j)) := by
  unfold wsum
  refine Finset.sum_nbij' (fun n ↦ n - j) (fun n ↦ n + j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := (mem_win ha n).mp hn
    refine (mem_win ha (n - j)).mpr ⟨?_, ?_⟩
    · push_cast; linarith [mul_sub a (n : ℝ) (j : ℝ)]
    · push_cast; linarith [mul_sub a (n : ℝ) (j : ℝ)]
  · intro n hn
    obtain ⟨h1, h2⟩ := (mem_win ha n).mp hn
    refine (mem_win ha (n + j)).mpr ⟨?_, ?_⟩
    · push_cast; linarith [mul_add a (n : ℝ) (j : ℝ)]
    · push_cast; linarith [mul_add a (n : ℝ) (j : ℝ)]
  · intro n _; exact sub_add_cancel n j
  · intro n _; exact add_sub_cancel_right n j
  · intro n _; simp

lemma abs_sum_Ico_le (g : ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) {u v : ℤ} (huv : u ≤ v) :
    |∑ n ∈ Finset.Ico u v, g n| ≤ B * ((v : ℝ) - u) := by
  have hcard : ((Finset.Ico u v).card : ℝ) = (v : ℝ) - u := by
    rw [Int.card_Ico]
    have h0 : 0 ≤ v - u := by omega
    have h1 : (((v - u).toNat : ℕ) : ℤ) = v - u := Int.toNat_of_nonneg h0
    have h2 : (((v - u).toNat : ℕ) : ℝ) = ((v - u : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]
    push_cast
    ring
  calc |∑ n ∈ Finset.Ico u v, g n| ≤ ∑ n ∈ Finset.Ico u v, |g n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ico u v, B := Finset.sum_le_sum fun n _ ↦ hB n
    _ = B * ((v : ℝ) - u) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

lemma sum_Ico_split (g : ℤ → ℝ) {b u v : ℤ} (hbu : b ≤ u) (huv : u ≤ v) :
    ∑ n ∈ Finset.Ico b v, g n = ∑ n ∈ Finset.Ico b u, g n + ∑ n ∈ Finset.Ico u v, g n := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive b u v),
    Finset.Ico_union_Ico_eq_Ico hbu huv]

lemma abs_sum_Ico_sub_le (g : ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) {b u v : ℤ}
    (hbu : b ≤ u) (hbv : b ≤ v) :
    |∑ n ∈ Finset.Ico b u, g n - ∑ n ∈ Finset.Ico b v, g n| ≤ B * |(u : ℝ) - v| := by
  rcases le_total u v with huv | hvu
  · rw [sum_Ico_split g hbu huv]
    have h := abs_sum_Ico_le g hB huv
    have hle : (u : ℝ) ≤ v := by exact_mod_cast huv
    have habs : |(u : ℝ) - v| = (v : ℝ) - u := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    rw [habs]
    have e : ∑ n ∈ Finset.Ico b u, g n -
        (∑ n ∈ Finset.Ico b u, g n + ∑ n ∈ Finset.Ico u v, g n) =
        -∑ n ∈ Finset.Ico u v, g n := by ring
    rw [e, abs_neg]
    exact h
  · rw [sum_Ico_split g hbv hvu]
    have h := abs_sum_Ico_le g hB hvu
    have hle : (v : ℝ) ≤ u := by exact_mod_cast hvu
    have habs : |(u : ℝ) - v| = (u : ℝ) - v := abs_of_nonneg (by linarith)
    rw [habs]
    have e : ∑ n ∈ Finset.Ico b v, g n + ∑ n ∈ Finset.Ico v u, g n -
        ∑ n ∈ Finset.Ico b v, g n = ∑ n ∈ Finset.Ico v u, g n := by ring
    rw [e]
    exact h

lemma win_ends {a c h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    ⌈(c - h) / a⌉ ≤ ⌊(c + h) / a⌋ + 1 := by
  have h1 : (⌈(c - h) / a⌉ : ℝ) < (c - h) / a + 1 := Int.ceil_lt_add_one _
  have h2 : (c + h) / a < (⌊(c + h) / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (c - h) / a ≤ (c + h) / a := by
    rw [div_le_div_iff_of_pos_right ha]
    linarith
  have h4 : (⌈(c - h) / a⌉ : ℝ) < ((⌊(c + h) / a⌋ + 1 + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h5 : ⌈(c - h) / a⌉ < ⌊(c + h) / a⌋ + 1 + 1 := by exact_mod_cast h4
  omega

lemma abs_mul_wsum_le {a c h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (g : ℤ → ℝ) {B : ℝ}
    (hB : ∀ n, |g n| ≤ B) :
    |a * wsum a c h g| ≤ (2 * h + a) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have h1 : |wsum a c h g| ≤
      B * (((⌊(c + h) / a⌋ + 1 : ℤ) : ℝ) - (⌈(c - h) / a⌉ : ℝ)) :=
    abs_sum_Ico_le g hB (win_ends ha hh)
  have hp : (c - h) / a ≤ (⌈(c - h) / a⌉ : ℝ) := Int.le_ceil _
  have hq : (⌊(c + h) / a⌋ : ℝ) ≤ (c + h) / a := Int.floor_le _
  have hdiff : (c + h) / a - (c - h) / a = 2 * h / a := by
    field_simp
    ring
  have hcnt : ((⌊(c + h) / a⌋ + 1 : ℤ) : ℝ) - (⌈(c - h) / a⌉ : ℝ) ≤ 2 * h / a + 1 := by
    push_cast
    linarith
  rw [abs_mul, abs_of_pos ha]
  calc a * |wsum a c h g|
      ≤ a * (B * (((⌊(c + h) / a⌋ + 1 : ℤ) : ℝ) - (⌈(c - h) / a⌉ : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 ha.le
    _ ≤ a * (B * (2 * h / a + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcnt hB0) ha.le
    _ = (2 * h + a) * B := by
        field_simp

lemma abs_ceil_sub_ceil_le (x y : ℝ) : |((⌈x⌉ : ℤ) : ℝ) - ((⌈y⌉ : ℤ) : ℝ)| ≤ |x - y| + 1 := by
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  have h3 := Int.le_ceil y
  have h4 := Int.ceil_lt_add_one y
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (x - y)]
  · linarith [le_abs_self (x - y)]

lemma abs_floor_sub_floor_le (x y : ℝ) : |((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ)| ≤ |x - y| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (x - y)]
  · linarith [le_abs_self (x - y)]

lemma abs_mul_wsum_sub_le {a c c' h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (g : ℤ → ℝ) {B : ℝ}
    (hB : ∀ n, |g n| ≤ B) :
    |a * wsum a c h g - a * wsum a c' h g| ≤ 2 * B * (|c - c'| + a) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hpq : ⌈(c - h) / a⌉ ≤ ⌊(c + h) / a⌋ + 1 := win_ends ha hh
  have hpq' : ⌈(c' - h) / a⌉ ≤ ⌊(c' + h) / a⌋ + 1 := win_ends ha hh
  set p := ⌈(c - h) / a⌉ with hp
  set q := ⌊(c + h) / a⌋ + 1 with hq
  set p' := ⌈(c' - h) / a⌉ with hp'
  set q' := ⌊(c' + h) / a⌋ + 1 with hq'
  set b := min p p' with hb
  have hbp : b ≤ p := min_le_left _ _
  have hbp' : b ≤ p' := min_le_right _ _
  have e1 : wsum a c h g = ∑ n ∈ Finset.Ico b q, g n - ∑ n ∈ Finset.Ico b p, g n := by
    have := sum_Ico_split g hbp hpq
    unfold wsum
    linarith
  have e2 : wsum a c' h g = ∑ n ∈ Finset.Ico b q', g n - ∑ n ∈ Finset.Ico b p', g n := by
    have := sum_Ico_split g hbp' hpq'
    unfold wsum
    linarith
  have d1 := abs_sum_Ico_sub_le g hB (hbp.trans hpq) (hbp'.trans hpq')
  have d2 := abs_sum_Ico_sub_le g hB hbp hbp'
  have hxy : |(c - h) / a - (c' - h) / a| = |c - c'| / a := by
    have : (c - h) / a - (c' - h) / a = (c - c') / a := by ring
    rw [this, abs_div, abs_of_pos ha]
  have hxy' : |(c + h) / a - (c' + h) / a| = |c - c'| / a := by
    have : (c + h) / a - (c' + h) / a = (c - c') / a := by ring
    rw [this, abs_div, abs_of_pos ha]
  have hpp : |(p : ℝ) - p'| ≤ |c - c'| / a + 1 := by
    have := abs_ceil_sub_ceil_le ((c - h) / a) ((c' - h) / a)
    rwa [hxy] at this
  have hqq : |(q : ℝ) - q'| ≤ |c - c'| / a + 1 := by
    have := abs_floor_sub_floor_le ((c + h) / a) ((c' + h) / a)
    rw [hxy'] at this
    have e : (q : ℝ) - q' = ((⌊(c + h) / a⌋ : ℤ) : ℝ) - ((⌊(c' + h) / a⌋ : ℤ) : ℝ) := by
      rw [hq, hq']
      push_cast
      ring
    rwa [e]
  have hmain : |wsum a c h g - wsum a c' h g| ≤ 2 * B * (|c - c'| / a + 1) := by
    rw [e1, e2]
    have e : ∑ n ∈ Finset.Ico b q, g n - ∑ n ∈ Finset.Ico b p, g n -
        (∑ n ∈ Finset.Ico b q', g n - ∑ n ∈ Finset.Ico b p', g n) =
        (∑ n ∈ Finset.Ico b q, g n - ∑ n ∈ Finset.Ico b q', g n) -
          (∑ n ∈ Finset.Ico b p, g n - ∑ n ∈ Finset.Ico b p', g n) := by ring
    rw [e]
    have t1 := abs_sub (∑ n ∈ Finset.Ico b q, g n - ∑ n ∈ Finset.Ico b q', g n)
      (∑ n ∈ Finset.Ico b p, g n - ∑ n ∈ Finset.Ico b p', g n)
    have t2 : B * |(q : ℝ) - q'| ≤ B * (|c - c'| / a + 1) := mul_le_mul_of_nonneg_left hqq hB0
    have t3 : B * |(p : ℝ) - p'| ≤ B * (|c - c'| / a + 1) := mul_le_mul_of_nonneg_left hpp hB0
    linarith
  have hfin : a * (2 * B * (|c - c'| / a + 1)) = 2 * B * (|c - c'| + a) := by
    field_simp
  rw [← mul_sub, abs_mul, abs_of_pos ha, ← hfin]
  exact mul_le_mul_of_nonneg_left hmain ha.le

/-! ## Part 2. The symbols and the algebra of observables -/

/-- The spatial sides of the lattice of the rung `m`: the full box `2 · 13^m · M` of the swap
defect at the rung. -/
def spatSides (M m : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * rungN M m

instance instNeZeroSpatSides (M m : ℕ) [NeZero M] (a : Fin 3) : NeZero (spatSides M m a) := by
  refine ⟨?_⟩
  have hM : M ≠ 0 := NeZero.ne M
  simp [spatSides, rungN, hM]

instance instNeZeroTwoMulSucc (k : ℕ) : NeZero (2 * (k + 1)) := ⟨by omega⟩

/-- **A SYMBOL**: a physical time window `[c - h, c + h]` and, for every rung `m`, a continuous
gauge-invariant function `f m` of the spatial links of one time slice of the lattice of the rung,
bounded by `B` uniformly in the rung. -/
structure SliceSym (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) where
  c : ℝ
  h : ℝ
  hh : 0 ≤ h
  f : (m : ℕ) → (Link3D (spatSides M m) → G) → ℝ
  f_cont : ∀ m : ℕ, Continuous (f m)
  f_gauge : ∀ (m : ℕ) (g : Site3D (spatSides M m) → G) (V : Link3D (spatSides M m) → G),
    f m (gauge3D g V) = f m V
  B : ℝ
  f_bound : ∀ (m : ℕ) (V : Link3D (spatSides M m) → G), |f m V| ≤ B

section Symbols

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ}

/-- The symbol translated in time by `t`. -/
def SliceSym.shift (t : ℝ) (σ : SliceSym G M) : SliceSym G M :=
  { σ with c := σ.c + t }

/-- The symbol reflected in time. -/
def SliceSym.refl (σ : SliceSym G M) : SliceSym G M :=
  { σ with c := -σ.c }

/-- A symbol of positive time: its window lies in `[0, ∞)`. -/
def SliceSym.IsPos (σ : SliceSym G M) : Prop := 0 ≤ σ.c - σ.h

lemma SliceSym.B_nonneg (σ : SliceSym G M) : 0 ≤ σ.B :=
  le_trans (abs_nonneg _) (σ.f_bound 0 (fun _ ↦ 1))

lemma SliceSym.shift_zero (σ : SliceSym G M) : σ.shift 0 = σ := by
  cases σ
  simp [SliceSym.shift]

lemma SliceSym.shift_shift (s t : ℝ) (σ : SliceSym G M) :
    (σ.shift t).shift s = σ.shift (s + t) := by
  cases σ
  simp only [SliceSym.shift, SliceSym.mk.injEq, and_true]
  ring

lemma SliceSym.refl_refl (σ : SliceSym G M) : σ.refl.refl = σ := by
  cases σ
  simp [SliceSym.refl]

lemma SliceSym.refl_shift (t : ℝ) (σ : SliceSym G M) :
    (σ.shift t).refl = σ.refl.shift (-t) := by
  cases σ
  simp only [SliceSym.shift, SliceSym.refl, SliceSym.mk.injEq, and_true]
  ring

lemma SliceSym.isPos_shift {t : ℝ} (ht : 0 ≤ t) {σ : SliceSym G M} (hσ : σ.IsPos) :
    (σ.shift t).IsPos := by
  unfold SliceSym.IsPos at hσ ⊢
  show 0 ≤ σ.c + t - σ.h
  linarith

/-- The algebra of observables: the polynomials in the symbols. -/
abbrev Obs (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : Type :=
  MvPolynomial (SliceSym G M) ℝ

/-- The time translation of the observables. -/
def transAlg (t : ℝ) : Obs G M →ₐ[ℝ] Obs G M := MvPolynomial.rename (SliceSym.shift t)

/-- The time reflection of the observables. -/
def reflAlg : Obs G M →ₐ[ℝ] Obs G M := MvPolynomial.rename SliceSym.refl

lemma transAlg_zero (p : Obs G M) : transAlg 0 p = p := by
  have h : (SliceSym.shift (0 : ℝ) : SliceSym G M → SliceSym G M) = id :=
    funext SliceSym.shift_zero
  simp [transAlg, h]

lemma transAlg_add (s t : ℝ) (p : Obs G M) : transAlg (s + t) p = transAlg s (transAlg t p) := by
  have h : (SliceSym.shift s : SliceSym G M → SliceSym G M) ∘ SliceSym.shift t =
      SliceSym.shift (s + t) := funext (SliceSym.shift_shift s t)
  simp only [transAlg, MvPolynomial.rename_rename, h]

lemma reflAlg_reflAlg (p : Obs G M) : reflAlg (reflAlg p) = p := by
  have h : (SliceSym.refl : SliceSym G M → SliceSym G M) ∘ SliceSym.refl = id :=
    funext SliceSym.refl_refl
  simp [reflAlg, MvPolynomial.rename_rename, h]

lemma reflAlg_transAlg (t : ℝ) (p : Obs G M) :
    reflAlg (transAlg t p) = transAlg (-t) (reflAlg p) := by
  have h : (SliceSym.refl : SliceSym G M → SliceSym G M) ∘ SliceSym.shift t =
      SliceSym.shift (-t) ∘ SliceSym.refl := funext (SliceSym.refl_shift t)
  simp only [reflAlg, transAlg, MvPolynomial.rename_rename, h]

/-- The observables of positive time: the polynomials in the symbols of positive time. -/
def posAlg (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : Subalgebra ℝ (Obs G M) :=
  MvPolynomial.supported ℝ {σ : SliceSym G M | σ.IsPos}

lemma transAlg_mem_posAlg {t : ℝ} (ht : 0 ≤ t) {p : Obs G M} (hp : p ∈ posAlg G M) :
    transAlg t p ∈ posAlg G M := by
  classical
  unfold posAlg at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro σ hσ
  have h1 := MvPolynomial.vars_rename (SliceSym.shift t) p hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h1
  exact SliceSym.isPos_shift ht (hp hτ)

end Symbols

/-! ## Part 3. The lattice images -/

/-- The spacing of the rung `m`. -/
def spacing (a_UV : ℝ) (m : ℕ) : ℝ := a_UV / (13 : ℝ) ^ m

lemma spacing_pos {a_UV : ℝ} (ha : 0 < a_UV) (m : ℕ) : 0 < spacing a_UV m := by
  unfold spacing
  positivity

lemma spacing_le {a_UV : ℝ} (ha : 0 < a_UV) (m : ℕ) : spacing a_UV m ≤ a_UV := by
  unfold spacing
  exact div_le_self ha.le (one_le_pow₀ (by norm_num))

lemma tendsto_spacing (a_UV : ℝ) : Tendsto (spacing a_UV) atTop (𝓝 0) := by
  unfold spacing
  have h13 : Tendsto (fun m : ℕ ↦ (13 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact tendsto_const_nhds.div_atTop h13

/-- The lattice of the rung `m` with the time extent `2 (k + 1)`. -/
abbrev latN (M m k : ℕ) : Fin 4 → ℕ := cons4 (2 * (k + 1)) (spatSides M m)

section Images

variable {G : Type} [Group G] [TopologicalSpace G] (a_UV : ℝ) (M m k : ℕ)

/-- The lattice image of a symbol: the Riemann sum over the time slices of its window. -/
def genFn (σ : SliceSym G M) (U : Link4D (latN M m k) → G) : ℝ :=
  spacing a_UV m * wsum (spacing a_UV m) σ.c σ.h
    (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))

/-- The lattice image of an observable. -/
def rep : Obs G M →ₐ[ℝ] ((Link4D (latN M m k) → G) → ℝ) :=
  MvPolynomial.aeval (genFn a_UV M m k)

lemma rep_X (σ : SliceSym G M) :
    rep a_UV M m k (MvPolynomial.X σ) = genFn a_UV M m k σ := by
  simp [rep]

lemma rep_C (a : ℝ) (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (MvPolynomial.C a) U = a := by
  simp [rep]

lemma rep_add (p q : Obs G M) (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (p + q) U = rep a_UV M m k p U + rep a_UV M m k q U := by
  rw [map_add]
  rfl

lemma rep_mul (p q : Obs G M) (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (p * q) U = rep a_UV M m k p U * rep a_UV M m k q U := by
  rw [map_mul]
  rfl

lemma rep_one (U : Link4D (latN M m k) → G) : rep a_UV M m k 1 U = 1 := by
  rw [map_one]
  rfl

lemma continuous_genFn (σ : SliceSym G M) : Continuous (genFn a_UV M m k σ) := by
  unfold genFn wsum
  exact continuous_const.mul
    (continuous_finsetSum _ fun n _ ↦ (σ.f_cont m).comp (continuous_sliceAt _))

lemma continuous_rep (p : Obs G M) : Continuous (rep a_UV M m k p) := by
  refine MvPolynomial.induction_on (motive := fun p ↦ Continuous (rep a_UV M m k p)) p ?_ ?_ ?_
  · intro a
    have h : rep (G := G) a_UV M m k (MvPolynomial.C a) =
        fun _ : Link4D (latN M m k) → G ↦ a :=
      funext fun U ↦ rep_C (G := G) a_UV M m k a U
    rw [h]
    exact continuous_const
  · intro p q hp hq
    have h : rep a_UV M m k (p + q) = fun U ↦ rep a_UV M m k p U + rep a_UV M m k q U :=
      funext fun U ↦ rep_add a_UV M m k p q U
    rw [h]
    exact hp.add hq
  · intro p σ hp
    have h : rep a_UV M m k (p * MvPolynomial.X σ) =
        fun U ↦ rep a_UV M m k p U * genFn a_UV M m k σ U := by
      funext U
      rw [rep_mul, rep_X]
    rw [h]
    exact hp.mul (continuous_genFn a_UV M m k σ)

variable {a_UV}

lemma genFn_refl (ha : 0 < a_UV) (σ : SliceSym G M) (U : Link4D (latN M m k) → G) :
    genFn a_UV M m k σ.refl U = genFn a_UV M m k σ (reflLinkConfig0 U) := by
  unfold genFn
  congr 1
  have h := wsum_neg (c := σ.c) (h := σ.h) (spacing_pos ha m)
    (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))
  have hc : σ.refl.c = -σ.c := rfl
  have hh : σ.refl.h = σ.h := rfl
  have hf : σ.refl.f = σ.f := rfl
  rw [hc, hh, hf, h]
  refine congrArg _ (funext fun n ↦ ?_)
  rw [sliceAt_reflLinkConfig0, Int.cast_neg]

lemma genFn_shift (ha : 0 < a_UV) (σ : SliceSym G M) (j : ℤ) (U : Link4D (latN M m k) → G) :
    genFn a_UV M m k (σ.shift (spacing a_UV m * j)) U =
      genFn a_UV M m k σ (shift0Conf j U) := by
  unfold genFn
  congr 1
  have h := wsum_shift (c := σ.c) (h := σ.h) (spacing_pos ha m)
    (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) j
  have hc : (σ.shift (spacing a_UV m * j)).c = σ.c + spacing a_UV m * j := rfl
  have hh : (σ.shift (spacing a_UV m * j)).h = σ.h := rfl
  have hf : (σ.shift (spacing a_UV m * j)).f = σ.f := rfl
  rw [hc, hh, hf, h]
  refine congrArg _ (funext fun n ↦ ?_)
  rw [sliceAt_shift0Conf, Int.cast_add]

lemma rep_reflAlg (ha : 0 < a_UV) (p : Obs G M) (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (reflAlg p) U = rep a_UV M m k p (reflLinkConfig0 U) := by
  refine MvPolynomial.induction_on (motive := fun p ↦
    rep a_UV M m k (reflAlg p) U = rep a_UV M m k p (reflLinkConfig0 U)) p ?_ ?_ ?_
  · intro a
    simp [reflAlg, rep_C]
  · intro p q hp hq
    rw [map_add, rep_add, rep_add, hp, hq]
  · intro p σ hp
    rw [map_mul, rep_mul, rep_mul, hp]
    congr 1
    have h : reflAlg (MvPolynomial.X σ : Obs G M) = MvPolynomial.X σ.refl := by
      simp [reflAlg]
    rw [h, rep_X, rep_X, genFn_refl M m k ha]

lemma rep_transAlg_lattice (ha : 0 < a_UV) (p : Obs G M) (j : ℤ)
    (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (transAlg (spacing a_UV m * j) p) U =
      rep a_UV M m k p (shift0Conf j U) := by
  refine MvPolynomial.induction_on (motive := fun p ↦
    rep a_UV M m k (transAlg (spacing a_UV m * j) p) U =
      rep a_UV M m k p (shift0Conf j U)) p ?_ ?_ ?_
  · intro a
    simp [transAlg, rep_C]
  · intro p q hp hq
    rw [map_add, rep_add, rep_add, hp, hq]
  · intro p σ hp
    rw [map_mul, rep_mul, rep_mul, hp]
    congr 1
    have h : transAlg (spacing a_UV m * j) (MvPolynomial.X σ : Obs G M) =
        MvPolynomial.X (σ.shift (spacing a_UV m * j)) := by
      simp [transAlg]
    rw [h, rep_X, rep_X, genFn_shift M m k ha]

lemma abs_genFn_le (ha : 0 < a_UV) (σ : SliceSym G M) (U : Link4D (latN M m k) → G) :
    |genFn a_UV M m k σ U| ≤ (2 * σ.h + a_UV) * σ.B := by
  have h1 := abs_mul_wsum_le (c := σ.c) (spacing_pos ha m) σ.hh
    (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) (fun n ↦ σ.f_bound m _)
  have h2 := spacing_le ha m
  have hB0 := σ.B_nonneg
  calc |genFn a_UV M m k σ U| ≤ (2 * σ.h + spacing a_UV m) * σ.B := h1
    _ ≤ (2 * σ.h + a_UV) * σ.B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        linarith

lemma abs_genFn_shift_sub_le (ha : 0 < a_UV) (σ : SliceSym G M) (s s' : ℝ)
    (U : Link4D (latN M m k) → G) :
    |genFn a_UV M m k (σ.shift s) U - genFn a_UV M m k (σ.shift s') U| ≤
      2 * σ.B * (|s - s'| + spacing a_UV m) := by
  have h := abs_mul_wsum_sub_le (c := σ.c + s) (c' := σ.c + s') (spacing_pos ha m) σ.hh
    (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) (fun n ↦ σ.f_bound m _)
  have e : σ.c + s - (σ.c + s') = s - s' := by ring
  rw [e] at h
  exact h

end Images

section Bounds

variable {G : Type} [Group G] [TopologicalSpace G] {a_UV : ℝ} {M : ℕ}

/-- **THE UNIFORM BOUND AND THE ONE-STEP ESTIMATE**: for every observable `p` there are constants
`B`, `C` with `|rep (trans s p)| ≤ B` and
`|rep (trans s p) - rep (trans s' p)| ≤ C (|s - s'| + a_m)`, at every rung, every time extent,
every configuration and all real `s`, `s'`. -/
theorem rep_trans_bounds (ha : 0 < a_UV) (p : Obs G M) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ (s : ℝ) (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (transAlg s p) U| ≤ B) ∧
      (∀ (s s' : ℝ) (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (transAlg s p) U - rep a_UV M m k (transAlg s' p) U| ≤
          C * (|s - s'| + spacing a_UV m)) := by
  refine MvPolynomial.induction_on (motive := fun p ↦ ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ (s : ℝ) (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (transAlg s p) U| ≤ B) ∧
      (∀ (s s' : ℝ) (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (transAlg s p) U - rep a_UV M m k (transAlg s' p) U| ≤
          C * (|s - s'| + spacing a_UV m))) p ?_ ?_ ?_
  · intro a
    refine ⟨|a|, 0, abs_nonneg a, le_rfl, ?_, ?_⟩
    · intro s m k U
      simp [transAlg, rep_C]
    · intro s s' m k U
      simp [transAlg, rep_C]
  · rintro p q ⟨B₁, C₁, hB₁, hC₁, hb₁, hc₁⟩ ⟨B₂, C₂, hB₂, hC₂, hb₂, hc₂⟩
    refine ⟨B₁ + B₂, C₁ + C₂, by positivity, by positivity, ?_, ?_⟩
    · intro s m k U
      rw [map_add, rep_add]
      have h1 := hb₁ s m k U
      have h2 := hb₂ s m k U
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · intro s s' m k U
      simp only [map_add, Pi.add_apply]
      have h1 := hc₁ s s' m k U
      have h2 := hc₂ s s' m k U
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith
  · rintro p σ ⟨B₁, C₁, hB₁, hC₁, hb₁, hc₁⟩
    have hBσ := σ.B_nonneg
    have hg0 : 0 ≤ (2 * σ.h + a_UV) * σ.B := mul_nonneg (by linarith [σ.hh]) hBσ
    refine ⟨B₁ * ((2 * σ.h + a_UV) * σ.B),
      C₁ * ((2 * σ.h + a_UV) * σ.B) + B₁ * (2 * σ.B), mul_nonneg hB₁ hg0,
      add_nonneg (mul_nonneg hC₁ hg0) (mul_nonneg hB₁ (by positivity)), ?_, ?_⟩
    · intro s m k U
      have hX : transAlg s (MvPolynomial.X σ : Obs G M) = MvPolynomial.X (σ.shift s) := by
        simp [transAlg]
      rw [map_mul, rep_mul, hX, rep_X, abs_mul]
      have hgs := abs_genFn_le M m k ha (σ.shift s) U
      have hgs' : |genFn a_UV M m k (σ.shift s) U| ≤ (2 * σ.h + a_UV) * σ.B := hgs
      exact mul_le_mul (hb₁ s m k U) hgs' (abs_nonneg _) hB₁
    · intro s s' m k U
      have hX : ∀ r : ℝ, transAlg r (MvPolynomial.X σ : Obs G M) = MvPolynomial.X (σ.shift r) := by
        intro r
        simp [transAlg]
      simp only [map_mul, Pi.mul_apply, hX, rep_X]
      set A := rep a_UV M m k (transAlg s p) U
      set A' := rep a_UV M m k (transAlg s' p) U
      set Gs := genFn a_UV M m k (σ.shift s) U
      set Gs' := genFn a_UV M m k (σ.shift s') U
      have hA : |A - A'| ≤ C₁ * (|s - s'| + spacing a_UV m) := hc₁ s s' m k U
      have hA' : |A'| ≤ B₁ := hb₁ s' m k U
      have hG : |Gs| ≤ (2 * σ.h + a_UV) * σ.B := abs_genFn_le M m k ha (σ.shift s) U
      have hGG : |Gs - Gs'| ≤ 2 * σ.B * (|s - s'| + spacing a_UV m) :=
        abs_genFn_shift_sub_le M m k ha σ s s' U
      have hΔ : 0 ≤ |s - s'| + spacing a_UV m :=
        add_nonneg (abs_nonneg _) (spacing_pos ha m).le
      have e : A * Gs - A' * Gs' = (A - A') * Gs + A' * (Gs - Gs') := by ring
      rw [e]
      have t1 : |(A - A') * Gs| ≤ C₁ * (|s - s'| + spacing a_UV m) * ((2 * σ.h + a_UV) * σ.B) := by
        rw [abs_mul]
        exact mul_le_mul hA hG (abs_nonneg _) (mul_nonneg hC₁ hΔ)
      have t2 : |A' * (Gs - Gs')| ≤ B₁ * (2 * σ.B * (|s - s'| + spacing a_UV m)) := by
        rw [abs_mul]
        exact mul_le_mul hA' hGG (abs_nonneg _) hB₁
      have t3 := abs_add_le ((A - A') * Gs) (A' * (Gs - Gs'))
      calc |(A - A') * Gs + A' * (Gs - Gs')|
          ≤ |(A - A') * Gs| + |A' * (Gs - Gs')| := t3
        _ ≤ C₁ * (|s - s'| + spacing a_UV m) * ((2 * σ.h + a_UV) * σ.B) +
            B₁ * (2 * σ.B * (|s - s'| + spacing a_UV m)) := add_le_add t1 t2
        _ = (C₁ * ((2 * σ.h + a_UV) * σ.B) + B₁ * (2 * σ.B)) *
            (|s - s'| + spacing a_UV m) := by ring

theorem rep_bound (ha : 0 < a_UV) (p : Obs G M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m k : ℕ) (U : Link4D (latN M m k) → G), |rep a_UV M m k p U| ≤ B := by
  obtain ⟨B, C, hB, hC, hb, hc⟩ := rep_trans_bounds ha p
  refine ⟨B, hB, fun m k U ↦ ?_⟩
  have h := hb 0 m k U
  rwa [transAlg_zero] at h

/-- **POSITIVE-TIME SUPPORT**: the lattice image of an observable of positive time does not depend
on the links of the negative half of the lattice, once the time extent is large enough. -/
theorem rep_pos_support (ha : 0 < a_UV) {p : Obs G M} (hp : p ∈ posAlg G M) (m : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ U V : Link4D (latN M m k) → G,
      (∀ e : Link4D (latN M m k), ¬ isNegHalfLink (k + 1) e → U e = V e) →
        rep a_UV M m k p U = rep a_UV M m k p V := by
  unfold posAlg at hp
  rw [MvPolynomial.supported_eq_adjoin_X] at hp
  refine Algebra.adjoin_induction
    (p := fun x _ ↦ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ U V : Link4D (latN M m k) → G,
      (∀ e : Link4D (latN M m k), ¬ isNegHalfLink (k + 1) e → U e = V e) →
        rep a_UV M m k x U = rep a_UV M m k x V) ?_ ?_ ?_ ?_ hp
  · rintro x ⟨σ, hσ, rfl⟩
    have hσ' : 0 ≤ σ.c - σ.h := hσ
    have ham := spacing_pos ha m
    refine ⟨⌈(σ.c + σ.h) / spacing a_UV m⌉₊, fun k hk U V hUV ↦ ?_⟩
    rw [rep_X]
    unfold genFn
    congr 1
    refine wsum_congr ham fun n h1 h2 ↦ ?_
    congr 1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
      by_contra hneg
      push Not at hneg
      have : spacing a_UV m * (n : ℝ) < 0 := mul_neg_of_pos_of_neg ham hneg
      linarith
    have hn0' : 0 ≤ n := by exact_mod_cast hn0
    have hnk : (n : ℝ) ≤ (k : ℝ) := by
      have h3 : (n : ℝ) ≤ (σ.c + σ.h) / spacing a_UV m := by
        rw [le_div_iff₀ ham]
        linarith
      have h4 : (σ.c + σ.h) / spacing a_UV m ≤ (⌈(σ.c + σ.h) / spacing a_UV m⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h5 : ((⌈(σ.c + σ.h) / spacing a_UV m⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hnk' : n ≤ (k : ℤ) := by exact_mod_cast hnk
    funext e
    apply hUV
    unfold isNegHalfLink
    have hne : (Fin.succ e.2 : Fin 4) ≠ 0 := Fin.succ_ne_zero e.2
    simp only [hne, ↓reduceIte, not_lt]
    show (((n : ℤ) : ZMod (2 * (k + 1)))).val ≤ k + 1
    have hval : ((((n : ℤ) : ZMod (2 * (k + 1))).val : ℕ) : ℤ) = n % ((2 * (k + 1) : ℕ) : ℤ) :=
      ZMod.val_intCast n
    have hmod : n % ((2 * (k + 1) : ℕ) : ℤ) = n := by
      apply Int.emod_eq_of_lt hn0'
      push_cast
      omega
    rw [hmod] at hval
    omega
  · intro r
    refine ⟨0, fun k _ U V _ ↦ ?_⟩
    have h : (algebraMap ℝ (Obs G M)) r = MvPolynomial.C r := rfl
    rw [h, rep_C, rep_C]
  · rintro x y _ _ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨max k₁ k₂, fun k hk U V hUV ↦ ?_⟩
    rw [rep_add, rep_add, h₁ k (le_trans (le_max_left _ _) hk) U V hUV,
      h₂ k (le_trans (le_max_right _ _) hk) U V hUV]
  · rintro x y _ _ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨max k₁ k₂, fun k hk U V hUV ↦ ?_⟩
    rw [rep_mul, rep_mul, h₁ k (le_trans (le_max_left _ _) hk) U V hUV,
      h₂ k (le_trans (le_max_right _ _) hk) U V hUV]

end Bounds

/-! ## Part 4. The expectations and their limits -/

section Expectations

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The Wilson expectation of the lattice image, at the rung `m` and the time extent `2 (k + 1)`,
at the coupling `max (β m) 0` (the coupling the kernel's swap defect reads). -/
def evLatK (m k : ℕ) : Obs G M →ₗ[ℝ] ℝ where
  toFun p := ymExpect4D G C.wilsonPlaq (max (β m) 0) (latN M m k) (rep a_UV M m k p)
  map_add' p q := by
    have h : rep a_UV M m k (p + q) = fun U ↦ rep a_UV M m k p U + rep a_UV M m k q U :=
      funext fun U ↦ rep_add a_UV M m k p q U
    rw [h]
    exact ymExpect4D_add G C.continuous_wilsonPlaq _ _ (continuous_rep a_UV M m k p)
      (continuous_rep a_UV M m k q)
  map_smul' c p := by
    have h : rep a_UV M m k (c • p) = fun U ↦ c * rep a_UV M m k p U := by
      funext U
      rw [map_smul]
      rfl
    rw [h]
    exact ymExpect4D_const_mul G _ _ _ c _

lemma evLatK_apply (m k : ℕ) (p : Obs G M) :
    evLatK C a_UV β M m k p =
      ymExpect4D G C.wilsonPlaq (max (β m) 0) (latN M m k) (rep a_UV M m k p) := rfl

variable {a_UV}

lemma abs_evLatK_le (m k : ℕ) (p : Obs G M) {B : ℝ}
    (hB : ∀ U : Link4D (latN M m k) → G, |rep a_UV M m k p U| ≤ B) :
    |evLatK C a_UV β M m k p| ≤ B :=
  abs_ymExpect4D_le G C.continuous_wilsonPlaq _ _ (continuous_rep a_UV M m k p) hB

lemma abs_evLatK_sub_le (m k : ℕ) (p q : Obs G M) {B : ℝ}
    (hB : ∀ U : Link4D (latN M m k) → G, |rep a_UV M m k p U - rep a_UV M m k q U| ≤ B) :
    |evLatK C a_UV β M m k p - evLatK C a_UV β M m k q| ≤ B :=
  abs_ymExpect4D_sub_le G C.continuous_wilsonPlaq _ _ (continuous_rep a_UV M m k p)
    (continuous_rep a_UV M m k q) hB

lemma evLatK_bdd (ha : 0 < a_UV) (m : ℕ) (p : Obs G M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, |evLatK C a_UV β M m k p| ≤ B := by
  obtain ⟨B, hB, hb⟩ := rep_bound (G := G) (M := M) ha p
  exact ⟨B, hB, fun k ↦ abs_evLatK_le C β M m k p (hb m k)⟩

/-- **THE LATTICE STATE OF THE RUNG `m`**: the limit along the hyperfilter, in the time extent, of
the Wilson expectations on the spatial torus of the rung. -/
def evLat (ha : 0 < a_UV) (m : ℕ) : Obs G M →ₗ[ℝ] ℝ :=
  hypLim (fun k ↦ evLatK C a_UV β M m k) (evLatK_bdd C β M ha m)

lemma abs_evLat_le (ha : 0 < a_UV) (m : ℕ) (p : Obs G M) {B : ℝ}
    (hB : ∀ (k : ℕ) (U : Link4D (latN M m k) → G), |rep a_UV M m k p U| ≤ B) :
    |evLat C β M ha m p| ≤ B :=
  hypLim_abs_le _ _ (Filter.Eventually.of_forall fun k ↦ abs_evLatK_le C β M m k p (hB k))

lemma abs_evLat_sub_le (ha : 0 < a_UV) (m : ℕ) (p q : Obs G M) {B : ℝ}
    (hB : ∀ (k : ℕ) (U : Link4D (latN M m k) → G),
      |rep a_UV M m k p U - rep a_UV M m k q U| ≤ B) :
    |evLat C β M ha m p - evLat C β M ha m q| ≤ B :=
  hypLim_abs_sub_le _ _
    (Filter.Eventually.of_forall fun k ↦ abs_evLatK_sub_le C β M m k p q (hB k))

lemma evLat_bdd (ha : 0 < a_UV) (p : Obs G M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, |evLat C β M ha m p| ≤ B := by
  obtain ⟨B, hB, hb⟩ := rep_bound (G := G) (M := M) ha p
  exact ⟨B, hB, fun m ↦ abs_evLat_le C β M ha m p (hb m)⟩

/-- **THE CONTINUUM EXPECTATION**: the limit of the lattice states along the hyperfilter in the
rung. -/
def ev (ha : 0 < a_UV) : Obs G M →ₗ[ℝ] ℝ :=
  hypLim (fun m ↦ evLat C β M ha m) (evLat_bdd C β M ha)

/-- **`I-E1`, FIRST CLAUSE, ALONG THE HYPERFILTER**: the lattice states converge to the continuum
expectation. -/
theorem tendsto_evLat (ha : 0 < a_UV) (p : Obs G M) :
    Tendsto (fun m ↦ evLat C β M ha m p) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (ev C β M ha p)) :=
  hypLim_tendsto _ _ p

/-! ### The fields of the datum -/

theorem ev_one (ha : 0 < a_UV) : ev C β M ha 1 = 1 := by
  have hK : ∀ m k : ℕ, evLatK C a_UV β M m k 1 = 1 := by
    intro m k
    rw [evLatK_apply]
    have h : rep a_UV M m k (1 : Obs G M) = fun _ : Link4D (latN M m k) → G ↦ (1 : ℝ) :=
      funext fun U ↦ rep_one (G := G) a_UV M m k U
    rw [h]
    exact ymExpect4D_one G C.continuous_wilsonPlaq _ _
  have hL : ∀ m : ℕ, evLat C β M ha m 1 = 1 := by
    intro m
    apply le_antisymm
    · exact hypLim_le _ _ (Filter.Eventually.of_forall fun k ↦ (hK m k).le)
    · exact hypLim_ge _ _ (Filter.Eventually.of_forall fun k ↦ (hK m k).ge)
  apply le_antisymm
  · exact hypLim_le _ _ (Filter.Eventually.of_forall fun m ↦ (hL m).le)
  · exact hypLim_ge _ _ (Filter.Eventually.of_forall fun m ↦ (hL m).ge)

theorem ev_sq_nonneg (ha : 0 < a_UV) (p : Obs G M) : 0 ≤ ev C β M ha (p * p) := by
  refine hypLim_ge _ _ (Filter.Eventually.of_forall fun m ↦ ?_)
  refine hypLim_ge _ _ (Filter.Eventually.of_forall fun k ↦ ?_)
  show 0 ≤ evLatK C a_UV β M m k (p * p)
  rw [evLatK_apply]
  refine ymExpect4D_nonneg G C.continuous_wilsonPlaq _ _ fun U ↦ ?_
  rw [rep_mul]
  exact mul_self_nonneg _

theorem evLat_refl (ha : 0 < a_UV) (m : ℕ) (p : Obs G M) :
    evLat C β M ha m (reflAlg p) = evLat C β M ha m p := by
  refine hypLim_congr _ _ fun k ↦ ?_
  show evLatK C a_UV β M m k (reflAlg p) = evLatK C a_UV β M m k p
  rw [evLatK_apply, evLatK_apply]
  have h : rep a_UV M m k (reflAlg p) = fun U ↦ rep a_UV M m k p (reflLinkConfig0 U) :=
    funext fun U ↦ rep_reflAlg M m k ha p U
  rw [h]
  exact ymExpect4D_reflLinkConfig0 G C.wilsonPlaq_conj C.wilsonPlaq_inv _ _ _

theorem ev_refl (ha : 0 < a_UV) (p : Obs G M) : ev C β M ha (reflAlg p) = ev C β M ha p :=
  hypLim_congr _ _ fun m ↦ evLat_refl C β M ha m p

/-- The lattice state of the rung is invariant under the translations by the lattice. -/
theorem evLat_transAlg_lattice (ha : 0 < a_UV) (m : ℕ) (j : ℤ) (p : Obs G M) :
    evLat C β M ha m (transAlg (spacing a_UV m * j) p) = evLat C β M ha m p := by
  refine hypLim_congr _ _ fun k ↦ ?_
  show evLatK C a_UV β M m k (transAlg (spacing a_UV m * j) p) = evLatK C a_UV β M m k p
  rw [evLatK_apply, evLatK_apply]
  have h : rep a_UV M m k (transAlg (spacing a_UV m * j) p) =
      fun U ↦ rep a_UV M m k p (shift0Conf j U) :=
    funext fun U ↦ rep_transAlg_lattice M m k ha p j U
  rw [h]
  exact ymExpect4D_shift0Conf G _ _ _ j _

theorem ev_trans (ha : 0 < a_UV) (t : ℝ) (p : Obs G M) :
    ev C β M ha (transAlg t p) = ev C β M ha p := by
  obtain ⟨B, Cc, hB, hC, hb, hc⟩ := rep_trans_bounds (G := G) (M := M) ha p
  refine hypLim_eq_of_tendsto_sub _ _ ?_
  have hbound : ∀ m : ℕ,
      |evLat C β M ha m (transAlg t p) - evLat C β M ha m p| ≤ Cc * (2 * spacing a_UV m) := by
    intro m
    have ham := spacing_pos ha m
    set j : ℤ := ⌊t / spacing a_UV m⌋ with hj
    have h1 : (j : ℝ) ≤ t / spacing a_UV m := Int.floor_le _
    have h2 : t / spacing a_UV m < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : spacing a_UV m * j ≤ t := by
      have := (le_div_iff₀ ham).mp h1
      linarith
    have h4 : t < spacing a_UV m * j + spacing a_UV m := by
      have := (div_lt_iff₀ ham).mp h2
      linarith
    rw [← evLat_transAlg_lattice C β M ha m j p]
    refine le_trans (abs_evLat_sub_le C β M ha m _ _ (fun k U ↦ hc t (spacing a_UV m * j) m k U)) ?_
    apply mul_le_mul_of_nonneg_left _ hC
    have habs : |t - spacing a_UV m * j| = t - spacing a_UV m * j := abs_of_nonneg (by linarith)
    rw [habs]
    linarith
  have hlim : Tendsto (fun m ↦ Cc * (2 * spacing a_UV m)) atTop (𝓝 0) := by
    have := ((tendsto_spacing a_UV).const_mul 2).const_mul Cc
    simpa using this
  exact squeeze_zero_norm (fun m ↦ by rw [Real.norm_eq_abs]; exact hbound m) hlim

/-- **REFLECTION POSITIVITY OF THE LIMIT**: from the kernel's site reflection positivity on every
lattice of even time extent. -/
theorem ev_rp (ha : 0 < a_UV) {p : Obs G M} (hp : p ∈ posAlg G M) :
    0 ≤ ev C β M ha (reflAlg p * p) := by
  refine hypLim_ge _ _ (Filter.Eventually.of_forall fun m ↦ ?_)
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

/-- **THE TIME-AXIS DATUM OF THE TIME-SLICE FIELDS**, built from the Wilson expectations. -/
def sliceDatum (ha : 0 < a_UV) : TimeAxisDatum where
  Obs := Obs G M
  ev := ev C β M ha
  ev_one := ev_one C β M ha
  ev_sq_nonneg := ev_sq_nonneg C β M ha
  refl := reflAlg
  refl_refl := reflAlg_reflAlg
  ev_refl := ev_refl C β M ha
  trans := transAlg
  trans_zero := transAlg_zero
  trans_add := transAlg_add
  ev_trans := ev_trans C β M ha
  refl_trans := reflAlg_transAlg
  Pos := posAlg G M
  trans_pos := fun _ ht _ hp ↦ transAlg_mem_posAlg ht hp
  rp := fun _ hp ↦ ev_rp C β M ha hp

/-- **`I-E1`, THE SHIFT CLAUSE, ALONG THE HYPERFILTER**: if the lattice separations
`a_m R_m` converge to `t`, the lattice two-point functions at those separations converge to the
continuum one at `t`. -/
theorem tendsto_evLat_shift (ha : 0 < a_UV) (x : Obs G M) (t : ℝ) (R : ℕ → ℕ)
    (hR : Tendsto (fun m : ℕ ↦ a_UV / (13 : ℝ) ^ m * (R m : ℝ))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 t)) :
    Tendsto
      (fun m : ℕ ↦ evLat C β M ha m (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (ev C β M ha (reflAlg x * transAlg t x))) := by
  obtain ⟨Br, hBr, hbr⟩ := rep_bound (G := G) (M := M) ha (reflAlg x)
  obtain ⟨B, Cc, hB, hC, hb, hc⟩ := rep_trans_bounds (G := G) (M := M) ha x
  have hmain := tendsto_evLat C β M ha (reflAlg x * transAlg t x)
  have hdiff_bound : ∀ m : ℕ,
      |evLat C β M ha m (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
        evLat C β M ha m (reflAlg x * transAlg t x)| ≤
        Br * (Cc * (|a_UV / (13 : ℝ) ^ m * (R m : ℝ) - t| + spacing a_UV m)) := by
    intro m
    refine abs_evLat_sub_le C β M ha m _ _ fun k U ↦ ?_
    rw [rep_mul, rep_mul, ← mul_sub, abs_mul]
    exact mul_le_mul (hbr m k U) (hc _ _ m k U) (abs_nonneg _) hBr
  have hzero : Tendsto
      (fun m : ℕ ↦ Br * (Cc * (|a_UV / (13 : ℝ) ^ m * (R m : ℝ) - t| + spacing a_UV m)))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ |a_UV / (13 : ℝ) ^ m * (R m : ℝ) - t|)
        ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
      have := (hR.sub_const t).abs
      simpa using this
    have h2 : Tendsto (spacing a_UV) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) :=
      (tendsto_spacing a_UV).mono_left hyperfilter_le_atTop
    have h3 := ((h1.add h2).const_mul Cc).const_mul Br
    simpa using h3
  have hdiff : Tendsto
      (fun m : ℕ ↦ evLat C β M ha m (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
        evLat C β M ha m (reflAlg x * transAlg t x))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) :=
    squeeze_zero_norm (fun m ↦ by rw [Real.norm_eq_abs]; exact hdiff_bound m) hzero
  have hsum := hdiff.add hmain
  simpa using hsum

/-- **`I-E1` ALONG THE HYPERFILTER, FOR THE DATUM OF THE TIME-SLICE FIELDS**: for every constant
`Ksup` bounded along the rungs, the kernel's `InterfaceE1Along` holds for `sliceDatum` and the
lattice states `evLat`, with the limit taken along the hyperfilter. -/
theorem interfaceE1Along_sliceDatum (ha : 0 < a_UV) (Ksup : Obs G M → ℕ → ℝ)
    (hK : ∀ x ∈ posAlg G M, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K) :
    InterfaceE1Along ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) a_UV
      (sliceDatum C β M ha) (evLat C β M ha) Ksup where
  hK := hK
  hlim := tendsto_evLat C β M ha
  hlim_shift := fun x _ t _ R hR ↦ tendsto_evLat_shift C β M ha x t R hR

end Expectations

end

end Aperanton.SliceFieldDatum4D

#print axioms Aperanton.SliceFieldDatum4D.rep_trans_bounds
#print axioms Aperanton.SliceFieldDatum4D.rep_pos_support
#print axioms Aperanton.SliceFieldDatum4D.sliceDatum
#print axioms Aperanton.SliceFieldDatum4D.tendsto_evLat
#print axioms Aperanton.SliceFieldDatum4D.tendsto_evLat_shift
#print axioms Aperanton.SliceFieldDatum4D.interfaceE1Along_sliceDatum
