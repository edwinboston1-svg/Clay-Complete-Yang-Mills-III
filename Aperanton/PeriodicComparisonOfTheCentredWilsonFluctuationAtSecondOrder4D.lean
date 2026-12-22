/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D
import Aperanton.ConvergenceOfTheCentredWilsonTowerAtSecondOrder4D

/-!
# Periodic comparison for the centred Wilson fluctuation at second order

Treat the four boundary phases independently. The sum of a polynomial in the
local steps sees a boundary phase only if a walk can wind round that axis.
The approximation below truncates the inverse before taking the second
logarithmic coefficient and keeps both terms of that coefficient.

`vector_periodic` and `ghost_periodic` give a common inverse bound on the
periodic fluctuation matrices, including the constant momentum. The time
axis has length M or 2M and each spatial axis has length 2M. On even time
lengths `rungSum_reps` gives the sum over exactly one representative of
each alias orbit. The charged and neutral weights are those of the Wilson
background reading. The retained Schur matrices have their own determinants.

`fluctuation_comparison` compares the sums, including the determinant of
the variable penalty, with the antiperiodic reference at the same spatial
side. `signed_fluctuation_summable` gives absolute summability over the
sides for twice the half box minus the full box. Both estimates are uniform
in the flat phases and in the sharpness on each compact positive interval.
-/

namespace Aperanton.PeriodicComparisonOfTheCentredWilsonFluctuationAtSecondOrder4D

open Finset Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

set_option autoImplicit false
noncomputable section

/-! ## Fourier support in a single boundary phase -/

def wave (k : ℤ) (u : Circle) : ℂ := ↑(u ^ k)

theorem wave_mul (k : ℤ) (u v : Circle) : wave k (u * v) = wave k u * wave k v := by
  simp only [wave, mul_zpow, Circle.coe_mul]

theorem wave_add (k l : ℤ) (u : Circle) : wave (k + l) u = wave k u * wave l u := by
  simp only [wave, _root_.zpow_add, Circle.coe_mul]

theorem wave_neg (k : ℤ) (u : Circle) : wave (-k) u = conj (wave k u) := by
  simp only [wave, _root_.zpow_neg, Circle.coe_inv_eq_conj]

@[simp] theorem wave_zero (u : Circle) : wave 0 u = 1 := by simp [wave]

@[simp] theorem wave_one (k : ℤ) : wave k 1 = 1 := by simp [wave]

@[simp] theorem wave_norm (k : ℤ) (u : Circle) : ‖wave k u‖ = 1 := Circle.norm_coe _

/-- Laurent polynomials with support in the indicated integer interval. -/
inductive Band (d : ℕ) : (Circle → ℂ) → Prop
  | tone (k : ℤ) (hk : -(d : ℤ) ≤ k ∧ k ≤ d) (c : ℂ) : Band d (fun u ↦ c * wave k u)
  | add {f g} : Band d f → Band d g → Band d (fun u ↦ f u + g u)

namespace Band

variable {d e : ℕ} {f g : Circle → ℂ}

theorem const (c : ℂ) : Band d (fun _ ↦ c) := by
  simpa using tone (d := d) 0 (by omega) c

theorem id : Band 1 (fun u ↦ (u : ℂ)) := by
  simpa [wave] using tone (d := 1) 1 (by omega) 1

theorem mono (h : Band d f) (he : d ≤ e) : Band e f := by
  induction h with
  | tone k hk c => exact tone k (by omega) c
  | add _ _ ih il => exact ih.add il

theorem scale (h : Band d f) (a : ℂ) : Band d (fun u ↦ a * f u) := by
  induction h with
  | tone k hk c => simpa only [mul_assoc] using tone k hk (a * c)
  | add _ _ ih il => simp only [mul_add]; exact ih.add il

theorem neg (h : Band d f) : Band d (fun u ↦ -f u) := by simpa using h.scale (-1)

theorem sub (h : Band d f) (j : Band d g) : Band d (fun u ↦ f u - g u) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem conjugate (h : Band d f) : Band d (fun u ↦ starRingEnd ℂ (f u)) := by
  induction h with
  | tone k hk c =>
    simpa only [map_mul, wave_neg] using tone (d := d) (-k) (by omega) (starRingEnd ℂ c)
  | add _ _ ih il => simp only [map_add]; exact ih.add il

theorem mul (h : Band d f) (j : Band e g) : Band (d + e) (fun u ↦ f u * g u) := by
  induction h with
  | tone k hk c =>
    induction j with
    | tone l hl b =>
      have he (u : Circle) : c * wave k u * (b * wave l u) = c * b * wave (k + l) u := by
        rw [wave_add]
        ring
      simp only [he]
      exact tone _ (by omega) _
    | add _ _ ih il => simp only [mul_add]; exact ih.add il
  | add _ _ ih il => simp only [add_mul]; exact ih.add il

theorem shift (h : Band d f) (a : Circle) : Band d (fun u ↦ f (a * u)) := by
  induction h with
  | tone k hk c => simp only [wave_mul, ← mul_assoc]; exact tone _ hk _
  | add _ _ ih il => exact ih.add il

theorem sum {ι : Type*} (s : Finset ι) {F : Circle → ι → ℂ}
    (h : ∀ i ∈ s, Band d (fun u ↦ F u i)) : Band d (fun u ↦ ∑ i ∈ s, F u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

end Band

def tick (N : ℕ) : Circle := Circle.exp (2 * Real.pi / N)

theorem tick_primitive {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (tick N) N := by
  have ht : (tick N : ℂ) = Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [tick, Circle.coe_exp]
    push_cast
    ring_nf
  have h : IsPrimitiveRoot (tick N : ℂ) N := ht.symm ▸ Complex.isPrimitiveRoot_exp N hN.ne'
  constructor
  · apply Subtype.ext
    simpa using h.pow_eq_one
  · intro k hk
    apply h.dvd_of_pow_eq_one k
    exact_mod_cast congrArg (fun x : Circle ↦ (x : ℂ)) hk

def grid (N j : ℕ) := tick N ^ j

theorem grid_pow {N : ℕ} (hN : 0 < N) (j : ℕ) : grid N j ^ N = 1 := by
  rw [grid, pow_right_comm, (tick_primitive hN).pow_eq_one, one_pow]

theorem grid_sum {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : -(N : ℤ) < k ∧ k < N) :
    ∑ j ∈ range N, wave k (grid N j) = if k = 0 then (N : ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  rw [ite_eq_right h]
  have hw (j : ℕ) : wave k (grid N j) = wave k (tick N) ^ j := by
    simp only [wave, grid, ← Circle.coe_pow]
    congr 1
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
  simp_rw [hw]
  have hs : wave k (tick N) ^ N = 1 := by rw [← hw, grid, (tick_primitive hN).pow_eq_one, wave_one]
  have hn : wave k (tick N) ≠ 1 := by
    intro he
    have eq : tick N ^ k = 1 := Subtype.ext he
    have hd := ((tick_primitive hN).zpow_eq_one_iff_dvd k).mp eq
    have hb := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hd)
    exact (abs_lt.mpr hk).not_ge hb
  have hu := geom_sum_mul (wave k (tick N)) N
  rw [hs, sub_self] at hu
  exact (mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr hn)

def average (N : ℕ) (f : Circle → ℂ) := (N : ℂ)⁻¹ * ∑ j ∈ range N, f (grid N j)

theorem average_add (N : ℕ) (f g : Circle → ℂ) :
    average N (fun z ↦ f z + g z) = average N f + average N g := by
  simp only [average, sum_add_distrib, mul_add]

theorem average_tone {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : -(N : ℤ) < k ∧ k < N) (a : ℂ) :
    average N (fun z ↦ a * wave k z) = if k = 0 then a else 0 := by
  rw [average, ← Finset.mul_sum, grid_sum hN hk]
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  split <;> field_simp
  simp

/-- Once a path has fewer steps than the period, its average is independent
of the grid size and the boundary phase. -/
theorem Band.grid_change {d N M : ℕ} {f : Circle → ℂ} (h : Band d f)
    (hN : d < N) (hM : d < M) (u v : Circle) :
    average N (fun z ↦ f (u * z)) = average M (fun z ↦ f (v * z)) := by
  induction h with
  | tone k hk c =>
    simp only [wave_mul, ← mul_assoc]
    rw [average_tone (by omega : 0 < N) (k := k) (by omega),
      average_tone (by omega : 0 < M) (k := k) (by omega)]
    by_cases he : k = 0 <;> simp [he]
  | add _ _ ih il => rw [average_add, average_add M, ih, il]

/-! ## Moving from the sampled phases to a nearby phase -/

def modes (d : ℕ) : Finset ℤ := Icc (-(d : ℤ)) d

def frequency (N : ℕ) (k : ℤ) (f : Circle → ℂ) :=
  average N (fun v ↦ wave (-k) v * f v)

theorem Band.recover {d N : ℕ} {f : Circle → ℂ} (h : Band d f) (hN : 2 * d < N)
    (u : Circle) : f u = ∑ k ∈ modes d, wave k u * frequency N k f := by
  induction h with
  | tone k hk c =>
    have hm : k ∈ modes d := mem_Icc.mpr hk
    have hfreq (l : ℤ) (hl : l ∈ modes d) :
        frequency N l (fun v ↦ c * wave k v) = if l = k then c else 0 := by
      have he (v : Circle) : wave (-l) v * (c * wave k v) = c * wave (k + -l) v := by
        rw [wave_add]
        ring
      have hb := mem_Icc.mp hl
      simp only [frequency, he]
      rw [average_tone (by omega) (by omega : -(N : ℤ) < k + -l ∧ k + -l < N)]
      split_ifs <;> first | rfl | omega
    rw [sum_congr rfl (fun l hl ↦ congrArg (wave l u * ·) (hfreq l hl))]
    simp [hm, mul_comm]
  | add _ _ ih il =>
    simp only [frequency, mul_add, average_add, sum_add_distrib] at ih il ⊢
    rw [← ih, ← il]

theorem Band.constant_of_invariant {d N : ℕ} {f : Circle → ℂ} (h : Band d f)
    (hN : d < N) (hi : ∀ u j, f (u * grid N j) = f u) (u v : Circle) :
    f u = f v := by
  have he := h.grid_change hN hN u v
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simpa [average, hi, hn] using he

def drift (d : ℕ) (u : Circle) := ∑ k ∈ modes d, ‖wave k u - 1‖

theorem drift_small (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Circle, ‖(u : ℂ) - 1‖ < δ → drift d u ≤ ε := by
  have hc : Continuous (drift d) := by
    unfold drift
    refine continuous_finsetSum _ (fun k _ ↦ ?_)
    have ht : Continuous (fun u : Circle ↦ wave k u) :=
      continuous_subtype_val.comp (continuous_id.zpow k)
    exact (ht.sub continuous_const).norm
  have h0 : drift d 1 = 0 := by simp [drift]
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 1)) ε he
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hdist : dist u 1 < δ := by
    change dist (u : ℂ) 1 < δ
    rwa [dist_eq_norm]
  have hd := hb hdist
  rw [h0, Real.dist_0_eq_abs] at hd
  exact (le_abs_self _).trans hd.le

section SampledMatrices

variable {I J : Type*}

def matrixFrequency (N : ℕ) (k : ℤ) (A : Circle → Matrix I J ℂ) :=
  (N : ℂ)⁻¹ • ∑ j ∈ range N, wave (-k) (grid N j) • A (grid N j)

theorem matrix_recover {d N : ℕ} {A : Circle → Matrix I J ℂ} (hN : 2 * d < N)
    (ha : ∀ i j, Band d (fun u ↦ A u i j)) (u : Circle) :
    A u = ∑ k ∈ modes d, wave k u • matrixFrequency N k A := by
  ext i j
  simp only [matrixFrequency, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (ha i j).recover hN u

variable [Fintype I] [Fintype J] [DecidableEq J]

theorem norm_frequency {N : ℕ} (hN : 0 < N) (k : ℤ) (A : Circle → Matrix I J ℂ)
    {b : ℝ} (hb : ∀ j : ℕ, ‖A (grid N j)‖ ≤ b) : ‖matrixFrequency N k A‖ ≤ b := by
  rw [matrixFrequency, norm_smul, norm_inv, Complex.norm_natCast]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (inv_mul_le_iff₀ hn).mpr
  refine (norm_sum_le _ _).trans ?_
  simpa [norm_smul] using sum_le_sum (s := range N) (fun j _ ↦ hb j)

theorem norm_shift {d N : ℕ} {A : Circle → Matrix I J ℂ} (hN : 2 * d < N)
    (ha : ∀ i j, Band d (fun u ↦ A u i j)) {b : ℝ} (hb : ∀ j : ℕ, ‖A (grid N j)‖ ≤ b)
    (u : Circle) : ‖A u‖ ≤ (1 + drift d u) * b := by
  have hn : 0 < N := by omega
  have h1 : ‖A 1‖ ≤ b := by simpa [grid] using hb 0
  have hd : ‖A u - A 1‖ ≤ drift d u * b := by
    rw [matrix_recover hN ha u, matrix_recover hN ha 1, ← sum_sub_distrib, drift, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [wave_one, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_frequency hn k A hb) (norm_nonneg _)
  rw [add_mul, one_mul, add_comm b]
  exact (norm_le_norm_sub_add (A u) (A 1)).trans (add_le_add hd h1)

end SampledMatrices

/-! ## Locality in the four phases and transport along the chain -/

abbrev Frame := Fin 4 → Circle

def move (x : Frame) (a : Fin 4) (u : Circle) : Frame :=
  fun i ↦ if i = a then x i * u else x i

def samples (N : ℕ) (p q r s : ℕ) : Frame :=
  ![grid N p, grid N q, grid N r, grid N s]

def phase (i j : ℕ) (u : Circle) := wave ((j : ℤ) - i) u

@[simp] theorem phase_diag (i : ℕ) (u : Circle) : phase i i u = 1 := by simp [phase]

theorem phase_star (i j : ℕ) (u : Circle) : conj (phase i j u) = phase j i u := by
  simp only [phase, ← wave_neg, neg_sub]

theorem phase_chain (i j k : ℕ) (u : Circle) :
    phase i j u * phase j k u = phase i k u := by
  unfold phase
  rw [← wave_add, show (j : ℤ) - i + (k - j) = k - i by ring]

/-- The endpoints are longitudinal site coordinates. In the transverse
directions we will average over the entire grid, including all aliases. -/
structure Local (N d i j : ℕ) (f : Frame → ℂ) : Prop where
  band : ∀ x a, Band d (fun u ↦ f (move x a u))
  turn : ∀ x p, f (move x 0 (grid N p)) = phase i j (grid N p) * f x

namespace Local

variable {N d e i j k : ℕ} {f g : Frame → ℂ}

theorem const (c : ℂ) : Local N d i i (fun _ ↦ c) :=
  ⟨fun _ _ ↦ Band.const _, fun _ _ ↦ by simp⟩

theorem zero : Local N d i j (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ Band.const _, fun _ _ ↦ by simp⟩

theorem mono (h : Local N d i j f) (he : d ≤ e) : Local N e i j f :=
  ⟨fun x a ↦ (h.band x a).mono he, h.turn⟩

theorem add (h : Local N d i j f) (l : Local N d i j g) :
    Local N d i j (fun x ↦ f x + g x) :=
  ⟨fun x a ↦ (h.band x a).add (l.band x a), fun x p ↦ by rw [h.turn, l.turn, mul_add]⟩

theorem scale (h : Local N d i j f) (z : ℂ) : Local N d i j (fun x ↦ z * f x) :=
  ⟨fun x a ↦ (h.band x a).scale z, fun x p ↦ by rw [h.turn, mul_left_comm]⟩

theorem neg (h : Local N d i j f) : Local N d i j (fun x ↦ -f x) :=
  ⟨fun x a ↦ (h.band x a).neg, fun x p ↦ by rw [h.turn, mul_neg]⟩

theorem sub (h : Local N d i j f) (l : Local N d i j g) :
    Local N d i j (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add l.neg

theorem star (h : Local N d i j f) : Local N d j i (fun x ↦ conj (f x)) :=
  ⟨fun x a ↦ (h.band x a).conjugate, fun x p ↦ by rw [h.turn, map_mul, phase_star]⟩

theorem mul (h : Local N d i j f) (l : Local N e j k g) :
    Local N (d + e) i k (fun x ↦ f x * g x) := by
  refine ⟨fun x a ↦ (h.band x a).mul (l.band x a), fun x p ↦ ?_⟩
  rw [h.turn, l.turn, mul_mul_mul_comm, phase_chain]

theorem sum {ι : Type*} (s : Finset ι) {F : Frame → ι → ℂ}
    (h : ∀ t ∈ s, Local N d i j (fun x ↦ F x t)) :
    Local N d i j (fun x ↦ ∑ t ∈ s, F x t) := by
  refine ⟨fun x a ↦ Band.sum s (fun t ht ↦ (h t ht).band x a), fun x p ↦ ?_⟩
  rw [Finset.mul_sum]
  exact sum_congr rfl fun t ht ↦ (h t ht).turn x p

theorem rotate {a : Fin 4} (ht : ∀ p, (move (1 : Frame) 0 (grid N p) a : ℂ) =
    phase i j (grid N p)) : Local N 1 i j (fun x ↦ (x a : ℂ)) := by
  constructor
  · intro x b
    by_cases he : a = b
    · simpa only [move, he, ↓reduceIte, Circle.coe_mul] using Band.id.scale (x b)
    · simp only [move, ite_eq_right he]
      exact Band.const _
  · intro x p
    rw [← ht]
    by_cases he : a = 0 <;> simp [move, he, mul_comm]

theorem transverse {a : Fin 4} (ha : a ≠ 0) :
    Local N 1 i i (fun x ↦ (x a : ℂ)) :=
  rotate fun _ ↦ by simp [move, ha]

theorem forward (hN : 0 < N) (hj : j = i + 1 ∨ (j = 0 ∧ i + 1 = N)) :
    Local N 1 i j (fun x ↦ (x 0 : ℂ)) := by
  apply rotate
  intro p
  have hu : wave (N : ℤ) (grid N p) = 1 := by
    simpa [wave] using congrArg (fun v : Circle ↦ (v : ℂ)) (grid_pow hN p)
  simp only [move, ↓reduceIte, Pi.one_apply, one_mul, phase]
  rcases hj with rfl | ⟨rfl, hi⟩
  · rw [show ((i + 1 : ℕ) : ℤ) - i = 1 by omega]
    simp [wave]
  · rw [show ((0 : ℕ) : ℤ) - i = 1 + -(N : ℤ) by omega, wave_add, wave_neg, hu]
    simp [wave]

end Local

/-- The support and transport law hold separately for the three coefficients.
Background multiplication is truncated at degree two. -/
structure JetLocal (N d i j : ℕ) (f : Frame → Jet2 ℂ) : Prop where
  zero : Local N d i j (fun x ↦ (f x).c0)
  one : Local N d i j (fun x ↦ (f x).c1)
  two : Local N d i j (fun x ↦ (f x).c2)

namespace JetLocal

variable {N d e i j k : ℕ} {f g : Frame → Jet2 ℂ}

theorem const (c : Jet2 ℂ) : JetLocal N d i i (fun _ ↦ c) :=
  ⟨Local.const _, Local.const _, Local.const _⟩

theorem vanish : JetLocal N d i j (fun _ ↦ 0) := ⟨Local.zero, Local.zero, Local.zero⟩

theorem lift {g : Frame → ℂ} (h : Local N d i j g) :
    JetLocal N d i j (fun x ↦ Jet2.C (g x)) := ⟨h, Local.zero, Local.zero⟩

theorem mono (h : JetLocal N d i j f) (he : d ≤ e) : JetLocal N e i j f :=
  ⟨h.zero.mono he, h.one.mono he, h.two.mono he⟩

theorem add (h : JetLocal N d i j f) (l : JetLocal N d i j g) :
    JetLocal N d i j (fun x ↦ f x + g x) :=
  ⟨h.zero.add l.zero, h.one.add l.one, h.two.add l.two⟩

theorem neg (h : JetLocal N d i j f) : JetLocal N d i j (fun x ↦ -f x) :=
  ⟨h.zero.neg, h.one.neg, h.two.neg⟩

theorem sub (h : JetLocal N d i j f) (l : JetLocal N d i j g) :
    JetLocal N d i j (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add l.neg

theorem star (h : JetLocal N d i j f) :
    JetLocal N d j i (fun x ↦ Jet2.map (starRingEnd ℂ) (f x)) :=
  ⟨h.zero.star, h.one.star, h.two.star⟩

theorem mul (h : JetLocal N d i j f) (l : JetLocal N e j k g) :
    JetLocal N (d + e) i k (fun x ↦ f x * g x) := by
  constructor
  · exact h.zero.mul l.zero
  · exact (h.zero.mul l.one).add (h.one.mul l.zero)
  · exact ((h.zero.mul l.two).add (h.one.mul l.one)).add (h.two.mul l.zero)

theorem left (h : JetLocal N d i j f) (a : Jet2 ℂ) :
    JetLocal N d i j (fun x ↦ a * f x) := by
  simpa only [zero_add] using (const (d := 0) a).mul h

theorem right (h : JetLocal N d i j f) (a : Jet2 ℂ) :
    JetLocal N d i j (fun x ↦ f x * a) :=
  h.mul (const (d := 0) _)

theorem sum {ι : Type*} (s : Finset ι) {F : Frame → ι → Jet2 ℂ}
    (h : ∀ t ∈ s, JetLocal N d i j (fun x ↦ F x t)) :
    JetLocal N d i j (fun x ↦ ∑ t ∈ s, F x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact vanish
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun t ht ↦ h t (mem_insert_of_mem ht))

theorem list {ι : Type*} (s : List ι) {F : Frame → ι → Jet2 ℂ}
    (h : ∀ t ∈ s, JetLocal N d i j (fun x ↦ F x t)) :
    JetLocal N d i j (fun x ↦ (s.map (F x)).sum) := by
  induction s with
  | nil => exact vanish
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht))

end JetLocal

/-! ## Rectangular tori

The background varies along the first chain coordinate. The time direction
is the next coordinate and can have either the full or half period. -/

def point (θ : Frame) (p q r : Circle) : Frame :=
  ![θ 0, θ 1 * p, θ 2 * q, θ 3 * r]

def density (N T : ℕ) (θ : Frame) (f : Frame → ℂ) :=
  average T fun p ↦ average N fun q ↦ average N fun r ↦ f (point θ p q r)

theorem average_sub (N : ℕ) (f g : Circle → ℂ) :
    average N (fun z ↦ f z - g z) = average N f - average N g := by
  simp only [average, sum_sub_distrib, mul_sub]

theorem average_norm {N : ℕ} (hN : 0 < N) {f : Circle → ℂ} {b : ℝ}
    (h : ∀ j, ‖f (grid N j)‖ ≤ b) : ‖average N f‖ ≤ b := by
  rw [average, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ (show 0 < (N : ℝ) by exact_mod_cast hN)).mpr
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := range N) (fun j _ ↦ h j))

theorem density_difference {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    {f g : Frame → ℂ} (θ : Frame) {b : ℝ}
    (h : ∀ j k l, ‖f (point θ (grid T j) (grid N k) (grid N l)) -
      g (point θ (grid T j) (grid N k) (grid N l))‖ ≤ b) :
    ‖density N T θ f - density N T θ g‖ ≤ b := by
  unfold density
  rw [← average_sub]
  refine average_norm hT fun j ↦ ?_
  rw [← average_sub]
  refine average_norm hN fun k ↦ ?_
  rw [← average_sub]
  exact average_norm hN fun l ↦ h j k l

theorem average_swap (M N : ℕ) (f : Circle → Circle → ℂ) :
    average M (fun u ↦ average N (f u)) = average N (fun v ↦ average M (fun u ↦ f u v)) := by
  unfold average
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_comm, mul_left_comm]

theorem Local.grid_identity {N d i : ℕ} {f : Frame → ℂ}
    (h : Local N d i i f) {T S : ℕ} (hN : d < N) (hT : d < T) (hS : d < S)
    (θ φ : Frame) : density N T θ f = density N S φ f := by
  let F (x y z w : Circle) := f ![x, y, z, w]
  have h0 (y z w : Circle) : F (θ 0) y z w = F (φ 0) y z w := by
    have hm (x u : Circle) : move ![x, y, z, w] 0 u = ![x * u, y, z, w] := by
      funext a
      fin_cases a <;> simp [move]
    have hb : Band d (fun x ↦ F x y z w) := by
      simpa only [hm, one_mul] using h.band ![1, y, z, w] 0
    refine hb.constant_of_invariant hN (fun x p ↦ ?_) _ _
    simpa only [hm, phase_diag, one_mul] using h.turn ![x, y, z, w] p
  have h1 (z w : Circle) :
      average T (fun p ↦ F (φ 0) (θ 1 * p) z w) =
      average S (fun p ↦ F (φ 0) (φ 1 * p) z w) := by
    have hm (u : Circle) : move ![φ 0, 1, z, w] 1 u = ![φ 0, u, z, w] := by
      funext a
      fin_cases a <;> simp [move]
    have hb : Band d (fun u ↦ F (φ 0) u z w) := by
      simpa only [hm] using h.band ![φ 0, 1, z, w] 1
    exact hb.grid_change hT hS (θ 1) (φ 1)
  have h2 (y w : Circle) :
      average N (fun q ↦ F (φ 0) y (θ 2 * q) w) =
      average N (fun q ↦ F (φ 0) y (φ 2 * q) w) := by
    have hm (u : Circle) : move ![φ 0, y, 1, w] 2 u = ![φ 0, y, u, w] := by
      funext a
      fin_cases a <;> simp [move]
    have hb : Band d (fun u ↦ F (φ 0) y u w) := by
      simpa only [hm] using h.band ![φ 0, y, 1, w] 2
    exact hb.grid_change hN hN (θ 2) (φ 2)
  have h3 (y z : Circle) :
      average N (fun r ↦ F (φ 0) y z (θ 3 * r)) =
      average N (fun r ↦ F (φ 0) y z (φ 3 * r)) := by
    have hm (u : Circle) : move ![φ 0, y, z, 1] 3 u = ![φ 0, y, z, u] := by
      funext a
      fin_cases a <;> simp [move]
    have hb : Band d (fun u ↦ F (φ 0) y z u) := by
      simpa only [hm] using h.band ![φ 0, y, z, 1] 3
    exact hb.grid_change hN hN (θ 3) (φ 3)
  have h23 (y : Circle) :
      average N (fun q ↦ average N (fun r ↦ F (φ 0) y (θ 2 * q) (θ 3 * r))) =
      average N (fun q ↦ average N (fun r ↦ F (φ 0) y (φ 2 * q) (φ 3 * r))) := by
    simp_rw [h3]
    conv_lhs => rw [average_swap N N]
    conv_rhs => rw [average_swap N N]
    simp_rw [h2]
  change average T (fun p ↦ average N (fun q ↦ average N
    (fun r ↦ F (θ 0) (θ 1 * p) (θ 2 * q) (θ 3 * r)))) =
    average S (fun p ↦ average N (fun q ↦ average N
      (fun r ↦ F (φ 0) (φ 1 * p) (φ 2 * q) (φ 3 * r))))
  simp_rw [h0, h23]
  rw [average_swap T N, average_swap S N]
  congr 1
  funext q
  rw [average_swap T N, average_swap S N]
  simp_rw [h1]

/-! ## Matrix products and the uniform passage off the grid -/

open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

variable {I : Type*}

def Kernel (N d : ℕ) (x : I → ℕ) (A : Frame → Matrix I I ℂ) :=
  ∀ i j, Local N d (x i) (x j) (fun z ↦ A z i j)

namespace Kernel

variable {N d e : ℕ} {x : I → ℕ} {A B : Frame → Matrix I I ℂ}

theorem zero : Kernel N d x (fun _ ↦ 0) := fun _ _ ↦ Local.zero

theorem one [DecidableEq I] : Kernel N d x (fun _ ↦ 1) := by
  intro i j
  by_cases h : i = j
  · subst j; exact Local.const _
  simp only [Matrix.one_apply, ite_eq_right h]
  exact Local.zero

theorem mono (h : Kernel N d x A) (he : d ≤ e) : Kernel N e x A :=
  fun i j ↦ (h i j).mono he

theorem add (h : Kernel N d x A) (g : Kernel N d x B) :
    Kernel N d x (fun z ↦ A z + B z) := fun i j ↦ (h i j).add (g i j)

theorem sub (h : Kernel N d x A) (g : Kernel N d x B) :
    Kernel N d x (fun z ↦ A z - B z) := fun i j ↦ (h i j).sub (g i j)

theorem scale (h : Kernel N d x A) (c : ℂ) :
    Kernel N d x (fun z ↦ c • A z) := fun i j ↦ (h i j).scale c

theorem mul [Fintype I] (h : Kernel N d x A) (g : Kernel N e x B) :
    Kernel N (d + e) x (fun z ↦ A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Local.sum _ fun k _ ↦ (h i k).mul (g k j)

theorem trace [Fintype I] (h : Kernel N d x A) : Local N d 0 0 (fun z ↦ (A z).trace) := by
  simp only [Matrix.trace, Matrix.diag]
  apply Local.sum
  intro i _
  exact ⟨(h i i).band, fun z p ↦ by simpa only [phase_diag] using (h i i).turn z p⟩

variable [Fintype I] [DecidableEq I]

theorem grid_bound (h : Kernel N d x A) (z : Frame) (p : ℕ) :
    ‖A (move z 0 (grid N p))‖ ≤ ‖A z‖ := by
  let D (σ : ℤ) := Matrix.diagonal (fun i ↦ wave (σ * x i) (grid N p))
  have hd (σ : ℤ) : ‖D σ‖ ≤ 1 := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ (wave_norm _ _).le
  have he : A (move z 0 (grid N p)) = D (-1) * A z * D 1 := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change A _ _ _ = wave _ _ * A z i j * wave _ _
    rw [(h i j).turn, phase, sub_eq_neg_add, wave_add, neg_one_mul, one_mul]
    ring
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  have hb := (norm_mul_le (D (-1)) (A z)).trans
    (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
  simpa only [one_mul, mul_one] using mul_le_mul hb (hd 1) (norm_nonneg _) (by positivity)

theorem move_bound (h : Kernel N d x A) (hN : 2 * d < N) (z : Frame) (a : Fin 4)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ p, ‖A (move z a (grid N p))‖ ≤ b)
    {ε : ℝ} {u : Circle} (hu : drift d u ≤ ε) :
    ‖A (move z a u)‖ ≤ (1 + ε) * b :=
  (norm_shift (A := fun v ↦ A (move z a v)) hN (fun i j ↦ (h i j).band z a) hg u).trans
    (mul_le_mul_of_nonneg_right (by gcongr) hb)

theorem transfer (h : Kernel N d x A) (hN : 2 * d < N)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ p q r, ‖A (samples N 0 p q r)‖ ≤ b)
    {ε : ℝ} (he : 0 ≤ ε) (θ : Frame) (hu : ∀ i, drift d (θ i) ≤ ε)
    (p q r : ℕ) :
    ‖A (point θ (grid N p) (grid N q) (grid N r))‖ ≤ (1 + ε) ^ 4 * b := by
  have hg' (j k : ℕ) : grid N j * grid N k = grid N (j + k) := (pow_add _ _ _).symm
  have h0 (i j k : ℕ) :
      ‖A ![θ 0, grid N i, grid N j, grid N k]‖ ≤ (1 + ε) * b := by
    have ht := h.move_bound hN (samples N 0 i j k) 0 hb
      (fun m ↦ (h.grid_bound _ m).trans (hg i j k)) (hu 0)
    have eq : move (samples N 0 i j k) 0 (θ 0) = ![θ 0, grid N i, grid N j, grid N k] := by
      funext a
      fin_cases a <;> simp [move, samples, grid]
    rwa [eq] at ht
  have h1 (j k : ℕ) :
      ‖A ![θ 0, θ 1 * grid N p, grid N j, grid N k]‖ ≤ (1 + ε) * ((1 + ε) * b) := by
    have eq (u : Circle) : move ![θ 0, grid N p, grid N j, grid N k] 1 u =
        ![θ 0, u * grid N p, grid N j, grid N k] := by
      funext a
      fin_cases a <;> simp [move, mul_comm]
    rw [← eq]
    refine h.move_bound hN _ 1 (by positivity) (fun i ↦ ?_) (hu 1)
    rw [eq, hg']
    exact h0 _ j k
  have h2 (k : ℕ) :
      ‖A ![θ 0, θ 1 * grid N p, θ 2 * grid N q, grid N k]‖ ≤
        (1 + ε) * ((1 + ε) * ((1 + ε) * b)) := by
    have eq (u : Circle) : move ![θ 0, θ 1 * grid N p, grid N q, grid N k] 2 u =
        ![θ 0, θ 1 * grid N p, u * grid N q, grid N k] := by
      funext a
      fin_cases a <;> simp [move, mul_comm]
    rw [← eq]
    refine h.move_bound hN _ 2 (by positivity) (fun j ↦ ?_) (hu 2)
    rw [eq, hg']
    exact h1 _ k
  have eq (u : Circle) : move ![θ 0, θ 1 * grid N p, θ 2 * grid N q, grid N r] 3 u =
      ![θ 0, θ 1 * grid N p, θ 2 * grid N q, u * grid N r] := by
    funext a
    fin_cases a <;> simp [move, mul_comm]
  unfold point
  rw [← eq]
  have ht : (1 + ε) ^ 4 * b = (1 + ε) * ((1 + ε) * ((1 + ε) * ((1 + ε) * b))) := by ring
  rw [ht]
  refine h.move_bound hN _ 3 (by positivity) (fun k ↦ ?_) (hu 3)
  rw [eq, hg']
  exact h2 _

end Kernel

/-! ## Approximating the inverse, with a bound at every truncation order -/

variable [DecidableEq I]

def step (r : ℝ) (A : Matrix I I ℂ) := 1 - (r : ℂ) • A

variable [Fintype I]

def truncateInv (r : ℝ) (A : Matrix I I ℂ) : ℕ → Matrix I I ℂ
  | 0 => 0
  | n + 1 => (r : ℂ) • (1 : Matrix I I ℂ) + step r A * truncateInv r A n

omit [Fintype I] in
theorem Kernel.step_bound {N d : ℕ} {x : I → ℕ} {A : Frame → Matrix I I ℂ}
    (h : Kernel N d x A) (r : ℝ) : Kernel N d x (fun z ↦ step r (A z)) :=
  Kernel.one.sub (h.scale r)

theorem Kernel.truncation {N d : ℕ} {x : I → ℕ} {A : Frame → Matrix I I ℂ}
    (h : Kernel N d x A) (r : ℝ) (n : ℕ) :
    Kernel N (n * d) x (fun z ↦ truncateInv r (A z) n) := by
  induction n with
  | zero => exact Kernel.zero
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (Kernel.one.scale (r : ℂ)).add ((h.step_bound r).mul ih)

def inverseCost (r q : ℝ) := r / (1 - q)

theorem inverseCost_nonneg {r q : ℝ} (hr : 0 ≤ r) (hq : q < 1) :
    0 ≤ inverseCost r q := div_nonneg hr (by linarith)

theorem inverse_control (A : Matrix I I ℂ) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : q < 1) (hb : ‖step r A‖ ≤ q) :
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ inverseCost r q ∧
      ∀ n, ‖truncateInv r A n‖ ≤ inverseCost r q ∧
        ‖A⁻¹ - truncateInv r A n‖ ≤ inverseCost r q * q ^ n := by
  have hu : IsUnit A.det := by
    have uh := isUnit_one_sub_of_norm_lt_one (hb.trans_lt hlt)
    rw [step, sub_sub_cancel, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul] at uh
    exact isUnit_of_mul_isUnit_right uh
  have eq : A⁻¹ = (r : ℂ) • (1 : Matrix I I ℂ) + step r A * A⁻¹ := by
    rw [step, sub_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hu, one_mul, add_sub_cancel]
  have hp : 0 < 1 - q := sub_pos.mpr hlt
  have hi : ‖(r : ℂ) • (1 : Matrix I I ℂ)‖ ≤ r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr opNorm_one_le
  have hbound (V : Matrix I I ℂ) :
      ‖(r : ℂ) • (1 : Matrix I I ℂ) + step r A * V‖ ≤ r + q * ‖V‖ :=
    (norm_add_le _ _).trans (add_le_add hi ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))
  have hv := hbound A⁻¹
  rw [← eq] at hv
  have hi' : ‖A⁻¹‖ ≤ inverseCost r q := (le_div_iff₀ hp).mpr (by linarith)
  refine ⟨hu, hi', fun n ↦ ?_⟩
  induction n with
  | zero => simpa [truncateInv] using And.intro (inverseCost_nonneg hr hlt) hi'
  | succ n ih =>
    rw [truncateInv]
    constructor
    · refine (hbound _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.1 hq)).trans ?_)
      have hh : inverseCost r q * (1 - q) = r := div_mul_cancel₀ r hp.ne'
      linarith
    · have he : A⁻¹ - ((r : ℂ) • (1 : Matrix I I ℂ) + step r A * truncateInv r A n) =
          step r A * (A⁻¹ - truncateInv r A n) := by
        rw [mul_sub]
        exact congrArg (fun X ↦ X - ((r : ℂ) • (1 : Matrix I I ℂ) + step r A *
          truncateInv r A n)) eq |>.trans (add_sub_add_left_eq_sub ..)
      rw [he]
      exact (norm_mul_le _ _).trans ((mul_le_mul hb ih.2 (norm_nonneg _) hq).trans
        (by rw [pow_succ]; exact le_of_eq (by ring)))

theorem norm_trace (A : Matrix I I ℂ) : ‖A.trace‖ ≤ Fintype.card I * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ norm_entry_le_opNorm A i i)

def response (V L P : Matrix I I ℂ) :=
  (V * P).trace - (1 / 2 : ℂ) * (V * L * (V * L)).trace

def responseCost (K b : ℝ) := K * b + K * b * (K * b)

theorem response_error (V W L P : Matrix I I ℂ) {b K t : ℝ}
    (hv : ‖V‖ ≤ K) (hw : ‖W‖ ≤ K) (hl : ‖L‖ ≤ b) (hp : ‖P‖ ≤ b)
    (hd : ‖V - W‖ ≤ K * t) :
    ‖response V L P - response W L P‖ ≤ Fintype.card I * responseCost K b * t := by
  have prod (A B : Matrix I I ℂ) {x y : ℝ} (ha : ‖A‖ ≤ x) (hc : ‖B‖ ≤ y) :
      ‖A * B‖ ≤ x * y :=
    (norm_mul_le _ _).trans (mul_le_mul ha hc (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h1 : ‖V * P - W * P‖ ≤ K * t * b := by rw [← sub_mul]; exact prod _ _ hd hp
  have h2 : ‖V * L * (V * L) - W * L * (W * L)‖ ≤ K * t * b * (K * b) + K * b * (K * t * b) := by
    have he : V * L * (V * L) - W * L * (W * L) =
        ((V - W) * L) * (V * L) + W * L * ((V - W) * L) := by
      rw [sub_mul, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (prod _ _ (prod _ _ hd hl) (prod _ _ hv hl))
      (prod _ _ (prod _ _ hw hl) (prod _ _ hd hl)))
  unfold response
  rw [sub_sub_sub_comm, ← mul_sub, ← Matrix.trace_sub, ← Matrix.trace_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  refine (add_le_add ((norm_trace _).trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
    (mul_le_mul_of_nonneg_left ((norm_trace _).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity))).trans ?_
  unfold responseCost
  exact le_of_eq (by ring)

def approxResponse (r : ℝ) (n : ℕ) (A : Matrix I I (Jet2 ℂ)) :=
  response (truncateInv r (A.map Jet2.c0) n) (A.map Jet2.c1) (A.map Jet2.c2)

theorem logDet_error (A : Matrix I I (Jet2 ℂ)) {r q b : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hlt : q < 1)
    (hs : ‖step r (A.map Jet2.c0)‖ ≤ q)
    (hl : ‖A.map Jet2.c1‖ ≤ b) (hp : ‖A.map Jet2.c2‖ ≤ b) (n : ℕ) :
    ‖logDetJet2 A - approxResponse r n A‖ ≤
      Fintype.card I * responseCost (inverseCost r q) b * q ^ n := by
  obtain ⟨_, hv, h⟩ := inverse_control _ hr hq hlt hs
  exact response_error _ _ _ _ hv (h n).1 hl hp (h n).2

/-! ## The comparison after all three transverse momentum sums -/

def JetKernel (N d : ℕ) (x : I → ℕ) (A : Frame → Matrix I I (Jet2 ℂ)) :=
  ∀ i j, JetLocal N d (x i) (x j) (fun z ↦ A z i j)

variable {N d : ℕ} {x : I → ℕ} {A : Frame → Matrix I I (Jet2 ℂ)}

omit [Fintype I] [DecidableEq I] in
theorem JetKernel.constant (h : JetKernel N d x A) :
    Kernel N d x (fun z ↦ (A z).map Jet2.c0) := fun i j ↦ (h i j).zero

omit [Fintype I] [DecidableEq I] in
theorem JetKernel.first (h : JetKernel N d x A) :
    Kernel N d x (fun z ↦ (A z).map Jet2.c1) := fun i j ↦ (h i j).one

omit [Fintype I] [DecidableEq I] in
theorem JetKernel.second (h : JetKernel N d x A) :
    Kernel N d x (fun z ↦ (A z).map Jet2.c2) := fun i j ↦ (h i j).two

theorem JetKernel.truncated (h : JetKernel N d x A) (r : ℝ) (n : ℕ) :
    Local N (2 * ((n + 1) * d)) 0 0 (fun z ↦ approxResponse r n (A z)) := by
  have hi := h.constant.truncation r n
  have h1 := hi.mul h.first
  rw [Nat.add_mul, one_mul, two_mul]
  exact ((hi.mul h.second).trace.mono (Nat.le_add_right _ _)).sub
    ((h1.mul h1).trace.scale (1 / 2))

theorem subgrid {M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) (j : ℕ) :
    ∃ i, grid M j = grid N i := by
  let : NeZero N := ⟨hN.ne'⟩
  have h : IsPrimitiveRoot (tick N : ℂ) N := by
    have ht : (tick N : ℂ) = Complex.exp (2 * Real.pi * Complex.I / N) := by
      rw [tick, Circle.coe_exp]
      push_cast
      ring_nf
    rw [ht]
    exact Complex.isPrimitiveRoot_exp N hN.ne'
  have hh : (grid M j : ℂ) ^ N = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul, ← Circle.coe_pow, grid_pow hM, Circle.coe_one, one_pow]
  obtain ⟨i, _, hi⟩ := h.eq_pow_of_pow_eq_one hh
  refine ⟨i, Subtype.ext ?_⟩
  simpa only [grid, Circle.coe_pow] using hi.symm

/-- A bound only on the original antiperiodic samples. The real parameter
`r` scales the zero-order matrix before the inverse expansion. -/
structure SampleBound (N : ℕ) (A : Frame → Matrix I I (Jet2 ℂ)) (r q b : ℝ) : Prop where
  step_le : ∀ p u v, ‖step r ((A (samples N 0 p u v)).map Jet2.c0)‖ ≤ q
  first_le : ∀ p u v, ‖(A (samples N 0 p u v)).map Jet2.c1‖ ≤ b
  second_le : ∀ p u v, ‖(A (samples N 0 p u v)).map Jet2.c2‖ ≤ b

def increase (ε c : ℝ) := (1 + ε) ^ 4 * c

def errorCost (r q b ε : ℝ) := responseCost (inverseCost r (increase ε q)) (increase ε b)

theorem periodic_control {r q b ε : ℝ} (h : JetKernel N d x A)
    (hN : 2 * d < N) (hr : 0 ≤ r) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (he : 0 ≤ ε) (hlt : increase ε q < 1) (hg : SampleBound N A r q b)
    {T : ℕ} (hT : 0 < T) (hd : T ∣ N) (θ : Frame) (ht : ∀ i, drift d (θ i) ≤ ε)
    (n : ℕ) :
    (∀ p u v, let z := point θ (grid T p) (grid N u) (grid N v)
              IsUnit ((A z).map Jet2.c0).det ∧
                ‖((A z).map Jet2.c0)⁻¹‖ ≤ inverseCost r (increase ε q)) ∧
    ‖density N T θ (fun z ↦ logDetJet2 (A z)) -
      density N T θ (fun z ↦ approxResponse r n (A z))‖ ≤
      Fintype.card I * errorCost r q b ε * increase ε q ^ n := by
  have h0 : 0 < N := by omega
  have hs := (h.constant.step_bound r).transfer hN hq hg.step_le he θ ht
  have h1 := h.first.transfer hN hb hg.first_le he θ ht
  have h2 := h.second.transfer hN hb hg.second_le he θ ht
  have hq' : 0 ≤ increase ε q := by unfold increase; positivity
  constructor
  · intro p u v
    obtain ⟨j, hj⟩ := subgrid h0 hT hd p
    rw [hj]
    obtain ⟨hu, hi, _⟩ := inverse_control _ hr hq' hlt (hs j u v)
    exact ⟨hu, hi⟩
  · apply density_difference h0 hT
    intro p u v
    obtain ⟨j, hj⟩ := subgrid h0 hT hd p
    rw [hj]
    exact logDet_error _ hr hq' hlt (hs j u v) (h1 j u v) (h2 j u v) n

theorem periodic_comparison {r q b ε : ℝ} (h : JetKernel N d x A)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (he : 0 ≤ ε) (hlt : increase ε q < 1) (hg : SampleBound N A r q b)
    {T S : ℕ} (ht : T ∣ N) (hs : S ∣ N) (θ φ : Frame)
    (hθ : ∀ i, drift d (θ i) ≤ ε) (hφ : ∀ i, drift d (φ i) ≤ ε)
    (n : ℕ) (hN : 2 * ((n + 1) * d) < N)
    (hT : 2 * ((n + 1) * d) < T) (hS : 2 * ((n + 1) * d) < S) :
    ‖density N T θ (fun z ↦ logDetJet2 (A z)) -
      density N S φ (fun z ↦ logDetJet2 (A z))‖ ≤
      2 * (Fintype.card I * errorCost r q b ε * increase ε q ^ n) := by
  have hn : 2 * d < N := by rw [Nat.add_mul, one_mul] at hN; omega
  have h1 := (periodic_control h hn hr hq hb he hlt hg (by omega) ht θ hθ n).2
  have h2 := (periodic_control h hn hr hq hb he hlt hg (by omega) hs φ hφ n).2
  rw [(h.truncated r n).grid_identity hN hT hS θ φ] at h1
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h1 ((norm_sub_rev _ _).le.trans h2))

/-! ## Turning the real-part floor into a contraction at the sampled points -/

open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D

def relax (m B : ℝ) := m / (1 + B ^ 2 + m ^ 2)

def shrink (m B : ℝ) := Real.sqrt (1 - m * relax m B)

theorem relax_pos {m : ℝ} (hm : 0 < m) (B : ℝ) : 0 < relax m B := by
  unfold relax
  positivity

theorem shrink_lt {m : ℝ} (hm : 0 < m) (B : ℝ) : shrink m B < 1 := by
  rw [shrink, Real.sqrt_lt' zero_lt_one]
  nlinarith [mul_pos hm (relax_pos hm B)]

theorem length_step (H : Matrix I I ℂ) (r : ℝ) (v : I → ℂ) :
    nsq (step r H *ᵥ v) = nsq v - 2 * r * reForm H v + r ^ 2 * nsq (H *ᵥ v) := by
  have he (w z : ℂ) : Complex.normSq (w - r * z) =
      Complex.normSq w - 2 * r * (star w * z).re + r ^ 2 * Complex.normSq z := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [step, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [nsq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he, reForm, dotProduct,
    Complex.re_sum, Pi.star_apply, sum_add_distrib, sum_sub_distrib, Finset.mul_sum]

theorem step_contraction {m B : ℝ} (hm : 0 < m)
    (H : Matrix I I ℂ) (hB : ‖H‖ ≤ B)
    (hf : ∀ v, m * nsq v ≤ reForm H v) :
    ‖step (relax m B) H‖ ≤ shrink m B := by
  let r := relax m B
  have hr : 0 < r := relax_pos hm B
  have he : r * (1 + B ^ 2 + m ^ 2) = m := div_mul_cancel₀ _ (by positivity)
  have h1 : m * r ≤ 1 := by
    dsimp [r, relax]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg B]
  have h2 : r * B ^ 2 ≤ m := by
    nlinarith [mul_nonneg hr.le (sq_nonneg m)]
  refine opNorm_le_of_sum_normSq_le _ (Real.sqrt_nonneg _) (fun v ↦ ?_)
  change nsq (step r H *ᵥ v) ≤ Real.sqrt (1 - m * r) ^ 2 * nsq v
  rw [length_step, Real.sq_sqrt (by linarith)]
  have h3 : nsq (H *ᵥ v) ≤ B ^ 2 * nsq v := length_of_bound H hB v
  have h4 := mul_le_mul_of_nonneg_left (hf v) hr.le
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
  have h6 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hr.le (nsq_nonneg v))
  linarith

theorem sample_slack {q : ℝ} (hq : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ increase ε q < 1 := by
  have hc : Continuous (fun t ↦ increase t q) := by unfold increase; fun_prop
  have he : increase 0 q < 1 := by simpa [increase] using hq
  have ht := hc.continuousAt.eventually (gt_mem_nhds he)
  have he' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), increase t q < 1 :=
    ht.filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hk⟩ := (eventually_mem_nhdsWithin.and he').exists
  exact ⟨u, hu, hk⟩

/-! ## Wilson paths with a constant phase on each forward link -/

open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.RowAndColumnBoundsForTheCentredWilsonWalks4D

section WilsonPaths

variable {M : ℕ}

def baseE (M : ℕ) (k : Fin 8) : Fin 4 → ℂ :=
  let T := aliasTriple M 0 0 0 k
  ![1, phE M T.1, phE M T.2.1, phE M T.2.2]

def momentum (M : ℕ) (k : Fin 8) (z : Frame) (a : Fin 4) := (z a : ℂ) * baseE M k a

theorem grid_phase (M : ℕ) (hm : 0 < M) (p b : ℕ) :
    (grid (2 * M) p : ℂ) * phE M (0 + M * b) = phE M (p + M * b) := by
  have ht : (tick (2 * M) : ℂ) = (complexPhases (2 * M)).e 2 := by
    rw [tick, Circle.coe_exp]
    simp only [complexPhases]
    push_cast
    ring_nf
  have L := complexPhases_law (2 * M) (by omega)
  rw [grid, Circle.coe_pow, ht, ← L.e_mul, phE, phE, ← L.e_add]
  congr 1
  ring

theorem sample_momentum (hm : 0 < M) (p q r : ℕ) (k : Fin 8) :
    let z := samples (2 * M) 0 p q r
    let T := aliasTriple M p q r k
    momentum M k z 1 = phE M T.1 ∧ momentum M k z 2 = phE M T.2.1 ∧
      momentum M k z 3 = phE M T.2.2 :=
  ⟨grid_phase M hm p _, grid_phase M hm q _, grid_phase M hm r _⟩

theorem forward_index (x : Fin N) :
    (nxt0 x).val = x.val + 1 ∨ ((nxt0 x).val = 0 ∧ x.val + 1 = N) := by
  by_cases h : x.val + 1 = N
  · exact Or.inr ⟨by simp [nxt0, h], h⟩
  exact Or.inl (Nat.mod_eq_of_lt (by omega))

theorem link_phase (a : Fin 4) (x : Fin N) :
    Local N 1 x.val (inx a x).val (fun z ↦ (z a : ℂ)) := by
  by_cases h : a = 0
  · subst a
    exact Local.forward ((Nat.zero_le x.val).trans_lt x.isLt) (forward_index x)
  simpa [inx, h] using (Local.transverse (N := N) (i := x.val) h)

def factor (M : ℕ) (c : Bool) (k : Fin 8) (z : Frame) (a : Fin 4) (x : Fin (2 * M)) :=
  Jet2.C (z a : ℂ) *
    adjFac c true (baseE M k 1) (baseE M k 2) (baseE M k 3) a x

def reverseFactor (M : ℕ) (c : Bool) (k : Fin 8) (z : Frame) (a : Fin 4)
    (x : Fin (2 * M)) :=
  Jet2.C (conj (z a : ℂ)) *
    adjFac c false (conj (baseE M k 1)) (conj (baseE M k 2)) (conj (baseE M k 3)) a x

theorem factor_local (c : Bool) (k : Fin 8) (a : Fin 4) (x : Fin (2 * M)) :
    JetLocal (2 * M) 1 x.val (inx a x).val (fun z ↦ factor M c k z a x) :=
  (JetLocal.lift (link_phase a x)).right _

theorem reverse_local (c : Bool) (k : Fin 8) (a : Fin 4) (x : Fin (2 * M)) :
    JetLocal (2 * M) 1 (inx a x).val x.val (fun z ↦ reverseFactor M c k z a x) :=
  (JetLocal.lift (link_phase a x).star).right _

theorem single_local {d y : ℕ} (a : Fin 4) (x : Fin N) (j : Idx N)
    {f : Frame → Jet2 ℂ} (h : JetLocal N d y x.val f) :
    JetLocal N d y j.2.val (fun z ↦ (Pi.single (a, x) (f z) : Idx N → Jet2 ℂ) j) := by
  by_cases he : j = (a, x)
  · subst j; simpa only [Pi.single_eq_same] using h
  simp only [Pi.single_eq_of_ne he]
  exact JetLocal.vanish

theorem walk_local (c : Bool) (k : Fin 8) (j : Idx (2 * M))
    (l : List (Fin 4 × Bool)) (x : Fin (2 * M)) {d y : ℕ} {w : Frame → Jet2 ℂ}
    (hw : JetLocal (2 * M) d y x.val w) :
    JetLocal (2 * M) (d + l.length) y j.2.val
      (fun z ↦ walkRead inx ipv (factor M c k z) (reverseFactor M c k z) l x (w z) j) := by
  induction l generalizing x w d with
  | nil => exact JetLocal.vanish
  | cons s l ih =>
    have he : d + (s :: l).length = d + 1 + l.length := by simp; omega
    rw [he]
    by_cases hs : s.2 = true
    · simp only [walkRead, hs, ↓reduceIte, Pi.add_apply]
      have hf := reverse_local c k s.1 (ipv s.1 x)
      rw [inx_ipv] at hf
      have ht := hw.mul hf
      exact ((single_local s.1 _ j ht.neg).mono (by omega)).add (ih _ ht)
    · simp only [walkRead, ite_eq_right hs, Pi.add_apply]
      exact ((single_local s.1 x j hw).mono (by omega)).add
        (ih _ (hw.mul (factor_local c k s.1 x)))

def readPath (c : Bool) (k : Fin 8) (z : Frame) (l : List (Fin 4 × Bool))
    (x : Fin (2 * M)) :=
  walkRead inx ipv (factor M c k z) (reverseFactor M c k z) l x 1

theorem path_local (c : Bool) (k : Fin 8) (l : List (Fin 4 × Bool))
    (x : Fin (2 * M)) (j : Idx (2 * M)) :
    JetLocal (2 * M) l.length x.val j.2.val (fun z ↦ readPath c k z l x j) := by
  unfold readPath
  simpa only [zero_add] using walk_local c k j l x (JetLocal.const (d := 0) 1)

def wireRead (c : Bool) (k : Fin 8) (z : Frame) (μ : Fin 4) (X : Fin M)
    (j : Idx (2 * M)) :=
  avg μ fun η σ ↦ pathWeight M c μ X η σ *
    readPath c k z (stapledWalk μ η σ) (dblPos X) j

def cornerRead (c : Bool) (k : Fin 8) (z : Frame) (x : Fin (2 * M))
    (j : Idx (2 * M)) :=
  avgC fun η σ ↦ cenWeight M c x η σ * readPath c k z (outList η σ) x j

theorem wire_local (c : Bool) (k : Fin 8) (μ : Fin 4) (X : Fin M) (j : Idx (2 * M)) :
    JetLocal (2 * M) 10 (dblPos X).val j.2.val (fun z ↦ wireRead c k z μ X j) := by
  unfold wireRead avg
  apply JetLocal.left
  apply JetLocal.sum
  intro η _
  apply JetLocal.sum
  intro σ _
  exact ((path_local _ _ _ _ _).mono (stapled_length μ η σ)).left _

theorem corner_local (c : Bool) (k : Fin 8) (x : Fin (2 * M)) (j : Idx (2 * M)) :
    JetLocal (2 * M) 4 x.val j.2.val (fun z ↦ cornerRead c k z x j) := by
  unfold cornerRead avgC
  apply JetLocal.left
  apply JetLocal.sum
  intro η _
  apply JetLocal.sum
  intro σ _
  exact ((path_local _ _ _ _ _).mono (out_length η σ)).left _

def twoLinks (c : Bool) (k : Fin 8) (z : Frame) (μ : Fin 4) (X : Fin M) :=
  Jet2.C (z μ : ℂ) * Jet2.C (z μ : ℂ) *
    centredStep M c (baseE M k 1) (baseE M k 2) (baseE M k 3) μ X

theorem two_local (c : Bool) (k : Fin 8) (μ : Fin 4) (X : Fin M) :
    JetLocal (2 * M) 2 (dblPos X).val (endPos μ X).val (fun z ↦ twoLinks c k z μ X) := by
  have h := (JetLocal.lift (link_phase μ (dblPos X))).mul
    (JetLocal.lift (link_phase μ (inx μ (dblPos X))))
  have he : inx μ (inx μ (dblPos X)) = endPos μ X := by
    unfold endPos inx
    split <;> rfl
  rw [he] at h
  exact h.right _

def readMatrix (M : ℕ) (c : Bool) (z : Frame) :
    Matrix (Idx M) (Idx (2 * M) × Fin 8) (Jet2 ℂ) :=
  Matrix.of fun i j ↦
    cenTurn M c (dblPos i.2) * wireRead c j.2 z i.1 i.2 j.1 -
      cornerRead c j.2 z (dblPos i.2) j.1 +
      twoLinks c j.2 z i.1 i.2 * cornerRead c j.2 z (endPos i.1 i.2) j.1

theorem read_local (c : Bool) (i : Idx M) (j : Idx (2 * M) × Fin 8) :
    JetLocal (2 * M) 10 (dblPos i.2).val j.1.2.val (fun z ↦ readMatrix M c z i j) :=
  (((wire_local c j.2 i.1 i.2 j.1).left _).sub
    ((corner_local c j.2 (dblPos i.2) j.1).mono (by decide))).add
    (((two_local c j.2 i.1 i.2).mul (corner_local c j.2 (endPos i.1 i.2) j.1)).mono
      (by decide))

end WilsonPaths

/-! ## Recovering the registered centred reading on the original grid -/

section ReadingSamples

variable {M : ℕ}

theorem sample_step_phase (p q r : ℕ) (a : Fin 4) (u v w : ℂ) :
    let z := samples (2 * M) 0 p q r
    Jet2.C (z a : ℂ) * cstFac u v w a =
      cstFac (z 1 * u) (z 2 * v) (z 3 * w) a := by
  intro z
  have hz : (z 0 : ℂ) = 1 := by simp [z, samples, grid]
  have hc : Jet2.C (1 : ℂ) = 1 := rfl
  fin_cases a <;> simp [cstFac, hz, hc, Jet2.C_mul]

theorem sample_inverse_phase (p q r : ℕ) (a : Fin 4) (u v w : ℂ) :
    let z := samples (2 * M) 0 p q r
    Jet2.C (conj (z a : ℂ)) * cstFac (conj u) (conj v) (conj w) a =
      cstFac (conj (z 1 * u)) (conj (z 2 * v)) (conj (z 3 * w)) a := by
  intro z
  have hz : (z 0 : ℂ) = 1 := by simp [z, samples, grid]
  have hc : Jet2.C (1 : ℂ) = 1 := rfl
  fin_cases a <;> simp [cstFac, hz, hc, Jet2.C_mul]

theorem sample_factors (hm : 0 < M) (c : Bool) (p q r : ℕ) (k : Fin 8) :
    let z := samples (2 * M) 0 p q r
    let T := aliasTriple M p q r k
    factor M c k z = adjFac c true (phE M T.1) (phE M T.2.1) (phE M T.2.2) ∧
    reverseFactor M c k z = adjFac c false (conj (phE M T.1))
      (conj (phE M T.2.1)) (conj (phE M T.2.2)) := by
  obtain ⟨h1, h2, h3⟩ := sample_momentum hm p q r k
  dsimp only
  rw [← h1, ← h2, ← h3]
  constructor
  · funext a x
    rw [factor, adjFac, adjFac, momentum, momentum, momentum, ← sample_step_phase]
    ring
  · funext a x
    rw [reverseFactor, adjFac, adjFac, momentum, momentum, momentum, ← sample_inverse_phase]
    ring

theorem sample_step (hm : 0 < M) (c : Bool) (p q r : ℕ) (k : Fin 8)
    (μ : Fin 4) (X : Fin M) :
    let T := aliasTriple M p q r k
    twoLinks c k (samples (2 * M) 0 p q r) μ X =
      centredStep M c (phE M T.1) (phE M T.2.1) (phE M T.2.2) μ X := by
  obtain ⟨h1, h2, h3⟩ := sample_momentum hm p q r k
  dsimp only
  rw [← h1, ← h2, ← h3]
  unfold twoLinks momentum centredStep coarseStep planeEnd
  rw [← sample_step_phase]
  ring

theorem reading_at_samples (hm : 0 < M) (c : Bool) (p q r : ℕ) :
    readMatrix M c (samples (2 * M) 0 p q r) = centredP M c p q r := by
  ext i j : 1
  obtain ⟨hf, hg⟩ := sample_factors hm c p q r j.2
  simp only [readMatrix, Matrix.of_apply, wireRead, cornerRead, readPath, hf, hg,
    sample_step hm, centredP, stapledP, cenRow, outRead, pathRead]

end ReadingSamples

/-! ## Boundary phases in the quadratic Wilson action

Evaluate the original stencil list over the ring of functions of the four
phases. A step along the chain gets the same multiplier as a Wilson path.
The magnetic terms and the backward gauge divergence stay in the list.
-/

abbrev Coeff := Frame → ℂ

def ev (z : Frame) : Coeff →+* ℂ where
  toFun f := f z
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def phases (N : ℕ) : Phases Coeff where
  e n := fun _ ↦ (complexPhases N).e n
  ii := fun _ ↦ Complex.I
  cj := {
    toFun := fun f z ↦ conj (f z)
    map_one' := by funext z; exact map_one (starRingEnd ℂ)
    map_zero' := by funext z; exact map_zero (starRingEnd ℂ)
    map_add' := fun f g ↦ funext fun z ↦ map_add (starRingEnd ℂ) (f z) (g z)
    map_mul' := fun f g ↦ funext fun z ↦ map_mul (starRingEnd ℂ) (f z) (g z)
  }

theorem compatible (z : Frame) (N : ℕ) : Phases.Compat (ev z) (phases N) (complexPhases N) :=
  ⟨fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩

def turn (z : Frame) : Shift → Jet2 ℂ
  | .here => 1
  | .fwd => Jet2.C (z 0 : ℂ)
  | .back => Jet2.C (conj (z 0 : ℂ))

theorem turn_one (z : Frame) (hz : z 0 = 1) (s : Shift) : turn z s = 1 := by
  cases s <;> simp [turn, hz, show Jet2.C (1 : ℂ) = 1 from rfl]

theorem turn_local (x : ℕ) (hx : x < N) (s : Shift) :
    JetLocal N 1 x (mv N x s) (fun z ↦ turn z s) := by
  let X : Fin N := ⟨x, hx⟩
  cases s with
  | here => exact JetLocal.const _
  | fwd => exact JetLocal.lift (link_phase 0 X)
  | back =>
    have h := (link_phase 0 (ipv 0 X)).star
    rw [inx_ipv] at h
    exact JetLocal.lift h

variable {K : ℕ}

def localCoef (N : ℕ) (z : Frame) (x : ℕ) (t : Stencil K Coeff) (i : Fin K × Fin N) :=
  ((t.filter fun e ↦ e.1 = i.1 ∧ mv N x e.2.1 = i.2.val).map fun e ↦
    bdSign N x e.2.1 * (Jet2.map (ev z) e.2.2 * turn z e.2.1)).sum

def stencilForm (N : ℕ) (z : Frame) (x : ℕ) (t : Term K Coeff)
    (i j : Fin K × Fin N) :=
  Jet2.map (ev z) t.1 *
    Jet2.map (starRingEnd ℂ) (localCoef N z x t.2.1 i) * localCoef N z x t.2.2 j

def twistedOp (N : ℕ) (z : Frame) (T : ℕ → List (Term K Coeff)) :
    Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 ℂ) :=
  Matrix.of fun i j ↦ ((List.range N).map fun x ↦
    ((T x).map fun t ↦ stencilForm N z x t i j).sum).sum

theorem localCoef_eval (z : Frame) (hz : z 0 = 1) (x : ℕ) (t : Stencil K Coeff)
    (i : Fin K × Fin N) :
    localCoef N z x t i = coefAt N (mapStencil (ev z) t) x i.1 i.2.val := by
  simp [localCoef, coefAt, mapStencil, List.filter_map, List.map_map, Function.comp_def,
    turn_one z hz]

theorem twisted_eval (z : Frame) (hz : z 0 = 1) (hK : 0 < K)
    (T : ℕ → List (Term K Coeff)) (U : ℕ → List (Term K ℂ))
    (he : ∀ x, (T x).map (mapTerm (ev z)) = U x) :
    twistedOp N z T = opMat (complexPhases N) N hK U := by
  ext i j : 1
  rw [opMat_apply]
  simp only [twistedOp, Matrix.of_apply, opEntry, ← he, List.map_map, Function.comp_def,
    termEntry_eq, mapTerm, stencilForm, localCoef_eval z hz]
  rfl

def Diag (N d : ℕ) (a : Jet2 Coeff) :=
  ∀ i : ℕ, JetLocal N d i i (fun z ↦ Jet2.map (ev z) a)

def Short (N : ℕ) (t : Stencil K Coeff) := ∀ v ∈ t, Diag N 1 v.2.2

def ShortTerm (N : ℕ) (t : Term K Coeff) :=
  Diag N 0 t.1 ∧ Short N t.2.1 ∧ Short N t.2.2

theorem coef_local (x : ℕ) (hx : x < N) (t : Stencil K Coeff) (ht : Short N t)
    (i : Fin K × Fin N) :
    JetLocal N 2 x i.2.val (fun z ↦ localCoef N z x t i) := by
  unfold localCoef
  apply JetLocal.list
  intro v hv
  obtain ⟨hv, hp⟩ := List.mem_filter.mp hv
  have hy : mv N x v.2.1 = i.2.val := (of_decide_eq_true hp).2
  rw [← hy]
  exact ((ht v hv x).mul (turn_local x hx v.2.1)).left _

theorem term_local (x : ℕ) (hx : x < N) (t : Term K Coeff) (ht : ShortTerm N t)
    (i j : Fin K × Fin N) :
    JetLocal N 4 i.2.val j.2.val (fun z ↦ stencilForm N z x t i j) :=
  ((ht.1 i.2.val).mul (coef_local x hx _ ht.2.1 i).star).mul (coef_local x hx _ ht.2.2 j)

theorem twisted_local (T : ℕ → List (Term K Coeff))
    (ht : ∀ x, ∀ t ∈ T x, ShortTerm N t) :
    JetKernel N 4 (fun i ↦ i.2.val) (fun z ↦ twistedOp N z T) := by
  intro i j
  simp only [twistedOp, Matrix.of_apply]
  apply JetLocal.list
  intro x hx
  apply JetLocal.list
  intro t h
  exact term_local x (List.mem_range.mp hx) t (ht x t h) i j

section Stencils

variable {M : ℕ}

def transversePhase (M : ℕ) (k : Fin 8) (a : Fin 4) : Coeff :=
  fun z ↦ momentum M k z a

theorem transverse_local (M : ℕ) (k : Fin 8) (a : Fin 4) (ha : a ≠ 0) (i : ℕ) :
    Local (2 * M) 1 i i (transversePhase M k a) := by
  unfold transversePhase momentum
  simpa only [mul_comm] using
    (Local.transverse (N := 2 * M) (i := i) ha).scale (baseE M k a)

theorem Diag.neg {a : Jet2 Coeff} (h : Diag N d a) : Diag N d (-a) := by
  intro i
  simp only [map_neg]
  exact (h i).neg

theorem Diag.sub {a b : Jet2 Coeff} (h : Diag N d a) (g : Diag N d b) :
    Diag N d (a - b) := by
  intro i
  simp only [map_sub]
  exact (h i).sub (g i)

theorem Diag.one : Diag N d 1 := by
  intro i
  simp only [map_one]
  exact JetLocal.const _

theorem Diag.C {f : Coeff} (h : ∀ i, Local N 1 i i f) :
    Diag N 1 (Jet2.C f) := by
  intro i
  simp only [Jet2.map_C]
  exact JetLocal.lift (h i)

theorem Diag.exponential {f : Coeff} (h : ∀ i, Local N 1 i i f)
    (b : Bool) (t : ℂ) :
    Diag N 1 (jexp (phases N) f b (fun _ ↦ t)) := by
  intro i
  have he (a : ℂ) :
      jexp (complexPhases N) a b t = Jet2.C a * jexp (complexPhases N) 1 b t := by
    cases b <;> ext <;> simp [jexp, dbl] <;> ring
  simp only [jexp_map (compatible _ _)]
  change JetLocal N 1 i i (fun z ↦ jexp (complexPhases N) (f z) b t)
  rw [show (fun z ↦ jexp (complexPhases N) (f z) b t) = _ from funext (fun z ↦ he (f z))]
  exact (JetLocal.lift (h i)).right _

def vectorList (M : ℕ) (c s : Bool) (k : Fin 8) (x : ℕ) :=
  let D := phases (2 * M)
  vecTerms D c s (transversePhase M k 1) (transversePhase M k 2) (transversePhase M k 3)
    (cos2 D x) (cos2 D (x + 1))

def ghostList (M : ℕ) (k : Fin 8) (x : ℕ) :=
  let D := phases (2 * M)
  ghTerms D (transversePhase M k 1) (transversePhase M k 2) (transversePhase M k 3) (cos2 D x)

theorem short_nil {K : ℕ} : Short N ([] : Stencil K Coeff) := by simp [Short]

theorem short_cons {K : ℕ} (a : Fin K × Shift × Jet2 Coeff) (l : Stencil K Coeff) :
    Short N (a :: l) ↔ Diag N 1 a.2.2 ∧ Short N l := by
  unfold Short
  rw [List.forall_mem_cons]

theorem ghost_short (M : ℕ) (k : Fin 8) (x : ℕ) :
    ∀ t ∈ ghostList M k x, ShortTerm (2 * M) t := by
  have h1 := Diag.exponential (transverse_local M k 1 (by decide)) true
    (cos2 (complexPhases (2 * M)) x)
  have h2 := Diag.C (transverse_local M k 2 (by decide))
  have h3 := Diag.C (transverse_local M k 3 (by decide))
  have ho : Diag (2 * M) 1 1 := Diag.one
  have hc : cos2 (phases (2 * M)) x =
      fun _ ↦ cos2 (complexPhases (2 * M)) x := rfl
  simp [ghostList, ghTerms, ShortTerm, short_cons, short_nil, hc, ho.neg, Diag.one, h1.sub ho,
    h2.sub ho, h3.sub ho]

theorem vector_short (M : ℕ) (c s : Bool) (k : Fin 8) (x : ℕ) :
    ∀ t ∈ vectorList M c s k x, ShortTerm (2 * M) t := by
  let D := phases (2 * M)
  let E := transversePhase M k
  let a := cos2 (complexPhases (2 * M)) x
  let b := cos2 (complexPhases (2 * M)) (x + 1)
  let A := if c then a else 0
  let B := if c then b else 0
  let u := if c then b - a else 0
  have hu : (if c then cos2 D (x + 1) - cos2 D x else 0) = fun _ ↦ u := by
    cases c <;> rfl
  have ha : (if c then cos2 D x else 0) = fun _ ↦ A := by cases c <;> rfl
  have hb : (if c then cos2 D (x + 1) else 0) = fun _ ↦ B := by cases c <;> rfl
  have hv : cos2 D (x + 1) - cos2 D x = fun _ ↦ b - a := rfl
  have h (i : Fin 4) (hi : i ≠ 0) := transverse_local M k i hi
  have hg (i : Fin 4) (hi : i ≠ 0) (j : ℕ) :
      Local (2 * M) 1 j j (D.cj (E i)) := (h i hi j).star
  have h2 := Diag.C (h 2 (by decide))
  have h3 := Diag.C (h 3 (by decide))
  have h2' := Diag.C (hg 2 (by decide))
  have h3' := Diag.C (hg 3 (by decide))
  have hA := Diag.exponential (h 1 (by decide)) true A
  have hB := Diag.exponential (h 1 (by decide)) true B
  have hG := Diag.exponential (hg 1 (by decide)) false A
  have hU := Diag.exponential (N := 2 * M) (f := 1) (fun _ ↦ Local.const 1) true u
  have ho : Diag (2 * M) 1 1 := Diag.one
  have hw : Diag (2 * M) 0
      ⟨1, 0, -dbl ((fun _ ↦ b - a) * (fun _ ↦ b - a))⟩ :=
    fun _ ↦ JetLocal.const ⟨1, 0, -dbl ((b - a) * (b - a))⟩
  have hs : Diag (2 * M) 0 (Jet2.C D.ii * ⟨0, dbl (fun _ ↦ b - a), 0⟩) :=
    fun _ ↦ JetLocal.const (Jet2.C Complex.I * ⟨0, dbl (b - a), 0⟩)
  change ∀ t ∈ vecTerms D c s (E 1) (E 2) (E 3) (cos2 D x) (cos2 D (x + 1)), _
  unfold vecTerms vecTermsCore
  rw [ha, hb, hu, hv]
  split <;>
    simp [ShortTerm, short_cons, short_nil, spinTerms, pairs4, stF12, stU1, stU2, stU3, stU4,
      stF1, stF2, stF34, stG, Diag.one, ho.neg, hw, hs, hs.neg, hB.neg, hU.neg,
      hA.sub ho, ho.sub hG, ho.sub h2', ho.sub h3', ho.sub h2, ho.sub h3, h2.sub ho, D, E]

end Stencils

/-! ## The fluctuation matrices with their Wilson penalties -/

open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.VariableSharpnessStepOfTheCentredMapOnTheInstrument4D

abbrev Block (K M : ℕ) := (Fin K × Fin (2 * M)) × Fin 8

def longitudinal {K M : ℕ} (j : Block K M) := j.1.2.val

def vectorPart (M : ℕ) (c s : Bool) (z : Frame) :=
  Matrix.blockDiagonal (fun k ↦ twistedOp (2 * M) z (vectorList M c s k))

def ghostPart (M : ℕ) (z : Frame) :=
  Matrix.blockDiagonal (fun k ↦ twistedOp (2 * M) z (ghostList M k))

def vectorRung (M : ℕ) (c s : Bool) (a : ℝ) (z : Frame) :=
  vectorPart M c s z + jetAdjoint (readMatrix M c z) * penalty M a * readMatrix M c z

def ghostRung (M : ℕ) (a : ℝ) (z : Frame) :=
  ghostPart M z + constHom (a : ℂ) • (jetAdjoint (pathPgh M) * pathPgh M)

theorem block_local {M : ℕ} (T : Fin 8 → ℕ → List (Term K Coeff))
    (ht : ∀ k x, ∀ t ∈ T k x, ShortTerm (2 * M) t) :
    JetKernel (2 * M) 4 (longitudinal (K := K) (M := M))
      (fun z ↦ Matrix.blockDiagonal fun k ↦ twistedOp (2 * M) z (T k)) := by
  intro i j
  simp only [Matrix.blockDiagonal_apply]
  split
  · exact twisted_local _ (ht _) i.1 j.1
  · exact JetLocal.vanish

theorem penalty_local (M : ℕ) (a : ℝ) (i j : Idx M) :
    JetLocal (2 * M) 0 (dblPos i.2).val (dblPos j.2).val
      (fun _ ↦ penalty M a i j) := by
  by_cases h : i = j
  · subst j; exact JetLocal.const _
  have he : penalty M a i j = 0 := by simp [penalty, radii, h]
  rw [he]
  exact JetLocal.vanish

theorem vector_local (M : ℕ) (c s : Bool) (a : ℝ) :
    JetKernel (2 * M) 20 longitudinal (vectorRung M c s a) := by
  intro i j
  unfold vectorRung
  simp only [Matrix.add_apply]
  apply JetLocal.add
  · exact (block_local _ (vector_short M c s) i j).mono (by decide)
  · simp only [Matrix.mul_apply]
    apply JetLocal.sum
    intro u _
    refine JetLocal.mul (d := 10) (e := 10) (j := (dblPos u.2).val) ?_ (read_local c u j)
    apply JetLocal.sum
    intro v _
    exact (read_local c v i).star.mul (penalty_local M a v u)

theorem ghost_pickup_local (M : ℕ) (i : Fin 1 × Fin M) (j : Block 1 M) :
    JetLocal (2 * M) 0 (2 * i.2.val) (longitudinal j) (fun _ ↦ pathPgh M i j) := by
  simp only [pathPgh, longitudinal, Matrix.of_apply]
  split
  · rename_i h; rw [h]; exact JetLocal.const _
  · exact JetLocal.vanish

theorem ghost_local (M : ℕ) (a : ℝ) :
    JetKernel (2 * M) 20 longitudinal (ghostRung M a) := by
  intro i j
  unfold ghostRung
  simp only [Matrix.add_apply]
  apply JetLocal.add
  · exact (block_local _ (ghost_short M) i j).mono (by decide)
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    apply JetLocal.left
    apply JetLocal.sum
    intro u _
    exact ((ghost_pickup_local M u i).star.mul (ghost_pickup_local M u j)).mono (by decide)

theorem vector_grid {M : ℕ} (hm : 0 < M) (c s : Bool) (p q r : ℕ) :
    vectorPart M c s (samples (2 * M) 0 p q r) =
      Matrix.blockDiagonal (fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
        (aliasTriple M p q r k).1 (aliasTriple M p q r k).2.1 (aliasTriple M p q r k).2.2) := by
  unfold vectorPart
  congr 1
  funext k
  obtain ⟨h1, h2, h3⟩ := sample_momentum hm p q r k
  unfold vecOp
  apply twisted_eval _ (by simp [samples, grid])
  intro x
  simp only [vectorList, vecTerms_map (compatible _ _), cos2_map (compatible _ _)]
  rw [show ev (samples (2 * M) 0 p q r) (transversePhase M k 1) = _ from h1,
    show ev (samples (2 * M) 0 p q r) (transversePhase M k 2) = _ from h2,
    show ev (samples (2 * M) 0 p q r) (transversePhase M k 3) = _ from h3]
  rfl

theorem ghost_grid {M : ℕ} (hm : 0 < M) (p q r : ℕ) :
    ghostPart M (samples (2 * M) 0 p q r) =
      Matrix.blockDiagonal (fun k ↦ ghOp (complexPhases (2 * M)) (2 * M)
        (aliasTriple M p q r k).1 (aliasTriple M p q r k).2.1 (aliasTriple M p q r k).2.2) := by
  unfold ghostPart
  congr 1
  funext k
  obtain ⟨h1, h2, h3⟩ := sample_momentum hm p q r k
  unfold ghOp
  apply twisted_eval _ (by simp [samples, grid])
  intro x
  simp only [ghostList, ghTerms_map (compatible _ _), cos2_map (compatible _ _)]
  rw [show ev (samples (2 * M) 0 p q r) (transversePhase M k 1) = _ from h1,
    show ev (samples (2 * M) 0 p q r) (transversePhase M k 2) = _ from h2,
    show ev (samples (2 * M) 0 p q r) (transversePhase M k 3) = _ from h3]
  rfl

theorem vector_floor {M : ℕ} (hm : 2 ≤ M) (c s : Bool) {a : ℝ} (ha : 0 ≤ a)
    (p q r : ℕ) (v : Block 4 M → ℂ) :
    min 1 (min a (6 / 37)) * nsq v ≤
      reForm ((vectorRung M c s a (samples (2 * M) 0 p q r)).map Jet2.c0) v := by
  rw [vectorRung, vector_grid (by omega), reading_at_samples (by omega)]
  exact floor_centred_variable_rung M hm c s p q r ha v

/-! ## Bounds for all three coefficient matrices -/

open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.UniformRowAndColumnSumsOfTheCentredMapAndItsAdjoint4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D
open Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

section Sizes

variable {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

structure BoundedJet (b : ℝ) (A : Matrix I J (Jet2 ℂ)) : Prop where
  b0 : ‖A.map Jet2.c0‖ ≤ b
  b1 : ‖A.map Jet2.c1‖ ≤ b
  b2 : ‖A.map Jet2.c2‖ ≤ b

namespace BoundedJet

variable {b c : ℝ} {U V : Matrix I J (Jet2 ℂ)} {W : Matrix J L (Jet2 ℂ)}

omit [DecidableEq I] in
theorem nonneg (h : BoundedJet b U) : 0 ≤ b := (norm_nonneg _).trans h.b0

omit [DecidableEq I] in
theorem mono (h : BoundedJet b U) (hc : b ≤ c) : BoundedJet c U :=
  ⟨h.b0.trans hc, h.b1.trans hc, h.b2.trans hc⟩

omit [DecidableEq I] in
theorem add (h : BoundedJet b U) (g : BoundedJet c V) : BoundedJet (b + c) (U + V) := by
  constructor
  · rw [map_c0_add]; exact (norm_add_le _ _).trans (add_le_add h.b0 g.b0)
  · rw [map_c1_add]; exact (norm_add_le _ _).trans (add_le_add h.b1 g.b1)
  · rw [map_c2_add]; exact (norm_add_le _ _).trans (add_le_add h.b2 g.b2)

theorem adjoint (h : BoundedJet b U) : BoundedJet b (jetAdjoint U) := by
  constructor
  · rw [map_c0_jetAdjoint, Matrix.l2_opNorm_conjTranspose]; exact h.b0
  · change ‖(U.map Jet2.c1)ᴴ‖ ≤ b
    rw [Matrix.l2_opNorm_conjTranspose]
    exact h.b1
  · change ‖(U.map Jet2.c2)ᴴ‖ ≤ b
    rw [Matrix.l2_opNorm_conjTranspose]
    exact h.b2

omit [DecidableEq I] in
theorem mul (h : BoundedJet b U) (g : BoundedJet c W) : BoundedJet (3 * (b * c)) (U * W) := by
  have hp := mul_nonneg h.nonneg g.nonneg
  have prod {Y : Matrix I J ℂ} {Z : Matrix J L ℂ} (hy : ‖Y‖ ≤ b) (hz : ‖Z‖ ≤ c) :
      ‖Y * Z‖ ≤ b * c :=
    (Matrix.l2_opNorm_mul Y Z).trans (mul_le_mul hy hz (norm_nonneg _) h.nonneg)
  constructor
  · rw [map_c0_mul]
    linarith [prod h.b0 g.b0]
  · rw [map_c1_mul]
    exact (norm_add_le _ _).trans ((add_le_add (prod h.b0 g.b1) (prod h.b1 g.b0)).trans
      (by linarith))
  · rw [map_c2_mul]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add (prod h.b0 g.b2) (prod h.b1 g.b1)))
      (prod h.b2 g.b0)).trans (by linarith)

omit [DecidableEq I] in
theorem scale (h : BoundedJet b U) (a : ℂ) :
    BoundedJet (‖a‖ * b) (constHom a • U) := by
  have h1 : (constHom a • U).map Jet2.c1 = a • U.map Jet2.c1 := by
    ext i j
    simp [constHom]
  have h2 : (constHom a • U).map Jet2.c2 = a • U.map Jet2.c2 := by
    ext i j
    simp [constHom]
  constructor
  · rw [map_c0_constHom_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left h.b0 (norm_nonneg _)
  · rw [h1, norm_smul]
    exact mul_le_mul_of_nonneg_left h.b1 (norm_nonneg _)
  · rw [h2, norm_smul]
    exact mul_le_mul_of_nonneg_left h.b2 (norm_nonneg _)

omit [DecidableEq I] in
theorem rows (hb : 0 ≤ b)
    (hr : ∀ i, (∑ j, jetSize (U i j)) ≤ b) (hc : ∀ j, (∑ i, jetSize (U i j)) ≤ b) :
    BoundedJet b U := by
  have hi (p : Jet2 ℂ → ℂ) (hp : ∀ v, ‖p v‖ ≤ jetSize v) : ‖U.map p‖ ≤ b :=
    opNorm_of_rows_columns _ hb
      (fun i ↦ (sum_le_sum (fun j _ ↦ hp (U i j))).trans (hr i))
      (fun j ↦ (sum_le_sum (fun i _ ↦ hp (U i j))).trans (hc j))
  exact ⟨hi _ (fun v ↦ (size_coeff v).1), hi _ (fun v ↦ (size_coeff v).2.1),
    hi _ (fun v ↦ (size_coeff v).2.2)⟩

omit [DecidableEq I] in
theorem blocks {P : Type*} [Fintype P] [DecidableEq P]
    {T : P → Matrix I J (Jet2 ℂ)} (hb : 0 ≤ b) (h : ∀ k, BoundedJet b (T k)) :
    BoundedJet b (Matrix.blockDiagonal T) := by
  have he (p : Jet2 ℂ → ℂ) (hp : p 0 = 0) :
      (Matrix.blockDiagonal T).map p = Matrix.blockDiagonal (fun k ↦ (T k).map p) := by
    ext i j
    simp [Matrix.blockDiagonal_apply, apply_ite p, hp]
  constructor
  · rw [he Jet2.c0 rfl]; exact norm_alias_sum _ hb (fun k ↦ (h k).b0)
  · rw [he Jet2.c1 rfl]; exact norm_alias_sum _ hb (fun k ↦ (h k).b1)
  · rw [he Jet2.c2 rfl]; exact norm_alias_sum _ hb (fun k ↦ (h k).b2)

end BoundedJet
end Sizes

open Aperanton.ConvergenceOfTheCentredWilsonTowerAtSecondOrder4D
  (quadratic_vertex first_matrix first_bands modeBand freqSize wave_decreases)
open Aperanton.MatrixProductsOnTheGraphOfAWilsonMomentumShift4D (band_norm)

/-- One bound for the vector quadratic form and both of its background
coefficients, uniform in the side, the charge and spin switches and the triple. -/
theorem vector_size :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N → ∀ (c s : Bool) (p q r : ℕ),
      BoundedJet C (vecOp (complexPhases N) N c s p q r) := by
  obtain ⟨B, hb, hB⟩ := first_matrix
  obtain ⟨D, hd, hD⟩ := quadratic_vertex
  refine ⟨16 + 8 * B + D, by positivity, fun N hN c s p q r ↦ ?_⟩
  let : NeZero N := ⟨by omega⟩
  have he (t : Bool) : ‖modeBand N c s p q r t 1‖ ≤ B * 4 := by
    unfold modeBand
    refine band_norm _ _ (by positivity) (fun j ↦ ?_)
    refine (hB N c s p q r t j j (Or.inl rfl)).trans (mul_le_mul_of_nonneg_left ?_ hb)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, (dispersion_le N p q r j.val).trans (by norm_num)⟩
  constructor
  · exact (norm_vecOp_c0_le N hN c s p q r).trans (by linarith)
  · refine (wave_decreases (first_bands (N := N) c s p q r)).trans ?_
    exact (norm_add_le _ _).trans ((add_le_add (he false) (he true)).trans (by linarith))
  · exact (hD N c s p q r).trans (by linarith)

theorem centred_size (M : ℕ) (c : Bool) (p q r : ℕ) :
    BoundedJet (8 * readingCost) (centredP M c p q r) :=
  BoundedJet.rows (mul_nonneg (by norm_num) reading_cost_nonneg) (reading_rows M c p q r)
    (fun j ↦ (reading_columns M c p q r j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) reading_cost_nonneg))

theorem radius_size (M : ℕ) (i : Idx M) :
    jetSize (radiusJet M i.1 i.2) ≤ 1 + (2 * phaseCost) ^ 2 / 2 := by
  rw [jetSize, radiusJet]
  simp only [norm_one, norm_zero, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (phaseVariance_nonneg M i.1 i.2), Complex.norm_ofNat, add_zero]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (phase_variance_le M i.1 i.2) (by norm_num))

theorem penalty_size (M : ℕ) {a a₁ : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ a₁) :
    BoundedJet (a₁ * (1 + (2 * phaseCost) ^ 2 / 2)) (penalty M a) := by
  have h : BoundedJet (1 + (2 * phaseCost) ^ 2 / 2) (radii M) := by
    apply BoundedJet.rows (by positivity)
    · intro i
      rw [sum_eq_single i]
      · simpa [radii] using radius_size M i
      · intro j _ hj; simp [radii, Ne.symm hj]
      · simp
    · intro j
      rw [sum_eq_single j]
      · simpa [radii] using radius_size M j
      · intro i _ hi; simp [radii, hi]
      · simp
  refine (h.scale (a : ℂ)).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa [Real.norm_of_nonneg ha] using ha₁

theorem vector_bound (a₁ : ℝ) (ha₁ : 0 ≤ a₁) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ M : ℕ, 2 ≤ M → ∀ (c s : Bool) (a : ℝ), 0 ≤ a → a ≤ a₁ →
      ∀ p q r, BoundedJet b (vectorRung M c s a (samples (2 * M) 0 p q r)) := by
  obtain ⟨C, hc, hv⟩ := vector_size
  have hr := reading_cost_nonneg
  let E := 8 * readingCost
  let A := a₁ * (1 + (2 * phaseCost) ^ 2 / 2)
  refine ⟨C + 3 * (3 * (E * A) * E), by unfold E A; positivity,
    fun M hm c s a ha hu p q r ↦ ?_⟩
  rw [vectorRung, vector_grid (by omega), reading_at_samples (by omega)]
  have hp := centred_size M c p q r
  exact (BoundedJet.blocks hc (fun k ↦ hv (2 * M) (by omega) c s
    (aliasTriple M p q r k).1 (aliasTriple M p q r k).2.1 (aliasTriple M p q r k).2.2)).add
    ((hp.adjoint.mul (penalty_size M ha hu)).mul hp)

/-! ## The charged ghost and the scalar pickup -/

open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

abbrev Scalar (N : ℕ) := Fin 1 × Fin N

def ghostStep (N : ℕ) (E F G : ℂ) (a : Fin 4) : Matrix (Fin N) (Scalar N) (Jet2 ℂ) :=
  Matrix.of fun x i ↦
    (if inx a x = i.2 then adjFac true true E F G a x else 0) -
    (if x = i.2 then 1 else 0)

theorem scalar_here (x : Fin N) (v : Jet2 ℂ) (i : Scalar N) :
    coefAt N [(0, .here, v)] x.val i.1 i.2.val = if x = i.2 then v else 0 := by
  obtain ⟨μ, y⟩ := i
  fin_cases μ
  by_cases h : x = y
  · subst y; simp [coefAt, mv, bdSign]
  simp [coefAt, mv, bdSign, h, show x.val ≠ y.val from fun e ↦ h (Fin.ext e)]

theorem scalar_chain (x : Fin N) (i : Scalar N) (E F G : ℂ) :
    coefAt N [(0, .fwd, 1), (0, .here, -1)] x.val i.1 i.2.val =
      ghostStep N E F G 0 x i := by
  obtain ⟨μ, y⟩ := i
  fin_cases μ
  have hf : mv N x.val .fwd = (nxt0 x).val := rfl
  have hh : mv N x.val .here = x.val := rfl
  by_cases h' : x = y
  · subst y
    by_cases h : nxt0 x = x <;>
      simp [coefAt, ghostStep, adjFac_zero, inx, hf, hh, ← Fin.ext_iff, h, bd, bdSign,
        sub_eq_add_neg]
  by_cases h : nxt0 x = y <;>
    simp [coefAt, ghostStep, adjFac_zero, inx, hf, hh, ← Fin.ext_iff, h, h', bd, bdSign,
      sub_eq_add_neg]

theorem scalar_transverse (a : Fin 4) (ha : a ≠ 0) (x : Fin N) (i : Scalar N)
    (E F G : ℂ) :
    coefAt N [(0, .here, adjFac true true E F G a x - 1)] x.val i.1 i.2.val =
      ghostStep N E F G a x i := by
  rw [scalar_here]
  simp only [ghostStep, Matrix.of_apply, inx, ite_eq_right ha]
  split <;> simp

theorem ghost_site (x : Fin N) (E F G : ℂ) (i j : Scalar N) :
    let D := complexPhases N
    ((ghTerms D E F G (cos2 D x.val)).map fun t ↦
      termEntry D N t x.val i.1 i.2.val j.1 j.2.val).sum =
      ∑ a : Fin 4, Jet2.map (starRingEnd ℂ) (ghostStep N E F G a x i) *
        ghostStep N E F G a x j := by
  intro D
  have ht (a : Fin 4) (ha : a ≠ 0) (l : Scalar N) :=
    scalar_transverse a ha x l E F G
  have h1 (l : Scalar N) := ht 1 (by decide) l
  have h2 (l : Scalar N) := ht 2 (by decide) l
  have h3 (l : Scalar N) := ht 3 (by decide) l
  simp only [adjFac_one_charged] at h1
  simp only [adjFac_two] at h2
  simp only [adjFac_three] at h3
  simp only [D, ghTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termEntry_eq, one_mul, add_zero, h1, h2, h3, scalar_chain x i E F G,
    scalar_chain x j E F G, Fin.sum_univ_four, add_assoc]
  rfl

theorem ghost_gram (N p q r : ℕ) :
    let D := complexPhases N
    let L := ghostStep N (D.e (2 * p + 1)) (D.e (2 * q + 1)) (D.e (2 * r + 1))
    ghOp D N p q r = ∑ a : Fin 4, jetAdjoint (L a) * L a := by
  intro D L
  ext i j : 1
  rw [ghOp, opMat_apply, opEntry, list_range_sum_eq, ← Fin.sum_univ_eq_sum_range,
    Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  rw [sum_comm (s := (univ : Finset (Fin 4)))]
  exact sum_congr rfl fun x _ ↦ ghost_site x _ _ _ i j

theorem ghostStep_size (N : ℕ) {E F G : ℂ} (he : ‖E‖ = 1) (hf : ‖F‖ = 1)
    (hg : ‖G‖ = 1) (a : Fin 4) :
    BoundedJet 170 (ghostStep N E F G a) := by
  have h (x : Fin N) (i : Scalar N) :
      jetSize (ghostStep N E F G a x i) ≤
        (if inx a x = i.2 then (169 : ℝ) else 0) + (if x = i.2 then (1 : ℝ) else 0) := by
    rw [ghostStep, Matrix.of_apply]
    refine (size_sub _ _).trans (add_le_add ?_ ?_)
    · split
      · exact adjoint_factor_bound true true he hf hg a x
      · exact size_zero.le
    · split <;> simp
  refine BoundedJet.rows (by norm_num) (fun x ↦ ?_) (fun i ↦ ?_)
  · refine (sum_le_sum (fun i _ ↦ h x i)).trans ?_
    rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp
    norm_num
  · refine (sum_le_sum (fun x _ ↦ h x i)).trans ?_
    have heq (x : Fin N) : inx a x = i.2 ↔ x = ipv a i.2 :=
      ⟨fun hu ↦ by rw [← hu, ipv_inx], fun hu ↦ by rw [hu, inx_ipv]⟩
    simp_rw [heq]
    rw [sum_add_distrib]
    simp
    norm_num

theorem ghost_size (N p q r : ℕ) :
    BoundedJet 346800 (ghOp (complexPhases N) N p q r) := by
  let D := complexPhases N
  let L := ghostStep N (D.e (2 * p + 1)) (D.e (2 * q + 1)) (D.e (2 * r + 1))
  have h (a : Fin 4) : BoundedJet (3 * (170 * 170)) (jetAdjoint (L a) * L a) :=
    let t := ghostStep_size N (phase_unit _ (2 * p + 1)) (phase_unit _ (2 * q + 1))
      (phase_unit _ (2 * r + 1)) a
    t.adjoint.mul t
  rw [ghost_gram, Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by norm_num)

theorem after_double {M : ℕ} (x : Fin M) :
    (nxt0 (dblPos x)).val = 2 * x.val + 1 :=
  Nat.mod_eq_of_lt (by change 2 * x.val + 1 < 2 * M; omega)

theorem paired_sum {M : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin (2 * M) → R) :
    ∑ y, f y = ∑ x : Fin M, (f (dblPos x) + f (nxt0 (dblPos x))) := by
  let e : Fin M × Fin 2 ≃ Fin (2 * M) := finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  have h0 : e (x, 0) = dblPos x := by
    apply Fin.ext
    change 0 + 2 * x.val = 2 * x.val
    omega
  have h1 : e (x, 1) = nxt0 (dblPos x) := by
    apply Fin.ext
    rw [after_double]
    change 1 + 2 * x.val = 2 * x.val + 1
    omega
  rw [Fin.sum_univ_two, h0, h1]

theorem pickup_row_sum {M : ℕ} (x : Fin M) {R : Type*} [AddCommMonoid R]
    (f : Block 1 M → R) :
    (∑ j, if j.1.2.val = 2 * x.val then f j else 0) = ∑ k, f ((0, dblPos x), k) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  have he (y : Fin (2 * M)) : y.val = 2 * x.val ↔ y = dblPos x :=
    ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simp only [he, sum_ite_eq', mem_univ, ↓reduceIte]
  rfl

theorem pickup_size (M : ℕ) : BoundedJet 8 (pathPgh M) := by
  refine BoundedJet.rows (by norm_num) (fun i ↦ ?_) (fun j ↦ ?_)
  · have h (j : Block 1 M) :
        jetSize (pathPgh M i j) = if j.1.2.val = 2 * i.2.val then (1 : ℝ) else 0 := by
      simp [pathPgh, apply_ite jetSize]
    simp_rw [h]
    rw [pickup_row_sum i.2 (fun _ ↦ (1 : ℝ))]
    simp
  · rw [Fintype.sum_prod_type, Fintype.sum_unique]
    have h (x : Fin M) : jetSize (pathPgh M (default, x) j) ≤
        if j.1.2 = dblPos x then (1 : ℝ) else 0 := by
      simp [pathPgh, apply_ite jetSize, Fin.ext_iff, dblPos]
    refine (sum_le_sum (fun x _ ↦ h x)).trans ?_
    by_cases hy : ∃ x, j.1.2 = dblPos x
    · obtain ⟨x, hx⟩ := hy
      have hi (y : Fin M) : j.1.2 = dblPos y ↔ y = x := by
        rw [hx]
        simp only [Fin.ext_iff, dblPos]
        omega
      simp_rw [hi]
      simp
    · simp [not_exists.mp hy]

theorem pickup_apply (M : ℕ) (v : Block 1 M → ℂ) (x : Fin M) :
    ((pathPgh M).map Jet2.c0 *ᵥ v) (0, x) = ∑ k, v ((0, dblPos x), k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, pathPgh, Matrix.of_apply,
    apply_ite Jet2.c0, Jet2.one_c0, Jet2.zero_c0, ite_mul, one_mul, zero_mul]
  exact pickup_row_sum x v

theorem ghost_bound (a₁ : ℝ) (ha₁ : 0 ≤ a₁) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ M : ℕ, 2 ≤ M → ∀ (a : ℝ), 0 ≤ a → a ≤ a₁ →
      ∀ p q r, BoundedJet b (ghostRung M a (samples (2 * M) 0 p q r)) := by
  refine ⟨346800 + a₁ * (3 * (8 * 8)), by positivity, fun M hm a ha hu p q r ↦ ?_⟩
  rw [ghostRung, ghost_grid (by omega)]
  have h := pickup_size M
  refine BoundedJet.add (BoundedJet.blocks (by norm_num : (0 : ℝ) ≤ 346800)
    (fun k ↦ ghost_size (2 * M) (aliasTriple M p q r k).1
      (aliasTriple M p q r k).2.1 (aliasTriple M p q r k).2.2)) ?_
  refine ((h.adjoint.mul h).scale (a : ℂ)).mono (mul_le_mul_of_nonneg_right ?_ (by norm_num))
  simpa [Real.norm_of_nonneg ha] using hu

/-! ## Isolation of the possible low ghost mode

Among the eight transverse children, any pair differs by a sign on at least
one axis. The term with small transverse energy is therefore unique. Retaining
the sum on the even sites controls that last term, including the constant
mode when it occurs.
-/

open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D (phE_alias)

def energy (z : ℂ) := Complex.normSq (1 - z)

def gap3 (M p q r : ℕ) (k : Fin 8) :=
  let u := aliasTriple M p q r k
  energy (phE M u.1) + energy (phE M u.2.1) + energy (phE M u.2.2)

theorem energy_nonneg (z : ℂ) : 0 ≤ energy z := Complex.normSq_nonneg _

theorem gap3_nonneg (M p q r : ℕ) (k : Fin 8) : 0 ≤ gap3 M p q r k :=
  add_nonneg (add_nonneg (energy_nonneg _) (energy_nonneg _)) (energy_nonneg _)

theorem gap_flip {M : ℕ} (hm : 0 < M) (p : ℕ) {i j : ℕ} (hi : i < 2) (hj : j < 2)
    (hne : i ≠ j) :
    2 ≤ energy (phE M (p + M * i)) + energy (phE M (p + M * j)) := by
  rw [phE_alias M hm, phE_alias M hm]
  have h : phE M p * (-1 : ℂ) ^ j = -(phE M p * (-1 : ℂ) ^ i) := by
    interval_cases i <;> interval_cases j <;> first | contradiction | simp
  rw [h]
  generalize phE M p * (-1 : ℂ) ^ i = z
  simp only [energy, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem gap_separation {M : ℕ} (hm : 0 < M) (p q r : ℕ) {k l : Fin 8} (hne : k ≠ l) :
    2 ≤ gap3 M p q r k + gap3 M p q r l := by
  have h : k.val % 2 ≠ l.val % 2 ∨ k.val / 2 % 2 ≠ l.val / 2 % 2 ∨
      k.val / 4 ≠ l.val / 4 := by omega
  have h₀ (a b : ℕ) : 0 ≤ energy (phE M (a + M * b)) := energy_nonneg _
  simp only [gap3, aliasTriple]
  rcases h with h | h | h
  · linarith [gap_flip hm p (by omega) (by omega) h,
      h₀ q (k.val / 2 % 2), h₀ q (l.val / 2 % 2), h₀ r (k.val / 4), h₀ r (l.val / 4)]
  · linarith [gap_flip hm q (by omega) (by omega) h,
      h₀ p (k.val % 2), h₀ p (l.val % 2), h₀ r (k.val / 4), h₀ r (l.val / 4)]
  · linarith [gap_flip hm r (by omega) (by omega) h,
      h₀ p (k.val % 2), h₀ p (l.val % 2), h₀ q (k.val / 2 % 2), h₀ q (l.val / 2 % 2)]

theorem normSq_sub_two (u v : ℂ) :
    Complex.normSq (u - v) ≤ 2 * Complex.normSq u + 2 * Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im + v.im)]

theorem cost_of_others (S : Finset (Fin 8)) (v : Fin 8 → ℂ) :
    Complex.normSq (∑ i ∈ S, v i) ≤ 8 * ∑ i ∈ S, Complex.normSq (v i) := by
  have hc : (S.card : ℝ) ≤ 8 := by
    exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  simp only [Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2).trans ?_
  exact (sq_sum_le_card_mul_sum_sq (s := S) (f := fun i ↦ ‖v i‖)).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _ ↦ sq_nonneg _)))

theorem eight_at_a_site {M : ℕ} (hm : 0 < M) (p q r : ℕ) (v : Fin 8 → ℂ) :
    ∑ k, Complex.normSq (v k) ≤ 2 * Complex.normSq (∑ k, v k) +
      17 * ∑ k, gap3 M p q r k * Complex.normSq (v k) := by
  have hn := Complex.normSq_nonneg (∑ k, v k)
  have ht : 0 ≤ ∑ k, gap3 M p q r k * Complex.normSq (v k) :=
    sum_nonneg (fun k _ ↦ mul_nonneg (gap3_nonneg _ _ _ _ _) (Complex.normSq_nonneg _))
  by_cases h : ∃ k, gap3 M p q r k < 1
  · obtain ⟨k, hk⟩ := h
    let S := univ.erase k
    have hw : ∑ i ∈ S, Complex.normSq (v i) ≤
        ∑ i, gap3 M p q r i * Complex.normSq (v i) := by
      refine le_trans (b := ∑ i ∈ S, gap3 M p q r i * Complex.normSq (v i))
        (sum_le_sum fun i hi ↦ ?_) ?_
      · have hki := gap_separation hm p q r (ne_of_mem_erase hi)
        exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (by linarith)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦
          mul_nonneg (gap3_nonneg _ _ _ _ _) (Complex.normSq_nonneg _)
    have he : (∑ i, v i) - ∑ i ∈ S, v i = v k :=
      sub_eq_of_eq_add (add_sum_erase univ v (mem_univ k)).symm
    have hd := normSq_sub_two (∑ i, v i) (∑ i ∈ S, v i)
    rw [he] at hd
    rw [← add_sum_erase univ (fun i ↦ Complex.normSq (v i)) (mem_univ k)]
    linarith [cost_of_others S v]
  · push Not at h
    have hw := sum_le_sum (s := univ) (fun i _ ↦
      le_mul_of_one_le_left (Complex.normSq_nonneg (v i)) (h i))
    linarith

theorem scalar_gradient (E F G : ℂ) (v : Scalar N → ℂ) (a : Fin 4) (x : Fin N) :
    ((ghostStep N E F G a).map Jet2.c0 *ᵥ v) x =
      (adjFac true true E F G a x).c0 * v (0, inx a x) - v (0, x) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique,
    ghostStep, Matrix.map_apply, Matrix.of_apply, Jet2.sub_c0, apply_ite Jet2.c0,
    Jet2.zero_c0, Jet2.one_c0, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte]
  rfl

theorem energy_product (E v : ℂ) :
    Complex.normSq (E * v - v) = energy E * Complex.normSq v := by
  rw [show E * v - v = -((1 - E) * v) by ring, Complex.normSq_neg, Complex.normSq_mul]
  rfl

def along (v : Scalar N → ℂ) (x : Fin N) :=
  Complex.normSq ((bd x).c0 * v (0, nxt0 x) - v (0, x))

theorem scalar_form (p q r : ℕ) (v : Scalar N → ℂ) :
    let D := complexPhases N
    let g := energy (D.e (2 * p + 1)) + energy (D.e (2 * q + 1)) + energy (D.e (2 * r + 1))
    reForm ((ghOp D N p q r).map Jet2.c0) v =
      ∑ x : Fin N, (along v x + g * Complex.normSq (v (0, x))) := by
  intro D g
  rw [ghost_gram]
  simp only [Fin.sum_univ_four, map_c0_add, map_c0_mul, map_c0_jetAdjoint, reForm_add,
    reForm_conjTranspose_mul, nsq, scalar_gradient, adjFac_zero, adjFac_one_charged,
    adjFac_two, adjFac_three, Jet2.C_c0, jexp_c0, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [inx, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, energy_product, g, D, along]
  ring

def site {M : ℕ} (v : Block 1 M → ℂ) (x : Fin (2 * M)) (k : Fin 8) := v ((0, x), k)

def densityAt (M p q r : ℕ) (v : Block 1 M → ℂ) (x : Fin (2 * M)) :=
  ∑ k, (along (fun i ↦ v (i, k)) x + gap3 M p q r k * Complex.normSq (site v x k))

theorem densityAt_nonneg {M : ℕ} (p q r : ℕ) (v : Block 1 M → ℂ) (x : Fin (2 * M)) :
    0 ≤ densityAt M p q r v x :=
  sum_nonneg fun _ _ ↦ add_nonneg (Complex.normSq_nonneg _)
    (mul_nonneg (gap3_nonneg _ _ _ _ _) (Complex.normSq_nonneg _))

theorem ghost_form {M : ℕ} (hm : 0 < M) (p q r : ℕ) (v : Block 1 M → ℂ) :
    reForm ((ghostPart M (samples (2 * M) 0 p q r)).map Jet2.c0) v =
      ∑ x, densityAt M p q r v x := by
  rw [ghost_grid hm, map_c0_blockDiagonal, reForm_blockDiagonal]
  simp only [scalar_form]
  rw [sum_comm]
  rfl

theorem pair_bound {M : ℕ} (hm : 0 < M) (p q r : ℕ) (v : Block 1 M → ℂ) (x : Fin M) :
    let u := dblPos x
    let w := nxt0 u
    nsq (site v u) + nsq (site v w) ≤
      6 * Complex.normSq (∑ k, site v u k) +
      51 * (densityAt M p q r v u + densityAt M p q r v w) := by
  intro u w
  have hs : (bd u).c0 = 1 := by
    have hu : u.val + 1 ≠ 2 * M := by change 2 * x.val + 1 ≠ 2 * M; omega
    simp [bd, bdSign, hu]
  have he (k : Fin 8) :
      Complex.normSq (site v w k) ≤ 2 * Complex.normSq (site v u k) +
        2 * along (fun i ↦ v (i, k)) u := by
    have hh := normSq_sub_two (site v u k) (site v u k - site v w k)
    rw [sub_sub_cancel] at hh
    rw [along, hs, one_mul, ← Complex.normSq_neg (v ((0, w), k) - v ((0, u), k)), neg_sub]
    exact hh
  have ht := sum_le_sum (s := univ) (fun k _ ↦ he k)
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  have h₀ : 0 ≤ ∑ k, along (fun i ↦ v (i, k)) u :=
    sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h₁ := densityAt_nonneg p q r v w
  have hd : densityAt M p q r v u =
      (∑ k, along (fun i ↦ v (i, k)) u) +
      ∑ k, gap3 M p q r k * Complex.normSq (site v u k) := sum_add_distrib
  rw [hd]
  unfold nsq
  linarith [eight_at_a_site hm p q r (site v u)]

theorem scalar_pickup_bound {M : ℕ} (hm : 0 < M) (p q r : ℕ) (v : Block 1 M → ℂ) :
    nsq v ≤ 6 * nsq ((pathPgh M).map Jet2.c0 *ᵥ v) +
      51 * reForm ((ghostPart M (samples (2 * M) 0 p q r)).map Jet2.c0) v := by
  have hv : nsq v = ∑ x : Fin (2 * M), nsq (site v x) := by
    rw [nsq, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_unique]
    rfl
  have hp : nsq ((pathPgh M).map Jet2.c0 *ᵥ v) =
      ∑ x : Fin M, Complex.normSq (∑ k, site v (dblPos x) k) := by
    rw [nsq, Fintype.sum_prod_type, Fintype.sum_unique]
    refine sum_congr rfl fun x _ ↦ ?_
    exact congrArg Complex.normSq (pickup_apply M v x)
  rw [hv, hp, ghost_form hm, paired_sum (fun x ↦ nsq (site v x)),
    paired_sum (densityAt M p q r v), Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ pair_bound hm p q r v x

theorem ghost_floor {M : ℕ} (hm : 0 < M) (p q r : ℕ) {a m : ℝ}
    (hm₀ : 0 ≤ m) (ha : 6 * m ≤ a) (hg : 51 * m ≤ 1) (v : Block 1 M → ℂ) :
    m * nsq v ≤
      reForm ((ghostRung M a (samples (2 * M) 0 p q r)).map Jet2.c0) v := by
  have hn : 0 ≤ reForm ((ghostPart M (samples (2 * M) 0 p q r)).map Jet2.c0) v := by
    rw [ghost_form hm]
    exact sum_nonneg fun x _ ↦ densityAt_nonneg p q r v x
  rw [ghostRung, map_c0_add, reForm_add, map_c0_constHom_smul, map_c0_mul,
    map_c0_jetAdjoint, reForm_smul_conjTranspose_mul]
  linarith [mul_le_mul_of_nonneg_left (scalar_pickup_bound hm p q r v) hm₀,
    mul_le_mul_of_nonneg_right ha (nsq_nonneg ((pathPgh M).map Jet2.c0 *ᵥ v)),
    mul_le_mul_of_nonneg_right hg hn]

/-! ## The periodic geometries and their holonomies

The first axis carries the spatial cosine, the second is time. The four
arguments of `boundary` are the holonomies seen by a single colour channel.
The subtraction of π/N cancels the antiperiodic reference. It is present
even on the shorter time axis because the reference phases have period N.
-/

open Aperanton.LatticeGaugeModel4D (boxHalf4D boxFull4D)

def lengths (N T : ℕ) : Fin 4 → ℕ := ![N, T, N, N]

def timeFirst : Fin 4 ≃ Fin 4 := Equiv.swap 0 1

theorem half_geometry (M : ℕ) :
    lengths (2 * M) M = boxHalf4D M ∘ timeFirst := by
  funext i
  fin_cases i <;> rfl

theorem full_geometry (M : ℕ) :
    lengths (2 * M) (2 * M) = boxFull4D M ∘ timeFirst := by
  funext i
  fin_cases i <;> rfl

def boundary (N T : ℕ) (U : Frame) : Frame :=
  fun a ↦ Circle.exp ((U a : ℂ).arg / lengths N T a - Real.pi / N)

theorem circle_arg (u : Circle) : Circle.exp (u : ℂ).arg = u := by
  apply Subtype.ext
  simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (u : ℂ)

theorem boundary_identity (N T : ℕ) (U : Frame) (a : Fin 4) :
    boundary N T U a * Circle.exp (Real.pi / N) =
      Circle.exp ((U a : ℂ).arg / lengths N T a) := by
  rw [boundary, ← Circle.exp_add, sub_add_cancel]

theorem longitudinal_holonomy (hN : 0 < N) (T : ℕ) (U : Frame) :
    -((boundary N T U 0 : ℂ) ^ N) = (U 0 : ℂ) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have h : (Circle.exp (Real.pi / N) : ℂ) ^ N = -1 := by
    rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  have he := congrArg (fun v : Circle ↦ (v : ℂ) ^ N) (boundary_identity N T U 0)
  change ((boundary N T U 0 * Circle.exp (Real.pi / N) : Circle) : ℂ) ^ N =
    (Circle.exp ((U 0 : ℂ).arg / N) : ℂ) ^ N at he
  rw [Circle.coe_mul, mul_pow, h, mul_neg_one] at he
  have hu : Circle.exp ((U 0 : ℂ).arg / N) ^ N = U 0 := by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn, circle_arg]
  rw [← Circle.coe_pow (Circle.exp _), hu] at he
  exact he

theorem transverse_holonomy (N T : ℕ) (U : Frame) (a : Fin 4)
    (h : 0 < lengths N T a) (he : Even (lengths N T a)) (p b : ℕ) :
    let n := lengths N T a
    let z := boundary N T U a * grid n p
    ((z : ℂ) * (Circle.exp (Real.pi / N) : ℂ) * (-1 : ℂ) ^ b) ^ n = (U a : ℂ) := by
  intro n z
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hk : ((-1 : ℂ) ^ b) ^ n = 1 := by rw [pow_right_comm, he.neg_one_pow, one_pow]
  have hz : z * Circle.exp (Real.pi / N) =
      Circle.exp ((U a : ℂ).arg / n) * grid n p := by
    unfold z
    rw [mul_right_comm, boundary_identity]
  rw [mul_pow, hk, mul_one, ← Circle.coe_mul, hz, ← Circle.coe_pow, mul_pow,
    grid_pow h, mul_one, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn, circle_arg]

theorem boundary_distance {M T : ℕ} (hm : 0 < M) (ht : M ≤ T)
    (U : Frame) (i : Fin 4) : ‖(boundary (2 * M) T U i : ℂ) - 1‖ ≤ 2 * Real.pi / M := by
  have hL : M ≤ lengths (2 * M) T i := by
    fin_cases i <;> simp [lengths] <;> omega
  have h₀ : 0 < (M : ℝ) := by positivity
  rw [boundary, Circle.coe_exp, mul_comm]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_sub_le _ _).trans ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast,
    abs_of_pos Real.pi_pos, two_mul Real.pi, add_div]
  exact add_le_add (div_le_div₀ Real.pi_pos.le (Complex.abs_arg_le_pi _) h₀
    (by exact_mod_cast hL)) (div_le_div₀ Real.pi_pos.le le_rfl h₀
      (by exact_mod_cast (show M ≤ 2 * M by omega)))

theorem boundary_drift (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ T, M ≤ T → ∀ (U : Frame) (i : Fin 4),
      drift d (boundary (2 * M) T U i) ≤ ε := by
  obtain ⟨δ, hδ, hb⟩ := drift_small d he
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).eventually (gt_mem_nhds hδ)]
    with M hm hM T ht U i
  exact hb _ ((boundary_distance hm ht U i).trans_lt hM)

/-! ## A common geometric estimate for the two shapes -/

theorem rate_root {q : ℝ} (h : 0 ≤ q) (hq : q < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ M : ℕ, 160 ≤ M → q ^ (M / 80) ≤ ρ ^ M := by
  have hc : Continuous (fun x : ℝ ↦ x ^ 160) := by fun_prop
  obtain ⟨ρ, hρ, he⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    hc.continuousOn (show q ∈ Set.Icc ((0 : ℝ) ^ 160) (1 ^ 160) by
      simpa using And.intro h hq.le)
  change ρ ^ 160 = q at he
  have ht : ρ < 1 := hρ.2.lt_of_ne (fun hz ↦ by rw [hz, one_pow] at he; linarith)
  refine ⟨ρ, hρ.1, ht, fun M hm ↦ ?_⟩
  rw [← he, ← pow_mul]
  exact pow_le_pow_of_le_one hρ.1 ht.le (by omega)

def sumRung {K M : ℕ} (T : ℕ) (θ : Frame) (A : Frame → Matrix (Block K M) (Block K M)
    (Jet2 ℂ)) :=
  ((T : ℂ) * (2 * M : ℂ) ^ 2 / 8) * density (2 * M) T θ (fun z ↦ logDetJet2 (A z))

/-- The factor eight counts the aliases already grouped into each block.
This is the unnormalized sum over the three momentum axes. -/
theorem sumRung_eq {K M : ℕ} (hm : 0 < M) {T : ℕ} (ht : 0 < T) (θ : Frame)
    (A : Frame → Matrix (Block K M) (Block K M) (Jet2 ℂ)) :
    sumRung T θ A = (8 : ℂ)⁻¹ * ∑ p ∈ range T, ∑ u ∈ range (2 * M), ∑ v ∈ range (2 * M),
      logDetJet2 (A (point θ (grid T p) (grid (2 * M) u) (grid (2 * M) v))) := by
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [sumRung, density, average, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem card_block (K M : ℕ) : Fintype.card (Block K M) = K * (2 * M) * 8 := by
  simp [Block]

/-- The shared bound on the low spectrum and on the full log determinant.
The constants use only a common floor and a common bound on the three
coefficient matrices at the original grid points. -/
theorem uniform_rungs {K : ℕ} {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) :
    ∃ B C ρ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ A : Frame → Matrix (Block K M) (Block K M) (Jet2 ℂ),
        JetKernel (2 * M) 20 longitudinal A →
        (∀ p u v, BoundedJet b (A (samples (2 * M) 0 p u v))) →
        (∀ p u v w, m * nsq w ≤ reForm ((A (samples (2 * M) 0 p u v)).map Jet2.c0) w) →
        ∀ T : ℕ, M ≤ T → T ∣ 2 * M → ∀ U : Frame,
          let θ := boundary (2 * M) T U
          (∀ p u v, let z := point θ (grid T p) (grid (2 * M) u) (grid (2 * M) v)
                    IsUnit ((A z).map Jet2.c0).det ∧ ‖((A z).map Jet2.c0)⁻¹‖ ≤ B) ∧
          ‖sumRung T θ A - ((T : ℂ) / (2 * M : ℂ)) * sumRung (2 * M) 1 A‖ ≤
            C * (M : ℝ) ^ 4 * ρ ^ M := by
  let r := relax m b
  let q := shrink m b
  have hr := (relax_pos hm b).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  obtain ⟨ε, he, hlt⟩ := sample_slack (shrink_lt hm b)
  have he' : 0 ≤ increase ε q := by unfold increase; positivity
  obtain ⟨ρ, hρ, hρ1, hrho⟩ := rate_root he' hlt
  let B := inverseCost r (increase ε q)
  let E := errorCost r q b ε
  have hB : 0 ≤ B := inverseCost_nonneg hr hlt
  have hE : 0 ≤ E := by
    change 0 ≤ responseCost B (increase ε b)
    unfold responseCost increase
    positivity
  refine ⟨B, 32 * K * E, ρ, hB, by positivity, hρ, hρ1, ?_⟩
  filter_upwards [eventually_ge_atTop 160, boundary_drift 20 he] with M hM hθ
  intro A ha hj hf T ht hd U θ
  have h0 : 0 < 2 * M := by omega
  have ht' : T ≤ 2 * M := Nat.le_of_dvd h0 hd
  have hg : SampleBound (2 * M) A r q b :=
    ⟨fun p u v ↦ step_contraction hm _ (hj p u v).b0 (hf p u v),
      fun p u v ↦ (hj p u v).b1, fun p u v ↦ (hj p u v).b2⟩
  have hs : ∀ i, drift 20 ((1 : Frame) i) ≤ ε := fun _ ↦ by simpa [drift] using he.le
  have hθ' : ∀ i, drift 20 (θ i) ≤ ε := hθ T ht U
  refine ⟨(periodic_control ha (by omega) hr hq hb he.le hlt hg (by omega)
    hd θ hθ' 0).1, ?_⟩
  have hcomp := periodic_comparison ha hr hq hb he.le hlt hg hd (dvd_refl _)
    θ 1 hθ' hs (M / 80) (by omega) (by omega) (by omega)
  have hm' : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hscl : (T : ℂ) / (2 * M : ℂ) * ((↑(2 * M : ℕ) : ℂ) * (2 * M : ℂ) ^ 2 / 8) =
      (T : ℂ) * (2 * M : ℂ) ^ 2 / 8 := by push_cast; field_simp
  rw [sumRung, sumRung, ← mul_assoc, hscl, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)).trans ?_
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_ofNat, Complex.norm_ofNat, card_block]
  push_cast
  have hc : (T : ℝ) ≤ 2 * M := by exact_mod_cast ht'
  have hi := hrho M hM
  calc
    _ ≤ (2 * M : ℝ) * (2 * M : ℝ) ^ 2 / 8 *
        (2 * (K * (2 * M : ℝ) * 8 * E * ρ ^ M)) := by
      change (T : ℝ) * (2 * M : ℝ) ^ 2 / 8 *
        (2 * (K * (2 * M : ℝ) * 8 * E * increase ε q ^ (M / 80))) ≤ _
      gcongr
    _ = _ := by ring

/-! ## Uniform estimates for the actual vector and ghost matrices -/

def StableAt {K M : ℕ} (B : ℝ) (T : ℕ) (θ : Frame)
    (A : Frame → Matrix (Block K M) (Block K M) (Jet2 ℂ)) : Prop :=
  ∀ p q r : ℕ, let z := point θ (grid T p) (grid (2 * M) q) (grid (2 * M) r)
               IsUnit ((A z).map Jet2.c0).det ∧ ‖((A z).map Jet2.c0)⁻¹‖ ≤ B

theorem vector_periodic {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ B C ρ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ (c s : Bool) (a : ℝ), a₀ ≤ a → a ≤ a₁ →
        ∀ T : ℕ, M ≤ T → T ∣ 2 * M → ∀ U : Frame,
          let θ := boundary (2 * M) T U
          let A := vectorRung M c s a
          StableAt B T θ A ∧
            ‖sumRung T θ A - ((T : ℂ) / (2 * M : ℂ)) * sumRung (2 * M) 1 A‖ ≤
              C * (M : ℝ) ^ 4 * ρ ^ M := by
  obtain ⟨b, hb, hj⟩ := vector_bound a₁ (ha₀.le.trans ha₁)
  have hm : 0 < min 1 (min a₀ (6 / 37)) := by positivity
  obtain ⟨B, C, ρ, hB, hC, hρ, hρ1, h⟩ := uniform_rungs (K := 4) hm hb
  refine ⟨B, C, ρ, hB, hC, hρ, hρ1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with M hM ht c s a ha hu T hT hd U
  refine hM _ (vector_local M c s a) (hj M ht c s a (ha₀.le.trans ha) hu)
    (fun p q r v ↦ ?_) T hT hd U
  exact (mul_le_mul_of_nonneg_right (min_le_min le_rfl (min_le_min ha le_rfl))
    (nsq_nonneg v)).trans (vector_floor ht c s (ha₀.le.trans ha) p q r v)

theorem ghost_periodic {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ B C ρ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a → a ≤ a₁ →
        ∀ T : ℕ, M ≤ T → T ∣ 2 * M → ∀ U : Frame,
          let θ := boundary (2 * M) T U
          let A := ghostRung M a
          StableAt B T θ A ∧
            ‖sumRung T θ A - ((T : ℂ) / (2 * M : ℂ)) * sumRung (2 * M) 1 A‖ ≤
              C * (M : ℝ) ^ 4 * ρ ^ M := by
  obtain ⟨b, hb, hj⟩ := ghost_bound a₁ (ha₀.le.trans ha₁)
  let m := min (a₀ / 6) (1 / 51)
  have hm : 0 < m := by unfold m; positivity
  have h6 : 6 * m ≤ a₀ := by linarith [show m ≤ a₀ / 6 from min_le_left _ _]
  have h51 : 51 * m ≤ 1 := by linarith [show m ≤ 1 / 51 from min_le_right _ _]
  obtain ⟨B, C, ρ, hB, hC, hρ, hρ1, h⟩ := uniform_rungs (K := 1) hm hb
  refine ⟨B, C, ρ, hB, hC, hρ, hρ1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with M hM ht a ha hu T hT hd U
  exact hM _ (ghost_local M a) (hj M ht a (ha₀.le.trans ha) hu)
    (fun p q r ↦ ghost_floor (by omega) p q r hm.le (h6.trans ha) h51) T hT hd U

/-- The weights of the charged pair, two ghost contributions and the neutral
vector in the convention of `oneLoopBackgroundShift`. Only the fluctuation
determinants are included. The Schur matrices act on the retained field. -/
def rungSum (M T : ℕ) (a : ℝ) (charged neutral : Frame) :=
  sumRung T charged (vectorRung M true true a) - 2 * sumRung T charged (ghostRung M a) +
    (1 / 2 : ℂ) * sumRung T neutral (vectorRung M false false a)

/-- The neutral colour has trivial holonomy. -/
def periodicSum (M T : ℕ) (a : ℝ) (U : Frame) :=
  rungSum M T a (boundary (2 * M) T U) (boundary (2 * M) T 1)

def antiSum (M : ℕ) (a : ℝ) := rungSum M (2 * M) a 1 1

/-! ## Counting each block once

Shifting a transverse momentum through half a period permutes the alias
labels. Prove this on the original matrices, before identifying the eight
copies of each term in the full momentum sum.
-/

def bits (k : Fin 8) : Fin 3 → ℕ := ![k.val % 2, k.val / 2 % 2, k.val / 4]

def flipped : Fin 3 → Fin 8 → Fin 8 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5], ![4, 5, 6, 7, 0, 1, 2, 3]]

theorem flipped_twice : ∀ i k, flipped i (flipped i k) = k := by decide

def aliasFlip (i : Fin 3) : Equiv.Perm (Fin 8) :=
  ⟨flipped i, flipped i, flipped_twice i, flipped_twice i⟩

theorem flip_bits : ∀ i j k,
    bits (aliasFlip i k) j = if i = j then 1 - bits k j else bits k j := by decide

theorem bits_small : ∀ k j, bits k j < 2 := by decide

theorem baseE_bit {M : ℕ} (hm : 0 < M) (k : Fin 8) (i : Fin 3) :
    baseE M k i.succ = phE M 0 * (-1) ^ bits k i := by
  rw [← phE_alias M hm]
  fin_cases i <;> rfl

theorem flip_base {M : ℕ} (hm : 0 < M) (i j : Fin 3) (k : Fin 8) :
    baseE M (aliasFlip i k) j.succ =
      if i = j then -baseE M k j.succ else baseE M k j.succ := by
  rw [baseE_bit hm, baseE_bit hm, flip_bits]
  split
  · have h := bits_small k j
    generalize bits k j = n at *
    interval_cases n <;> simp
  · rfl

def negateAxis (z : Frame) (i : Fin 3) := move z i.succ (-1)

theorem negate_chain (z : Frame) (i : Fin 3) : negateAxis z i 0 = z 0 := by
  simp [negateAxis, move, Ne.symm (Fin.succ_ne_zero i)]

theorem flip_momentum {M : ℕ} (hm : 0 < M) (z : Frame) (i : Fin 3) (k : Fin 8) (j : Fin 3) :
    momentum M k (negateAxis z i) j.succ = momentum M (aliasFlip i k) z j.succ := by
  rw [momentum, momentum, flip_base hm]
  by_cases h : i = j
  · simp [negateAxis, move, h]
  · simp [negateAxis, move, h, Ne.symm h]

theorem flip_multipliers {M : ℕ} (hm : 0 < M) (z : Frame) (i : Fin 3)
    (k : Fin 8) (a : Fin 4) :
    let l := aliasFlip i k
    let w := negateAxis z i
    Jet2.C (w a : ℂ) * cstFac (baseE M k 1) (baseE M k 2) (baseE M k 3) a =
      Jet2.C (z a : ℂ) * cstFac (baseE M l 1) (baseE M l 2) (baseE M l 3) a ∧
    Jet2.C (conj (w a : ℂ)) *
      cstFac (conj (baseE M k 1)) (conj (baseE M k 2)) (conj (baseE M k 3)) a =
      Jet2.C (conj (z a : ℂ)) *
      cstFac (conj (baseE M l 1)) (conj (baseE M l 2)) (conj (baseE M l 3)) a := by
  dsimp only
  have he (j : Fin 3) := flip_momentum hm z i k j
  unfold momentum at he
  cases a using Fin.cases with
  | zero => simp [negate_chain, cstFac]
  | succ a =>
    have he' := he a
    have hc := congrArg (starRingEnd ℂ) he'
    simp only [map_mul] at hc
    have law {u v u' v' : ℂ} (h : u * v = u' * v') :
        Jet2.C u * Jet2.C v = Jet2.C u' * Jet2.C v' := by
      rw [← Jet2.C_mul, ← Jet2.C_mul, h]
    fin_cases a <;> exact ⟨law he', law hc⟩

theorem flip_factors {M : ℕ} (hm : 0 < M) (c : Bool) (z : Frame) (i : Fin 3) (k : Fin 8) :
    factor M c k (negateAxis z i) = factor M c (aliasFlip i k) z ∧
      reverseFactor M c k (negateAxis z i) = reverseFactor M c (aliasFlip i k) z := by
  constructor
  · funext a x
    have hh := (flip_multipliers hm z i k a).1
    unfold factor adjFac
    rw [← mul_assoc, mul_left_comm _ (sgnFac a x), hh]
    ring
  · funext a x
    have hh := (flip_multipliers hm z i k a).2
    unfold reverseFactor adjFac
    rw [← mul_assoc, mul_left_comm _ (sgnFac a x), hh]
    ring

theorem flip_twoLinks {M : ℕ} (hm : 0 < M) (c : Bool) (z : Frame) (i : Fin 3)
    (k : Fin 8) (a : Fin 4) (x : Fin M) :
    twoLinks c k (negateAxis z i) a x = twoLinks c (aliasFlip i k) z a x := by
  have he (y : Frame) (l : Fin 8) : twoLinks c l y a x =
      (Jet2.C (y a : ℂ) * cstFac (baseE M l 1) (baseE M l 2) (baseE M l 3) a) ^ 2 *
        (cenTurn M c (dblPos x) *
          ((if a = 0 then bd (dblPos x) * bd (nxt0 (dblPos x)) else 1) *
            (if c then halfMeanP M a x * Jet2.recip (halfMeanM M a x) else 1)) *
          cenTurnInv M c (endPos a x)) := by
    unfold twoLinks centredStep coarseStep planeEnd
    ring
  rw [he, he z, (flip_multipliers hm z i k a).1]

def flipIndex (K M : ℕ) (i : Fin 3) : Equiv.Perm (Block K M) :=
  Equiv.prodCongr (Equiv.refl _) (aliasFlip i)

theorem flip_reading {M : ℕ} (hm : 0 < M) (c : Bool) (z : Frame) (i : Fin 3)
    (u : Idx M) (v : Block 4 M) :
    readMatrix M c (negateAxis z i) u v = readMatrix M c z u (flipIndex 4 M i v) := by
  obtain ⟨hf, hg⟩ := flip_factors hm c z i v.2
  change _ = readMatrix M c z u (v.1, aliasFlip i v.2)
  simp only [readMatrix, Matrix.of_apply, wireRead, cornerRead, readPath, hf, hg,
    flip_twoLinks hm]

theorem twisted_eq {K : ℕ} (N : ℕ) {z v : Frame} (h : z 0 = v 0)
    {V W : ℕ → List (Term K Coeff)}
    (e : ∀ x, (V x).map (mapTerm (ev z)) = (W x).map (mapTerm (ev v))) :
    twistedOp N z V = twistedOp N v W := by
  let C (x : ℕ) (t : Stencil K ℂ) (i : Fin K × Fin N) :=
    ((t.filter fun r ↦ r.1 = i.1 ∧ mv N x r.2.1 = i.2.val).map fun r ↦
      bdSign N x r.2.1 * (r.2.2 * turn v r.2.1)).sum
  let P (x : ℕ) (t : Term K ℂ) (i j : Fin K × Fin N) :=
    t.1 * Jet2.map (starRingEnd ℂ) (C x t.2.1 i) * C x t.2.2 j
  have hh (w : Frame) (hw : w 0 = v 0) (x : ℕ) (t : Term K Coeff)
      (i j : Fin K × Fin N) :
      stencilForm N w x t i j = P x (mapTerm (ev w) t) i j := by
    have ht : turn w = turn v := by funext s; cases s <;> simp [turn, hw]
    simp only [stencilForm, P, C, localCoef, mapTerm, mapStencil, List.filter_map, List.map_map,
      Function.comp_def, ht]
  ext i j : 1
  simp only [twistedOp, Matrix.of_apply, hh z h, hh v rfl]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun xs ↦ (xs.map fun t ↦ P x t i j).sum) (e x)

theorem flip_twisted {M : ℕ} (hm : 0 < M) (c s : Bool) (z : Frame) (i : Fin 3) (k : Fin 8) :
    twistedOp (2 * M) (negateAxis z i) (vectorList M c s k) =
      twistedOp (2 * M) z (vectorList M c s (aliasFlip i k)) ∧
    twistedOp (2 * M) (negateAxis z i) (ghostList M k) =
      twistedOp (2 * M) z (ghostList M (aliasFlip i k)) := by
  have e1 : ev (negateAxis z i) (transversePhase M k 1) =
      ev z (transversePhase M (aliasFlip i k) 1) := flip_momentum hm z i k 0
  have e2 : ev (negateAxis z i) (transversePhase M k 2) =
      ev z (transversePhase M (aliasFlip i k) 2) := flip_momentum hm z i k 1
  have e3 : ev (negateAxis z i) (transversePhase M k 3) =
      ev z (transversePhase M (aliasFlip i k) 3) := flip_momentum hm z i k 2
  constructor
  · apply twisted_eq _ (negate_chain z i)
    intro x
    simp only [vectorList, vecTerms_map (compatible _ _), cos2_map (compatible _ _), e1, e2, e3]
  · apply twisted_eq _ (negate_chain z i)
    intro x
    simp only [ghostList, ghTerms_map (compatible _ _), cos2_map (compatible _ _), e1, e2, e3]

theorem flip_vector {M : ℕ} (hm : 0 < M) (c s : Bool) (a : ℝ) (z : Frame) (i : Fin 3) :
    vectorRung M c s a (negateAxis z i) =
      (vectorRung M c s a z).submatrix (flipIndex 4 M i) (flipIndex 4 M i) := by
  ext u v : 1
  simp only [vectorRung, Matrix.submatrix_apply, Matrix.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · change vectorPart M c s (negateAxis z i) u v =
      vectorPart M c s z (u.1, aliasFlip i u.2) (v.1, aliasFlip i v.2)
    simp only [vectorPart, Matrix.blockDiagonal_apply, EmbeddingLike.apply_eq_iff_eq,
      (flip_twisted hm c s z i _).1]
  · simp only [Matrix.mul_apply, jetAdjoint, Matrix.transpose_apply, Matrix.map_apply,
      flip_reading hm]

theorem flip_ghost {M : ℕ} (hm : 0 < M) (a : ℝ) (z : Frame) (i : Fin 3) :
    ghostRung M a (negateAxis z i) =
      (ghostRung M a z).submatrix (flipIndex 1 M i) (flipIndex 1 M i) := by
  ext u v : 1
  simp only [ghostRung, Matrix.submatrix_apply, Matrix.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · change ghostPart M (negateAxis z i) u v =
      ghostPart M z (u.1, aliasFlip i u.2) (v.1, aliasFlip i v.2)
    simp only [ghostPart, Matrix.blockDiagonal_apply, EmbeddingLike.apply_eq_iff_eq,
      (flip_twisted hm true true z i _).2]
  · rfl

theorem flip_log {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J (Jet2 ℂ))
    (e : Equiv.Perm J) : logDetJet2 (A.submatrix e e) = logDetJet2 A := by
  have htr (Y : Matrix J J ℂ) : (Y.submatrix e e).trace = Y.trace :=
    Equiv.sum_comp e (fun j ↦ Y j j)
  simp only [logDetJet2, ← Matrix.submatrix_map, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv, htr]

def Invariant (f : Frame → ℂ) := ∀ z i, f (negateAxis z i) = f z

theorem vector_invariant {M : ℕ} (hm : 0 < M) (c s : Bool) (a : ℝ) :
    Invariant (fun z ↦ logDetJet2 (vectorRung M c s a z)) := by
  intro z i
  dsimp only
  rw [flip_vector hm, flip_log]

theorem ghost_invariant {M : ℕ} (hm : 0 < M) (a : ℝ) :
    Invariant (fun z ↦ logDetJet2 (ghostRung M a z)) := by
  intro z i
  dsimp only
  rw [flip_ghost hm, flip_log]

theorem grid_negate {n : ℕ} (hn : 0 < n) (p : ℕ) :
    grid (2 * n) (n + p) = -grid (2 * n) p := by
  have h : tick (2 * n) ^ n = -1 := by
    have h₁ : (n : ℝ) ≠ 0 := by positivity
    rw [tick, ← Circle.exp_natCast_mul]
    push_cast
    rw [show (n : ℝ) * (2 * Real.pi / (2 * n)) = Real.pi by field_simp]
    apply Subtype.ext
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
  rw [grid, pow_add, h, neg_one_mul, grid]

theorem sum_grid_pair {n : ℕ} (hn : 0 < n) (g : Circle → ℂ) (he : ∀ u, g (-u) = g u) :
    ∑ i ∈ range (2 * n), g (grid (2 * n) i) = 2 * ∑ i ∈ range n, g (grid (2 * n) i) := by
  rw [show range (2 * n) = range (n + n) by rw [two_mul], Finset.sum_range_add,
    two_mul (∑ i ∈ range n, g (grid (2 * n) i))]
  simp only [grid_negate hn, he]

theorem point_neg (θ : Frame) (p q r : Circle) :
    point θ (-p) q r = negateAxis (point θ p q r) 0 ∧
    point θ p (-q) r = negateAxis (point θ p q r) 1 ∧
    point θ p q (-r) = negateAxis (point θ p q r) 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext a <;> fin_cases a <;> simp [point, negateAxis, move]

theorem sumRung_reps {K M T : ℕ} (hm : 0 < M) (ht : 0 < T) (θ : Frame)
    (A : Frame → Matrix (Block K M) (Block K M) (Jet2 ℂ))
    (hi : Invariant (fun z ↦ logDetJet2 (A z))) :
    sumRung (2 * T) θ A =
      ∑ p ∈ range T, ∑ u ∈ range M, ∑ v ∈ range M,
        logDetJet2 (A (point θ (grid (2 * T) p) (grid (2 * M) u) (grid (2 * M) v))) := by
  let f (p q r : Circle) := logDetJet2 (A (point θ p q r))
  let s (p q : Circle) := ∑ v ∈ range M, f p q (grid (2 * M) v)
  let t (p : Circle) := ∑ u ∈ range M, s p (grid (2 * M) u)
  have h₁ (p q r : Circle) : f (-p) q r = f p q r := by
    unfold f
    rw [(point_neg θ p q r).1]
    exact hi _ _
  have h₂ (p q r : Circle) : f p (-q) r = f p q r := by
    unfold f
    rw [(point_neg θ p q r).2.1]
    exact hi _ _
  have h₃ (p q r : Circle) : f p q (-r) = f p q r := by
    unfold f
    rw [(point_neg θ p q r).2.2]
    exact hi _ _
  have hr (p q : Circle) :
      ∑ v ∈ range (2 * M), f p q (grid (2 * M) v) = 2 * s p q :=
    sum_grid_pair hm (f p q) (h₃ p q)
  have hq (p : Circle) : ∑ u ∈ range (2 * M), s p (grid (2 * M) u) = 2 * t p :=
    sum_grid_pair hm (s p) (by intro q; simp only [s, h₂])
  have hp := sum_grid_pair ht t (by intro p; simp only [t, s, h₁])
  rw [sumRung_eq hm (by omega)]
  change (8 : ℂ)⁻¹ * (∑ p ∈ range (2 * T), ∑ u ∈ range (2 * M), ∑ v ∈ range (2 * M),
    f (grid (2 * T) p) (grid (2 * M) u) (grid (2 * M) v)) =
      ∑ p ∈ range T, t (grid (2 * T) p)
  simp only [hr, ← Finset.mul_sum, hq, hp]
  ring

/-- Each of the three terms counts precisely one representative per alias orbit. -/
theorem rungSum_reps {M T : ℕ} (hm : 0 < M) (ht : 0 < T) (a : ℝ) (U V : Frame) :
    rungSum M (2 * T) a U V =
      ∑ p ∈ range T, ∑ q ∈ range M, ∑ r ∈ range M,
        let z (θ : Frame) := point θ (grid (2 * T) p) (grid (2 * M) q) (grid (2 * M) r)
        logDetJet2 (vectorRung M true true a (z U)) - 2 * logDetJet2 (ghostRung M a (z U)) +
          1 / 2 * logDetJet2 (vectorRung M false false a (z V)) := by
  rw [rungSum, sumRung_reps hm ht _ _ (vector_invariant hm true true a),
    sumRung_reps hm ht _ _ (ghost_invariant hm a),
    sumRung_reps hm ht _ _ (vector_invariant hm false false a)]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ## Boundary values on the links and on the momentum representatives -/

theorem zero_mode_phase (M : ℕ) :
    phE M 0 = (Circle.exp (Real.pi / (2 * M : ℕ)) : ℂ) := by
  rw [phE, Circle.coe_exp]
  simp only [complexPhases]
  push_cast
  ring_nf

theorem boundary_mode {M : ℕ} (hm : 0 < M) (T : ℕ) (U : Frame)
    (p q r : ℕ) (k : Fin 8) (j : Fin 3) :
    let n := lengths (2 * M) T j.succ
    let θ := boundary (2 * M) T U
    let z := point θ (grid T p) (grid (2 * M) q) (grid (2 * M) r)
    momentum M k z j.succ =
      (Circle.exp ((U j.succ : ℂ).arg / n) : ℂ) *
        (grid n (![p, q, r] j) : ℂ) * (-1) ^ bits k j := by
  intro n θ z
  have hz : z j.succ = θ j.succ * grid n (![p, q, r] j) := by fin_cases j <;> rfl
  rw [momentum, hz, baseE_bit hm, zero_mode_phase, ← mul_assoc, ← Circle.coe_mul,
    mul_right_comm, boundary_identity]
  rfl

theorem mode_holonomy {M : ℕ} (hm : 0 < M) {T : ℕ} (ht : 0 < T) (he : Even T)
    (U : Frame) (p q r : ℕ) (k : Fin 8) (j : Fin 3) :
    let θ := boundary (2 * M) T U
    let z := point θ (grid T p) (grid (2 * M) q) (grid (2 * M) r)
    momentum M k z j.succ ^ lengths (2 * M) T j.succ = (U j.succ : ℂ) := by
  intro θ z
  let n := lengths (2 * M) T j.succ
  have hn : 0 < n ∧ Even n := by
    have h : 0 < 2 * M ∧ Even (2 * M) := ⟨by omega, even_two_mul _⟩
    fin_cases j
    · exact ⟨ht, he⟩
    · exact h
    · exact h
  have hz : z j.succ = θ j.succ * grid n (![p, q, r] j) := by fin_cases j <;> rfl
  rw [momentum, hz, baseE_bit hm, zero_mode_phase, ← mul_assoc]
  exact transverse_holonomy _ _ U j.succ hn.1 hn.2 (![p, q, r] j) (bits k j)

/-- The diagonal change of basis along the chain leaves the prescribed
holonomy on the seam and the identity on every interior forward link. -/
theorem boundary_link {N : ℕ} (T : ℕ) (U : Frame) (x : Fin N) :
    let z := (boundary N T U 0 : ℂ)
    z ^ x.val * (bd x).c0 * z =
      (if x.val + 1 = N then (U 0 : ℂ) else 1) * z ^ (nxt0 x).val := by
  intro z
  rcases forward_index x with h | ⟨hx, he⟩
  · have he : x.val + 1 ≠ N := by have := (nxt0 x).isLt; omega
    simp [bd, bdSign, he, h, pow_succ]
  · have hz : -(z ^ (x.val + 1)) = (U 0 : ℂ) := by
      rw [he]
      exact longitudinal_holonomy (by omega) T U
    have h : z ^ x.val * z = z ^ N := by rw [← pow_succ, he]
    simpa [bd, bdSign, he, hx, ← hz] using h

/-- After summing over momenta and colours, the error in either periodic
geometry has a summable bound. The sharpness can vary in a fixed positive
compact interval and the holonomy can vary with the side. -/
theorem colour_comparison {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a → a ≤ a₁ →
        ∀ T : ℕ, M ≤ T → T ∣ 2 * M → ∀ U : Frame,
          ‖periodicSum M T a U - ((T : ℂ) / (2 * M : ℂ)) * antiSum M a‖ ≤
            C * (M : ℝ) ^ 4 * ρ ^ M := by
  obtain ⟨_, V, r, _, hV, hr, hr1, hv⟩ := vector_periodic ha₀ ha₁
  obtain ⟨_, G, s, _, hG, hs, hs1, hg⟩ := ghost_periodic ha₀ ha₁
  refine ⟨V + 2 * G + V / 2, max r s, by positivity, hr.trans (le_max_left _ _),
    max_lt hr1 hs1, ?_⟩
  filter_upwards [hv, hg] with M h₁ h₂ a ha hu T ht hd U
  let w := (T : ℂ) / (2 * M : ℂ)
  let θ := boundary (2 * M) T
  let d := fun (c : Bool) (u : Frame) ↦ sumRung T (θ u) (vectorRung M c c a) -
    w * sumRung (2 * M) 1 (vectorRung M c c a)
  let e := sumRung T (θ U) (ghostRung M a) - w * sumRung (2 * M) 1 (ghostRung M a)
  have hvec (c : Bool) (u : Frame) : ‖d c u‖ ≤ V * (M : ℝ) ^ 4 * max r s ^ M :=
    (h₁ c c a ha hu T ht hd u).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_max_left _ _) _) (by positivity))
  have hgh : ‖e‖ ≤ G * (M : ℝ) ^ 4 * max r s ^ M :=
    (h₂ a ha hu T ht hd U).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (le_max_right _ _) _) (by positivity))
  have he : periodicSum M T a U - w * antiSum M a =
      d true U - 2 * e + 1 / 2 * d false 1 := by
    unfold periodicSum antiSum rungSum d e θ
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  linarith [hvec true U, hvec false 1]

theorem signed_periodic_bound {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a → a ≤ a₁ → ∀ U V : Frame,
        ‖2 * periodicSum M M a U - periodicSum M (2 * M) a V‖ ≤
          C * (M : ℝ) ^ 4 * ρ ^ M := by
  obtain ⟨C, ρ, hc, hρ, ht, h⟩ := colour_comparison ha₀ ha₁
  refine ⟨3 * C, ρ, by positivity, hρ, ht, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with M hM hm a ha hu U V
  have hh := hM a ha hu M le_rfl (dvd_mul_left M 2) U
  have hf := hM a ha hu (2 * M) (by omega) (dvd_refl _) V
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (M : ℂ) / (2 * M : ℂ) = 1 / 2 by field_simp] at hh
  rw [show ((2 * M : ℕ) : ℂ) / (2 * M : ℂ) = 1 by push_cast; field_simp, one_mul] at hf
  have he : 2 * periodicSum M M a U - periodicSum M (2 * M) a V =
      2 * (periodicSum M M a U - 1 / 2 * antiSum M a) -
        (periodicSum M (2 * M) a V - antiSum M a) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith

theorem signed_periodic_summable {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁)
    (a : ℕ → ℝ) (ha : ∀ᶠ M in atTop, a₀ ≤ a M ∧ a M ≤ a₁) (U V : ℕ → Frame) :
    Summable (fun M : ℕ ↦
      ‖2 * periodicSum M M (a M) (U M) - periodicSum M (2 * M) (a M) (V M)‖) := by
  obtain ⟨C, ρ, _, hρ, ht, h⟩ := signed_periodic_bound ha₀ ha₁
  have hr : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 4 hr).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [h, ha] with M hM he
  rw [Real.norm_of_nonneg (norm_nonneg _), ← mul_assoc]
  exact hM (a M) he.1 he.2 (U M) (V M)

/-! ## Including the determinant of the variable sharpness

Both vector channels contain the subtraction of the log determinant of D.
This term cancels by the equality of the two total volumes at every side.
The ghost penalty is scalar and independent of the amplitude.
-/

def radiusTerm (M T : ℕ) (a : ℝ) :=
  (T : ℂ) * (2 * M : ℂ) ^ 2 / 8 * (3 / 2) * logDetJet2 (penalty M a)

def periodicFluctuation (M T : ℕ) (a : ℝ) (U : Frame) :=
  periodicSum M T a U - radiusTerm M T a

def antiFluctuation (M : ℕ) (a : ℝ) :=
  antiSum M a - radiusTerm M (2 * M) a

theorem radius_reps (M T : ℕ) {a : ℝ} (ha : 0 < a) :
    -radiusTerm M (2 * T) a = ∑ _p ∈ range T, ∑ _q ∈ range M, ∑ _r ∈ range M,
      ((correction M : ℂ) + 1 / 2 * (correction M : ℂ)) := by
  simp only [radiusTerm, penalty_logDet M ha, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem radius_cancels (M : ℕ) (a : ℝ) (U V : Frame) :
    2 * periodicFluctuation M M a U - periodicFluctuation M (2 * M) a V =
      2 * periodicSum M M a U - periodicSum M (2 * M) a V := by
  unfold periodicFluctuation radiusTerm
  push_cast
  ring

theorem fluctuation_comparison {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a → a ≤ a₁ → ∀ T : ℕ, M ≤ T → T ∣ 2 * M →
        ∀ U : Frame,
          ‖periodicFluctuation M T a U - ((T : ℂ) / (2 * M : ℂ)) * antiFluctuation M a‖ ≤
            C * (M : ℝ) ^ 4 * ρ ^ M := by
  obtain ⟨C, ρ, hc, hρ, ht, h⟩ := colour_comparison ha₀ ha₁
  refine ⟨C, ρ, hc, hρ, ht, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with M hM hm a ha hu T hT hd U
  have he : (T : ℂ) / (2 * M : ℂ) * radiusTerm M (2 * M) a = radiusTerm M T a := by
    have hn : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold radiusTerm
    push_cast
    field_simp
  rw [periodicFluctuation, antiFluctuation, mul_sub, he, sub_sub_sub_cancel_right]
  exact hM a ha hu T hT hd U

/-- Summability before division by the volume, including the radius
correction, for any choice of flat phases on each of the two boxes. -/
theorem signed_fluctuation_summable {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁)
    (a : ℕ → ℝ) (ha : ∀ᶠ M in atTop, a₀ ≤ a M ∧ a M ≤ a₁) (U V : ℕ → Frame) :
    Summable (fun M : ℕ ↦
      ‖2 * periodicFluctuation M M (a M) (U M) - periodicFluctuation M (2 * M) (a M) (V M)‖) := by
  simp only [radius_cancels]
  exact signed_periodic_summable ha₀ ha₁ a ha U V


end
end Aperanton.PeriodicComparisonOfTheCentredWilsonFluctuationAtSecondOrder4D
