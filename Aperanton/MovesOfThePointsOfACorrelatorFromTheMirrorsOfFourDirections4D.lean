/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# Small moves of the points of a correlator cost little, by the mirrors of four directions

Namespace `Aperanton.MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D`.

## What it proves

`C` is a function of the finite words of cells of the lattice `ℤ⁴` (a correlator of a rung).

1. `abs_step_middle_le`: A SEQUENCE THAT IS CONVEX UP TO A LOSS AND BOUNDED HAS SMALL STEPS IN THE
   MIDDLE: with second differences at least `-ε` and values at most `B` on `0, …, 2 M`, the step
   at `M` is at most `2 B / M + ε (M + 1) / 2`.
2. `cluster_step`: THE MOVE OF A CLUSTER BY ONE STEP `d`: from the positivity in the two mirrors
   `R` and `R - d` (four words, coefficients at most one, loss `ε`) and a bound `B` of the
   pairings of the clusters, the correlator of a cluster behind the mirror and a cluster ahead of
   it changes by at most `4 B / M + ε (M + 1) / 4` when the second one moves by `d`.
3. `Direction`, `Direction.move_one`: THE MOVE OF ONE POINT along a direction with two mirrors, for
   configurations whose heights in that direction are apart by `4 M + 10`: twice that number.
4. `Mirrors`, `Mirrors.move`: from THE THREE MIRRORS OF A RUNG (the mirror of the time through a
   plane of sites and through a layer, and the mirror of the exchange of the time and the first
   axis), the shifts and the permutations of the axes: **if the points of `n` and `n'` differ by
   at most `t` along every axis and the heights of the points of `n` along `e₂`, `e₀ - e₂`,
   `e₁ - e₂`, `e₃ - e₂` are pairwise apart by `4 M + 32 t + 20`, then**
   `|C n' - C n| ≤ k (7 t) (2 (4 B / M + ε (M + 1) / 4))`.
   With `M` the gap over a number and `t` the move, both in units of the spacing, the bound is
   a multiple of (move) / (gap), at every spacing: A COMMON MODULUS.

## From which hypotheses

The symmetries and the positive sums in the mirrors, with a loss `ε`, for words of at most `κ`
cells in the cube of half side `Λ`, and a bound `B` of the correlators of at most `2 κ` cells that
are pairwise apart by `M` in that cube. No bound of a derivative and no smallness is among them.

## The row in the library

The limits of the correlators have the mirrors and the symmetries of the lattice
(`LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D`); its hypothesis
`ShellModulus`, a common modulus of the correlators, is what `Mirrors.move` gives at the
configurations with gaps along the four directions. The positivity through a layer is
`layer_refl_pos` of `LayerReflectionConfig4D`. Searched on 2026-12-25 at 23:10 with
`hand_20261210b/tools/allsearch/sg.mjs` and by grep over the library: no statement bounds the
change of a correlator under a move of its points.

## The constants at the values the hypotheses force

At the spacing `a`, a gap `g` and a move `η` of the points: `M` is about `g / (8 a)`, `t` is
`η / a`, and the bound is `56 k t B / M`, about `450 k B η / g`: no spacing is in it. The loss
enters as `ε t M`, at most `ε / a ²` times a number; the loss of the mirror of the exchange
along a cold schedule is below every power of `a`.

## The controls

A correlator that does not change under any move: both sides hold with `B` its value. Two points
and `C {v, v'} = (-1) ^ (v 0 - v' 0)` has the mirror through a plane of sites and all shifts, and
its steps are `2` at every distance: the mirror through a layer is what it does not have.

## The field it works towards

The invariance of the limits under the rotations without the hypothesis `ShellModulus` of
`complete_of_cold_schedule_and_productBound_from_three`
(`MidpointClauseFromTheProductBoundFromThreePointsOnAlongAColdSchedule4D`): at any places of a
plane almost every transverse coordinate gives gaps along the four directions; and two points at
any distance have gaps along the four directions after a signed permutation of the axes that
takes the largest coordinate of their difference to `e₂`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

namespace Aperanton.MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D

noncomputable section

/-! ## 1. A bounded sequence that is convex up to a loss has small steps in the middle -/

section Sequence

variable {f : ℕ → ℝ} {M : ℕ} {B ε : ℝ}

lemma after_middle (hconv : ∀ s, s + 2 ≤ 2 * M → -ε ≤ f (s + 2) - 2 * f (s + 1) + f s) :
    ∀ j : ℕ, j ≤ M → (j + 1 ≤ M → f (M + 1) - f M - j * ε ≤ f (M + j + 1) - f (M + j)) ∧
      j * (f (M + 1) - f M) - ε * (j * (j - 1) / 2) ≤ f (M + j) - f M := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rw [Nat.cast_zero, zero_mul, sub_zero, add_zero]
    · rw [Nat.cast_zero, add_zero]
      linarith
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h1' := h1 hj
    have e2 : M + (j + 1) = M + j + 1 := by ring
    refine ⟨fun hj2 ↦ ?_, ?_⟩
    · have h3 := hconv (M + j) (by omega)
      have e1 : M + (j + 1) + 1 = M + j + 2 := by ring
      rw [e1, e2]
      push_cast
      linarith
    · rw [e2]
      push_cast
      have e : ((j : ℝ) + 1) * (f (M + 1) - f M) - ε * (((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) / 2)
          = (f (M + 1) - f M - j * ε)
            + (j * (f (M + 1) - f M) - ε * (j * ((j : ℝ) - 1) / 2)) := by ring
      rw [e]
      linarith

lemma before_middle (hconv : ∀ s, s + 2 ≤ 2 * M → -ε ≤ f (s + 2) - 2 * f (s + 1) + f s) :
    ∀ j i : ℕ, i + j = M → f (i + 1) - f i ≤ f (M + 1) - f M + j * ε ∧
      f M - f i ≤ j * (f (M + 1) - f M) + ε * (j * (j + 1) / 2) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = M := by omega
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, zero_mul, add_zero]
    · rw [Nat.cast_zero]
      linarith
  | succ j ih =>
    intro i hi
    obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
    have h1' : f (i + 2) - f (i + 1) ≤ f (M + 1) - f M + j * ε := h1
    have h3 := hconv i (by omega)
    push_cast
    refine ⟨by linarith, ?_⟩
    have e : ((j : ℝ) + 1) * (f (M + 1) - f M) + ε * (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) / 2)
        = (j * (f (M + 1) - f M) + ε * (j * ((j : ℝ) + 1) / 2))
          + (f (M + 1) - f M + (j * ε + ε)) := by ring
    rw [e]
    linarith

/-- **A SEQUENCE THAT IS CONVEX UP TO A LOSS AND BOUNDED HAS SMALL STEPS IN THE MIDDLE.** -/
theorem abs_step_middle_le (hM : 0 < M) (hε : 0 ≤ ε)
    (hconv : ∀ s, s + 2 ≤ 2 * M → -ε ≤ f (s + 2) - 2 * f (s + 1) + f s)
    (hB : ∀ s, s ≤ 2 * M → |f s| ≤ B) :
    |f (M + 1) - f M| ≤ 2 * B / M + ε * (M + 1) / 2 := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 := (after_middle hconv M le_rfl).2
  have h2 := (before_middle hconv M 0 (by omega)).2
  have b0 := abs_le.mp (hB 0 (by omega))
  have bM := abs_le.mp (hB M (by omega))
  have b2 := abs_le.mp (hB (M + M) (by omega))
  have hp : 0 ≤ ε * M := mul_nonneg hε hM'.le
  have e : 2 * B / M + ε * (M + 1) / 2 = (2 * B + ε * (M * (M + 1) / 2)) / M := by
    field_simp
  rw [e, abs_le, ← neg_div, div_le_iff₀ hM', le_div_iff₀ hM']
  constructor
  · linarith [mul_comm (f (M + 1) - f M) (M : ℝ)]
  · have e3 : ε * ((M : ℝ) * (M + 1) / 2) = ε * (M * (M - 1) / 2) + ε * M := by ring
    rw [e3]
    linarith [mul_comm (f (M + 1) - f M) (M : ℝ)]

end Sequence

/-! ## 2. The move of a cluster by one step -/

section Cluster

variable {V : Type*} [AddCommGroup V]

lemma map_add_map_add (w : Multiset V) (a b : V) :
    (w.map (· + a)).map (· + b) = w.map (· + (a + b)) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ add_assoc v a b

/-- the value at a word in the mirror `R` and a second word moved on by `s` steps `d` -/
def pairing (C : Multiset V → ℝ) (R : V → V) (d : V) (x y : Multiset V) (s : ℕ) : ℝ :=
  C (x.map R + y.map (· + s • d))

lemma back_nsmul {R : V → V} {d : V} (hRd : ∀ v, R (v + d) = R v - d) (t : ℕ) (v : V) :
    R (v + t • d) = R v - t • d := by
  induction t with
  | zero => rw [zero_nsmul, add_zero, sub_zero]
  | succ t ih => rw [succ_nsmul, ← add_assoc, hRd, ih, sub_sub]

variable {C : Multiset V → ℝ} {R : V → V} {d : V}

/-- The pairing of two moved words reads the sum of the moves. -/
lemma pairing_moved (hshift : ∀ (v : V) (w : Multiset V), C (w.map (· + v)) = C w)
    (hRd : ∀ v, R (v + d) = R v - d) (x y : Multiset V) (c t₁ t₂ : ℕ) :
    C ((x.map (· + t₁ • d)).map (fun v ↦ R v - c • d) + y.map (· + t₂ • d))
      = pairing C R d x y (t₁ + t₂ + c) := by
  have e1 : ((x.map (· + t₁ • d)).map (fun v ↦ R v - c • d)).map (· + (t₁ + c) • d)
      = x.map R := by
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun v _ ↦ ?_
    change R (v + t₁ • d) - c • d + (t₁ + c) • d = R v
    rw [back_nsmul hRd, add_nsmul, sub_sub, sub_add_cancel]
  have e2 : (y.map (· + t₂ • d)).map (· + (t₁ + c) • d) = y.map (· + (t₁ + t₂ + c) • d) := by
    rw [map_add_map_add, ← add_nsmul, show t₂ + (t₁ + c) = t₁ + t₂ + c by ring]
  refine (hshift ((t₁ + c) • d) _).symm.trans (congrArg C ?_)
  rw [Multiset.map_add, e1, e2]

/-- The pairing is symmetric. -/
lemma pairing_symm (hshift : ∀ (v : V) (w : Multiset V), C (w.map (· + v)) = C w)
    (hrefl : ∀ w : Multiset V, C (w.map R) = C w) (hRR : ∀ v, R (R v) = v)
    (hRd : ∀ v, R (v + d) = R v - d) (x y : Multiset V) (s : ℕ) :
    pairing C R d x y s = pairing C R d y x s := by
  have e0 : (x.map R).map R = x := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun v _ ↦ hRR v).trans (Multiset.map_id' x)
  have e2 : ((y.map (· + s • d)).map R).map (· + s • d) = y.map R := by
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun v _ ↦ ?_
    change R (v + s • d) + s • d = R v
    rw [back_nsmul hRd, sub_add_cancel]
  unfold pairing
  refine (hrefl _).symm.trans ((hshift (s • d) _).symm.trans (congrArg C ?_))
  rw [Multiset.map_add, Multiset.map_add, e0, e2, add_comm]

lemma forall_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

/-- The second differences of the pairings of a sum of two words. -/
lemma second_difference (hshift : ∀ (v : V) (w : Multiset V), C (w.map (· + v)) = C w)
    (hRd : ∀ v, R (v + d) = R v - d) {ε : ℝ} {A : Set V} {κ c : ℕ}
    (hpos : ∀ (w : Fin 4 → Multiset V) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
      (∀ i, ∀ v ∈ w i, v ∈ A) → (∀ i, |a i| ≤ 1) →
      -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map (fun v ↦ R v - c • d) + w j))
    {l q : Multiset V} (hl : l.card ≤ κ) (hq : q.card ≤ κ) {b : ℕ}
    (hlA : ∀ v ∈ l, v + b • d ∈ A ∧ v + (b + 1) • d ∈ A)
    (hqA : ∀ v ∈ q, v + b • d ∈ A ∧ v + (b + 1) • d ∈ A) {σ : ℝ} (hσ : |σ| ≤ 1) :
    -ε ≤ (pairing C R d l l (2 * b + c + 2) - 2 * pairing C R d l l (2 * b + c + 1)
          + pairing C R d l l (2 * b + c))
      + σ * (pairing C R d l q (2 * b + c + 2) - 2 * pairing C R d l q (2 * b + c + 1)
          + pairing C R d l q (2 * b + c))
      + σ * (pairing C R d q l (2 * b + c + 2) - 2 * pairing C R d q l (2 * b + c + 1)
          + pairing C R d q l (2 * b + c))
      + σ * σ * (pairing C R d q q (2 * b + c + 2) - 2 * pairing C R d q q (2 * b + c + 1)
          + pairing C R d q q (2 * b + c)) := by
  obtain ⟨x, x0, x1, x2, x3⟩ : ∃ x : Fin 4 → Multiset V, x 0 = l ∧ x 1 = l ∧ x 2 = q ∧ x 3 = q :=
    ⟨![l, l, q, q], rfl, rfl, rfl, rfl⟩
  obtain ⟨t, t0, t1, t2, t3⟩ : ∃ t : Fin 4 → ℕ, t 0 = b ∧ t 1 = b + 1 ∧ t 2 = b ∧ t 3 = b + 1 :=
    ⟨![b, b + 1, b, b + 1], rfl, rfl, rfl, rfl⟩
  obtain ⟨a, a0, a1, a2, a3⟩ : ∃ a : Fin 4 → ℝ, a 0 = 1 ∧ a 1 = -1 ∧ a 2 = σ ∧ a 3 = -σ :=
    ⟨![1, -1, σ, -σ], rfl, rfl, rfl, rfl⟩
  have k1 : ∀ i, ((x i).map (· + t i • d)).card ≤ κ := fun i ↦ by
    rw [Multiset.card_map]
    revert i
    exact forall_four (by rw [x0]; exact hl) (by rw [x1]; exact hl) (by rw [x2]; exact hq)
      (by rw [x3]; exact hq)
  have k2 : ∀ i, ∀ v ∈ (x i).map (· + t i • d), v ∈ A := by
    have h : ∀ i, ∀ v ∈ x i, v + t i • d ∈ A :=
      forall_four (by rw [x0, t0]; exact fun v hv ↦ (hlA v hv).1)
        (by rw [x1, t1]; exact fun v hv ↦ (hlA v hv).2)
        (by rw [x2, t2]; exact fun v hv ↦ (hqA v hv).1)
        (by rw [x3, t3]; exact fun v hv ↦ (hqA v hv).2)
    intro i v hv
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
    exact h i v' hv'
  have k3 : ∀ i, |a i| ≤ 1 :=
    forall_four (by rw [a0, abs_one]) (by rw [a1, abs_neg, abs_one]) (by rw [a2]; exact hσ)
      (by rw [a3, abs_neg]; exact hσ)
  have h := hpos (fun i ↦ (x i).map (· + t i • d)) a k1 k2 k3
  simp only [pairing_moved hshift hRd] at h
  refine h.trans (le_of_eq ?_)
  have n00 : b + b + c = 2 * b + c := by ring
  have n01 : b + (b + 1) + c = 2 * b + c + 1 := by ring
  have n10 : b + 1 + b + c = 2 * b + c + 1 := by ring
  have n11 : b + 1 + (b + 1) + c = 2 * b + c + 2 := by ring
  simp only [Fin.sum_univ_four, x0, x1, x2, x3, t0, t1, t2, t3, a0, a1, a2, a3, n00, n01, n10, n11]
  ring

/-- **THE MOVE OF A CLUSTER BY ONE STEP**, from the positive sums in the two mirrors `R` and
    `R - d` and a bound of the pairings. -/
theorem cluster_step (hshift : ∀ (v : V) (w : Multiset V), C (w.map (· + v)) = C w)
    (hrefl : ∀ w : Multiset V, C (w.map R) = C w) (hRR : ∀ v, R (R v) = v)
    (hRd : ∀ v, R (v + d) = R v - d) {ε : ℝ} (hε : 0 ≤ ε) {A : Set V} {κ : ℕ}
    (hpos : ∀ (w : Fin 4 → Multiset V) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
      (∀ i, ∀ v ∈ w i, v ∈ A) → (∀ i, |a i| ≤ 1) →
      -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map R + w j))
    (hpos' : ∀ (w : Fin 4 → Multiset V) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
      (∀ i, ∀ v ∈ w i, v ∈ A) → (∀ i, |a i| ≤ 1) →
      -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map (fun v ↦ R v - d) + w j))
    {l q : Multiset V} (hl : l.card ≤ κ) (hq : q.card ≤ κ) {M : ℕ} (hM : 0 < M)
    (hlA : ∀ s, s ≤ M → ∀ v ∈ l, v + s • d ∈ A) (hqA : ∀ s, s ≤ M → ∀ v ∈ q, v + s • d ∈ A)
    {B : ℝ} (hll : ∀ s, s ≤ 2 * M → |pairing C R d l l s| ≤ B)
    (hlq : ∀ s, s ≤ 2 * M → |pairing C R d l q s| ≤ B)
    (hqq : ∀ s, s ≤ 2 * M → |pairing C R d q q s| ≤ B) :
    |pairing C R d l q (M + 1) - pairing C R d l q M| ≤ 4 * B / M + ε * (M + 1) / 4 := by
  have hposc : ∀ c : ℕ, c < 2 → ∀ (w : Fin 4 → Multiset V) (a : Fin 4 → ℝ),
      (∀ i, (w i).card ≤ κ) → (∀ i, ∀ v ∈ w i, v ∈ A) → (∀ i, |a i| ≤ 1) →
      -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map (fun v ↦ R v - c • d) + w j) := by
    intro c hc w a h1 h2 h3
    interval_cases c
    · have h := hpos w a h1 h2 h3
      have e : (fun v ↦ R v - 0 • d) = R := funext fun v ↦ by rw [zero_nsmul, sub_zero]
      rw [e]
      exact h
    · have h := hpos' w a h1 h2 h3
      have e : (fun v ↦ R v - 1 • d) = fun v ↦ R v - d := funext fun v ↦ by rw [one_nsmul]
      rw [e]
      exact h
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℕ → ℝ, ∀ σ s, P σ s = pairing C R d l l s
      + 2 * σ * pairing C R d l q s + σ * σ * pairing C R d q q s := ⟨_, fun _ _ ↦ rfl⟩
  have hsec : ∀ σ : ℝ, |σ| ≤ 1 → ∀ s, s + 2 ≤ 2 * M →
      -ε ≤ P σ (s + 2) - 2 * P σ (s + 1) + P σ s := by
    intro σ hσ s hs
    obtain ⟨b, c, hc, rfl⟩ : ∃ b c, c < 2 ∧ s = 2 * b + c :=
      ⟨s / 2, s % 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod s 2).symm⟩
    have h := second_difference hshift hRd (hposc c hc) hl hq (b := b)
      (fun v hv ↦ ⟨hlA b (by omega) v hv, hlA (b + 1) (by omega) v hv⟩)
      (fun v hv ↦ ⟨hqA b (by omega) v hv, hqA (b + 1) (by omega) v hv⟩) hσ
    simp only [pairing_symm hshift hrefl hRR hRd q l] at h
    refine h.trans (le_of_eq ?_)
    rw [hP, hP, hP]
    ring
  have hbd : ∀ σ : ℝ, |σ| ≤ 1 → ∀ s, s ≤ 2 * M → |P σ s| ≤ 4 * B := by
    intro σ hσ s hs
    have b1 := hll s hs
    have b2 := hlq s hs
    have b3 := hqq s hs
    have hB0 : 0 ≤ B := (abs_nonneg _).trans b1
    rw [hP]
    have a2 : |2 * σ * pairing C R d l q s| ≤ 2 * B := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [mul_le_mul hσ b2 (abs_nonneg _) zero_le_one]
    have a3 : |σ * σ * pairing C R d q q s| ≤ B := by
      rw [abs_mul, abs_mul]
      have h1 : |σ| * |σ| ≤ 1 := by nlinarith [abs_nonneg σ]
      nlinarith [mul_le_mul h1 b3 (abs_nonneg _) zero_le_one]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_add_le (pairing C R d l l s) (2 * σ * pairing C R d l q s)]
  have g1 := abs_step_middle_le hM hε (hsec 1 (le_of_eq abs_one)) (hbd 1 (le_of_eq abs_one))
  have hm1 : |(-1 : ℝ)| ≤ 1 := le_of_eq (by rw [abs_neg, abs_one])
  have g2 := abs_step_middle_le hM hε (hsec (-1) hm1) (hbd (-1) hm1)
  have e : pairing C R d l q (M + 1) - pairing C R d l q M
      = 1 / 4 * ((P 1 (M + 1) - P 1 M) - (P (-1) (M + 1) - P (-1) M)) := by
    rw [hP, hP, hP, hP]
    ring
  have e2 : 4 * B / M + ε * (M + 1) / 4
      = 1 / 4 * ((2 * (4 * B) / M + ε * (M + 1) / 2) + (2 * (4 * B) / M + ε * (M + 1) / 2)) := by
    ring
  rw [e, e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add g1 g2)) (by norm_num)

end Cluster

/-! ## 3. Cells, and a direction with two mirrors -/

/-- the cells of the endless lattice -/
abbrev Cell : Type := Fin 4 → ℤ

/-- two cells that are apart by at least `D` along some axis -/
def Far (D : ℤ) (v v' : Cell) : Prop := ∃ ν, D ≤ |v ν - v' ν|

lemma Far.symm {D : ℤ} {v v' : Cell} (h : Far D v v') : Far D v' v := by
  obtain ⟨ν, hν⟩ := h
  exact ⟨ν, by rwa [abs_sub_comm]⟩

lemma Far.ne {D : ℤ} {v v' : Cell} (h : Far D v v') (hD : 0 < D) : v ≠ v' := by
  rintro rfl
  obtain ⟨ν, hν⟩ := h
  rw [sub_self, abs_zero] at hν
  omega

lemma Far.add {D : ℤ} {v v' : Cell} (h : Far D v v') (x : Cell) : Far D (v + x) (v' + x) := by
  obtain ⟨ν, hν⟩ := h
  refine ⟨ν, ?_⟩
  rwa [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]

/-- the cells of a word are pairwise distinct and apart by at least `D` -/
def Apart (D : ℤ) (w : Multiset Cell) : Prop :=
  w.Nodup ∧ ∀ v ∈ w, ∀ v' ∈ w, v ≠ v' → Far D v v'

lemma Apart.map {D : ℤ} {w : Multiset Cell} (h : Apart D w) {g : Cell → Cell}
    (hg : Function.Injective g) (hfar : ∀ v v', Far D v v' → Far D (g v) (g v')) :
    Apart D (w.map g) := by
  refine ⟨h.1.map hg, fun v hv v' hv' hne ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hv
  obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.mp hv'
  exact hfar _ _ (h.2 x hx x' hx' fun e ↦ hne (congrArg g e))

lemma Apart.map_add {D : ℤ} {w : Multiset Cell} (h : Apart D w) (x : Cell) :
    Apart D (w.map (· + x)) := h.map (add_left_injective x) fun _ _ hf ↦ hf.add x

lemma Apart.add {D : ℤ} {x y : Multiset Cell} (hx : Apart D x) (hy : Apart D y)
    (h : ∀ v ∈ x, ∀ v' ∈ y, v ≠ v' ∧ Far D v v') : Apart D (x + y) := by
  refine ⟨Multiset.nodup_add.mpr ⟨hx.1, hy.1, Multiset.disjoint_left.mpr fun {v} hv hv' ↦
    (h v hv v hv').1 rfl⟩, fun v hv v' hv' hne ↦ ?_⟩
  rcases Multiset.mem_add.mp hv with hv | hv <;> rcases Multiset.mem_add.mp hv' with hv' | hv'
  · exact hx.2 v hv v' hv' hne
  · exact (h v hv v' hv').2
  · exact (h v' hv' v hv).2.symm
  · exact hy.2 v hv v' hv' hne

/-- **A DIRECTION WITH TWO MIRRORS** for a function `C` of the words of cells: a mirror `R` that
    takes a step `d` back, the height `π` of a cell, which the mirror reverses up to one unit, and
    the positive sums, with a loss `ε`, in the mirrors `R` and `R - d`, for four words of at most
    `κ` cells of height at least three in the cube of half side `Λ`. -/
structure Direction (C : Multiset Cell → ℝ) (Λ : ℤ) (κ : ℕ) (ε : ℝ) (R : Cell → Cell) (d : Cell)
    (π : Cell →+ ℤ) : Prop where
  shift : ∀ (v : Cell) (w : Multiset Cell), C (w.map (· + v)) = C w
  refl : ∀ w : Multiset Cell, C (w.map R) = C w
  invol : ∀ v, R (R v) = v
  back : ∀ v, R (v + d) = R v - d
  far : ∀ {D : ℤ} {v v' : Cell}, Far D v v' → Far D (R v) (R v')
  near : ∀ {r : ℤ} {v : Cell}, (∀ ν, |v ν| ≤ r) → ∀ ν, |R v ν| ≤ r + 1
  step : ∀ ν, |d ν| ≤ 1
  height : ∀ v, -π v - 1 ≤ π (R v) ∧ π (R v) ≤ -π v
  along : 0 ≤ π d ∧ π d ≤ 2
  apart : ∀ {D : ℤ} {v v' : Cell}, 2 * D ≤ |π v - π v'| → Far D v v'
  size : ∀ {r : ℤ} {v : Cell}, (∀ ν, |v ν| ≤ r) → |π v| ≤ 2 * r
  unit : ∃ u : Cell, π u = 1 ∧ ∀ ν, |u ν| ≤ 1
  nonneg : 0 ≤ ε
  pos : ∀ (w : Fin 4 → Multiset Cell) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
    (∀ i, ∀ v ∈ w i, (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ π v) → (∀ i, |a i| ≤ 1) →
    -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map R + w j)
  pos' : ∀ (w : Fin 4 → Multiset Cell) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
    (∀ i, ∀ v ∈ w i, (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ π v) → (∀ i, |a i| ≤ 1) →
    -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map (fun v ↦ R v - d) + w j)

namespace Direction

variable {C : Multiset Cell → ℝ} {Λ : ℤ} {κ : ℕ} {ε : ℝ} {R : Cell → Cell} {d : Cell}
  {π : Cell →+ ℤ} (h : Direction C Λ κ ε R d π)

include h

lemma injective : Function.Injective R := fun v v' e ↦ by
  rw [← h.invol v, e, h.invol]

/-- A cell moved on by at most `S` steps. -/
lemma moved {r S c : ℤ} {v : Cell} (hv : ∀ ν, |v ν| ≤ r) (hc : c ≤ π v) {s : ℕ} (hs : (s : ℤ) ≤ S) :
    (∀ ν, |(v + s • d) ν| ≤ r + S) ∧ c ≤ π (v + s • d) := by
  have h0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  refine ⟨fun ν ↦ ?_, ?_⟩
  · have h1 := abs_le.mp (h.step ν)
    have h2 : |((s : ℤ) * d ν)| ≤ S := by
      rw [abs_mul, abs_of_nonneg h0]
      nlinarith [h.step ν, abs_nonneg (d ν)]
    have e : (v + s • d) ν = v ν + (s : ℤ) * d ν := by
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hv ν) h2)
  · rw [map_add, map_nsmul, nsmul_eq_mul]
    nlinarith [h.along.1]

/-- **THE MOVE OF THE UPPER CLUSTER.** -/
theorem move_upper {M : ℕ} (hM : 0 < M) {B : ℝ}
    (hB : ∀ w : Multiset Cell, w.card ≤ 2 * κ → Apart M w → (∀ v ∈ w, ∀ ν, |v ν| ≤ Λ) →
      |C w| ≤ B)
    {lo up : Multiset Cell} (hlo : lo.card ≤ κ) (hup : up.card ≤ κ) (alo : Apart M lo)
    (aup : Apart M up) {r : ℤ} (ilo : ∀ v ∈ lo, ∀ ν, |v ν| ≤ r) (iup : ∀ v ∈ up, ∀ ν, |v ν| ≤ r)
    (hΛ : 3 * r + 10 * M + 18 ≤ Λ) {z : ℤ} (hz : |z| ≤ 2 * r + 4 * M + 10)
    (h1 : ∀ v ∈ lo, π v ≤ z - 4 * M - 8) (h2 : ∀ v ∈ up, z ≤ π v) :
    |C (lo + up.map (· + d)) - C (lo + up)| ≤ 4 * B / M + ε * (M + 1) / 4 := by
  obtain ⟨u, hu1, hu⟩ := h.unit
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = -z + 3 * M + 4 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Cell, x = t • u := ⟨_, rfl⟩
  have hπx : π x = t := by rw [hx, map_zsmul, hu1, smul_eq_mul, mul_one]
  have hxν : ∀ ν, |x ν| ≤ 2 * r + 7 * M + 14 := fun ν ↦ by
    have e : x ν = t * u ν := by rw [hx, Pi.smul_apply, smul_eq_mul]
    have h3 := abs_le.mp hz
    have h4 : |t| ≤ 2 * r + 7 * M + 14 := by
      rw [ht, abs_le]
      constructor <;> linarith [h3.1, h3.2]
    rw [e, abs_mul]
    nlinarith [hu ν, abs_nonneg (u ν), abs_nonneg t]
  have hMd : ∀ ν, |(M • d) ν| ≤ M := fun ν ↦ by
    have e : (M • d) ν = (M : ℤ) * d ν := by rw [Pi.smul_apply, nsmul_eq_mul]
    rw [e, abs_mul, abs_of_pos hM0]
    nlinarith [h.step ν, abs_nonneg (d ν)]
  have hπM : π (M • d) = M * π d := by rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨l, hl⟩ : ∃ l, l = (lo.map (· + x)).map R := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = up.map (· + (x - M • d)) := ⟨_, rfl⟩
  have eR : l.map R = lo.map (· + x) := by
    rw [hl, Multiset.map_map]
    exact (Multiset.map_congr rfl fun v _ ↦ h.invol v).trans (Multiset.map_id' _)
  -- where the cells of the four words lie
  have m1 : ∀ v ∈ l.map R, (∀ ν, |v ν| ≤ 3 * r + 7 * M + 14) ∧ π v ≤ -M - 4 := fun v hv ↦ by
    rw [eR] at hv
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
    refine ⟨fun ν ↦ ?_, ?_⟩
    · exact (abs_add_le (v' ν) (x ν)).trans (by linarith [ilo v' hv' ν, hxν ν])
    · rw [map_add, hπx, ht]
      linarith [h1 v' hv']
  have m2 : ∀ v ∈ l, (∀ ν, |v ν| ≤ 3 * r + 7 * M + 15) ∧ M + 3 ≤ π v := fun v hv ↦ by
    have h3 := m1 (R v) (Multiset.mem_map_of_mem R hv)
    have h4 := h.near h3.1
    have h5 := h.height (R v)
    rw [h.invol] at h4 h5
    exact ⟨fun ν ↦ (h4 ν).trans (by linarith), by linarith [h3.2, h5.1]⟩
  have m3 : ∀ v ∈ q, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 14) ∧ M + 4 ≤ π v := fun v hv ↦ by
    rw [hq] at hv
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
    refine ⟨fun ν ↦ ?_, ?_⟩
    · have h3 : |(x - M • d) ν| ≤ 2 * r + 7 * M + 14 + M :=
        (abs_sub (x ν) ((M • d) ν)).trans (add_le_add (hxν ν) (hMd ν))
      exact (abs_add_le (v' ν) ((x - M • d) ν)).trans (by linarith [iup v' hv' ν])
    · rw [map_add, map_sub, hπx, hπM, ht]
      nlinarith [h2 v' hv', h.along.2]
  have m4 : ∀ v ∈ q.map R, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 15) ∧ π v ≤ -M - 4 := fun v hv ↦ by
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
    have h3 := m3 v' hv'
    exact ⟨fun ν ↦ (h.near h3.1 ν).trans (by linarith), by linarith [(h.height v').2, h3.2]⟩
  -- the words are apart
  have a1 : Apart M (l.map R) := by rw [eR]; exact alo.map_add x
  have a2 : Apart M l := by
    rw [hl]
    exact (alo.map_add x).map h.injective fun _ _ hf ↦ h.far hf
  have a3 : Apart M q := by rw [hq]; exact aup.map_add _
  have a4 : Apart M (q.map R) := a3.map h.injective fun _ _ hf ↦ h.far hf
  have hcl : l.card ≤ κ := by rw [hl, Multiset.card_map, Multiset.card_map]; exact hlo
  have hcq : q.card ≤ κ := by rw [hq, Multiset.card_map]; exact hup
  have bd : ∀ {x y : Multiset Cell}, x.card ≤ κ → y.card ≤ κ → Apart M (x.map R) → Apart M y →
      (∀ v ∈ x.map R, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 15) ∧ π v ≤ -M - 4) →
      (∀ v ∈ y, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 15) ∧ M + 3 ≤ π v) →
      3 * r + 10 * M + 18 ≤ Λ → ∀ s, s ≤ 2 * M → (∀ v ∈ y, ∀ ν, |(v + s • d) ν| ≤ Λ) →
      |pairing C R d x y s| ≤ B := by
    intro x y hx hy ax ay px py hL s hs hin
    refine hB _ ?_ (ax.add (ay.map_add _) fun v hv v' hv' ↦ ?_) fun v hv ↦ ?_
    · rw [Multiset.card_add, Multiset.card_map, Multiset.card_map]
      omega
    · obtain ⟨v'', hv'', rfl⟩ := Multiset.mem_map.mp hv'
      have h3 := (px v hv).2
      have h4 := (h.moved (py v'' hv'').1 (py v'' hv'').2 (le_refl (s : ℤ))).2
      have h5 : 2 * (M : ℤ) ≤ |π v - π (v'' + s • d)| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      have h6 := h.apart h5
      exact ⟨h6.ne hM0, h6⟩
    · rcases Multiset.mem_add.mp hv with hv | hv
      · exact fun ν ↦ ((px v hv).1 ν).trans (by linarith)
      · obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
        exact hin v' hv'
  have w2 : ∀ s, s ≤ 2 * M → ∀ v ∈ l, ∀ ν, |(v + s • d) ν| ≤ Λ := fun s hs v hv ν ↦
    ((h.moved (m2 v hv).1 (m2 v hv).2 (S := 2 * M) (by exact_mod_cast hs)).1 ν).trans
      (by linarith)
  have w3 : ∀ s, s ≤ 2 * M → ∀ v ∈ q, ∀ ν, |(v + s • d) ν| ≤ Λ := fun s hs v hv ν ↦
    ((h.moved (m3 v hv).1 (m3 v hv).2 (S := 2 * M) (by exact_mod_cast hs)).1 ν).trans
      (by linarith)
  have p1 : ∀ v ∈ l.map R, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 15) ∧ π v ≤ -M - 4 := fun v hv ↦
    ⟨fun ν ↦ ((m1 v hv).1 ν).trans (by linarith), (m1 v hv).2⟩
  have p2 : ∀ v ∈ l, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 15) ∧ M + 3 ≤ π v := fun v hv ↦
    ⟨fun ν ↦ ((m2 v hv).1 ν).trans (by linarith), (m2 v hv).2⟩
  have p3 : ∀ v ∈ q, (∀ ν, |v ν| ≤ 3 * r + 8 * M + 15) ∧ M + 3 ≤ π v := fun v hv ↦
    ⟨fun ν ↦ ((m3 v hv).1 ν).trans (by linarith), by linarith [(m3 v hv).2]⟩
  have key := cluster_step h.shift h.refl h.invol h.back h.nonneg
    (A := {v | (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ π v}) h.pos h.pos' hcl hcq hM
    (fun s hs v hv ↦ ⟨w2 s (by omega) v hv,
      le_trans (by linarith) (h.moved (m2 v hv).1 (m2 v hv).2 (le_refl (s : ℤ))).2⟩)
    (fun s hs v hv ↦ ⟨w3 s (by omega) v hv,
      le_trans (by linarith) (h.moved (m3 v hv).1 (m3 v hv).2 (le_refl (s : ℤ))).2⟩)
    (B := B) (fun s hs ↦ bd hcl hcl a1 a2 p1 p2 hΛ s hs (w2 s hs))
    (fun s hs ↦ bd hcl hcq a1 a3 p1 p3 hΛ s hs (w3 s hs))
    (fun s hs ↦ bd hcq hcq a4 a3 m4 p3 hΛ s hs (w3 s hs))
  have e1 : pairing C R d l q M = C (lo + up) := by
    unfold pairing
    rw [eR, hq, map_add_map_add, sub_add_cancel, ← Multiset.map_add, h.shift]
  have e2 : pairing C R d l q (M + 1) = C (lo + up.map (· + d)) := by
    have e3 : x - M • d + (M + 1) • d = d + x := by
      rw [succ_nsmul]
      abel
    unfold pairing
    rw [eR, hq, map_add_map_add, e3, ← map_add_map_add, ← Multiset.map_add, h.shift]
  rwa [e1, e2] at key

end Direction

/-! ## 4. The word of a configuration, and the move of one point -/

/-- the word of a configuration -/
def cfg {ι : Type*} [Fintype ι] (n : ι → Cell) : Multiset Cell := Finset.univ.val.map n

lemma cfg_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Cell) (A : Finset ι) :
    cfg n = Aᶜ.val.map n + A.val.map n := by
  have h : (Finset.univ : Finset ι).val = Aᶜ.val + A.val := by
    have h1 : (Finset.univ : Finset ι) = Aᶜ.disjUnion A disjoint_compl_left := by
      rw [Finset.disjUnion_eq_union, Finset.union_comm, Finset.union_compl]
    exact congrArg Finset.val h1
  unfold cfg
  rw [h, Multiset.map_add]

namespace Direction

variable {C : Multiset Cell → ℝ} {Λ : ℤ} {κ : ℕ} {ε : ℝ} {R : Cell → Cell} {d : Cell}
  {π : Cell →+ ℤ} (h : Direction C Λ κ ε R d π)

include h

/-- **THE MOVE OF THE POINTS OF AN UPPER SET.** -/
theorem move_set {M : ℕ} (hM : 0 < M) {B : ℝ}
    (hB : ∀ w : Multiset Cell, w.card ≤ 2 * κ → Apart M w → (∀ v ∈ w, ∀ ν, |v ν| ≤ Λ) →
      |C w| ≤ B)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ κ) {n : ι → Cell}
    (hap : ∀ i j, i ≠ j → Far M (n i) (n j)) {r : ℤ} (hin : ∀ i ν, |n i ν| ≤ r)
    (hΛ : 3 * r + 10 * M + 18 ≤ Λ) (A : Finset ι) {z : ℤ} (hz : |z| ≤ 2 * r + 4 * M + 10)
    (hlo : ∀ j, j ∉ A → π (n j) ≤ z - 4 * M - 8) (hup : ∀ j ∈ A, z ≤ π (n j)) :
    |C (cfg fun j ↦ if j ∈ A then n j + d else n j) - C (cfg n)|
      ≤ 4 * B / M + ε * (M + 1) / 4 := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hinj : Function.Injective n := fun i j hij ↦ by
    by_contra hne
    exact (hap i j hne).ne hM0 hij
  have happ : ∀ S : Finset ι, Apart M (S.val.map n) := fun S ↦
    ⟨S.nodup.map hinj, fun v hv v' hv' hne ↦ by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hv
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hv'
      exact hap i j fun e ↦ hne (congrArg n e)⟩
  have hcard : ∀ S : Finset ι, (S.val.map n).card ≤ κ := fun S ↦ by
    rw [Multiset.card_map]
    exact (Finset.card_le_univ S).trans hι
  have hins : ∀ S : Finset ι, ∀ v ∈ S.val.map n, ∀ ν, |v ν| ≤ r := fun S v hv ↦ by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hv
    exact hin i
  have key := h.move_upper hM hB (hcard Aᶜ) (hcard A) (happ Aᶜ) (happ A) (hins Aᶜ) (hins A) hΛ hz
    (fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hv
      exact hlo j (Finset.mem_compl.mp hj))
    (fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hv
      exact hup j hj)
  have e1 : cfg (fun j ↦ if j ∈ A then n j + d else n j)
      = Aᶜ.val.map n + (A.val.map n).map (· + d) := by
    rw [cfg_eq_add _ A, Multiset.map_map]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun j hj ↦ ?_)
      (Multiset.map_congr rfl fun j hj ↦ ?_)
    · exact ite_eq_right (Finset.mem_compl.mp hj)
    · exact ite_eq_left hj
  rw [e1, cfg_eq_add n A]
  exact key

/-- **THE MOVE OF ONE POINT** by a step, at configurations whose other heights are away from its
    height: two moves of upper sets. -/
theorem move_one {M : ℕ} (hM : 0 < M) {B : ℝ}
    (hB : ∀ w : Multiset Cell, w.card ≤ 2 * κ → Apart M w → (∀ v ∈ w, ∀ ν, |v ν| ≤ Λ) →
      |C w| ≤ B)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ κ) {n : ι → Cell} (i : ι)
    (hap : ∀ j j', j ≠ j' → Far M (n j) (n j'))
    (hap' : ∀ j j', j ≠ j' →
      Far M (Function.update n i (n i + d) j) (Function.update n i (n i + d) j'))
    {r : ℤ} (hin : ∀ j ν, |n j ν| ≤ r) (hin' : ∀ j ν, |Function.update n i (n i + d) j ν| ≤ r)
    (hΛ : 3 * r + 10 * M + 18 ≤ Λ) (hgap : ∀ j, j ≠ i → 4 * M + 10 ≤ |π (n j) - π (n i)|) :
    |C (cfg (Function.update n i (n i + d))) - C (cfg n)|
      ≤ 2 * (4 * B / M + ε * (M + 1) / 4) := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨A₁, hA₁⟩ : ∃ A : Finset ι, ∀ j, j ∈ A ↔ π (n i) ≤ π (n j) :=
    ⟨Finset.univ.filter fun j ↦ π (n i) ≤ π (n j), fun j ↦ by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j)]⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : Finset ι, ∀ j, j ∈ A ↔ π (n i) < π (n j) :=
    ⟨Finset.univ.filter fun j ↦ π (n i) < π (n j), fun j ↦ by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j)]⟩
  have hs := abs_le.mp (h.size (hin i))
  have hal := h.along
  have k1 := h.move_set hM hB hι hap hin hΛ A₁ (z := π (n i))
    (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun j hj ↦ by
      have h1 : π (n j) < π (n i) := not_le.mp fun hle ↦ hj ((hA₁ j).mpr hle)
      have h2 := hgap j fun e ↦ by
        rw [e] at h1
        exact lt_irrefl _ h1
      rw [abs_of_neg (by linarith)] at h2
      linarith)
    (fun j hj ↦ (hA₁ j).mp hj)
  have k2 := h.move_set hM hB hι hap' hin' hΛ A₂ (z := π (n i) + 4 * M + 10)
    (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun j hj ↦ by
      have h1 : π (n j) ≤ π (n i) := not_lt.mp fun hlt ↦ hj ((hA₂ j).mpr hlt)
      by_cases e : j = i
      · rw [e, Function.update_self, map_add]
        linarith [hal.2]
      · rw [Function.update_of_ne e]
        linarith)
    (fun j hj ↦ by
      have h1 := (hA₂ j).mp hj
      have e : j ≠ i := fun e ↦ by
        rw [e] at h1
        exact lt_irrefl _ h1
      have h2 := hgap j e
      rw [abs_of_pos (by linarith)] at h2
      rw [Function.update_of_ne e]
      linarith)
  have e1 : (fun j ↦ if j ∈ A₂ then Function.update n i (n i + d) j + d
      else Function.update n i (n i + d) j) = fun j ↦ if j ∈ A₁ then n j + d else n j := by
    funext j
    by_cases e : j = i
    · rw [e, ite_eq_right fun hi ↦ lt_irrefl _ ((hA₂ i).mp hi), Function.update_self,
        ite_eq_left ((hA₁ i).mpr le_rfl)]
    · have h2 := hgap j e
      rw [Function.update_of_ne e]
      by_cases h3 : π (n i) < π (n j)
      · rw [ite_eq_left ((hA₂ j).mpr h3), ite_eq_left ((hA₁ j).mpr h3.le)]
      · have h4 : ¬ π (n i) ≤ π (n j) := fun h5 ↦ by
          have h6 : π (n j) = π (n i) := le_antisymm (not_lt.mp h3) h5
          rw [h6, sub_self, abs_zero] at h2
          linarith
        rw [ite_eq_right fun hj ↦ h3 ((hA₂ j).mp hj), ite_eq_right fun hj ↦ h4 ((hA₁ j).mp hj)]
  rw [e1] at k2
  have e2 : C (cfg (Function.update n i (n i + d))) - C (cfg n)
      = (C (cfg fun j ↦ if j ∈ A₁ then n j + d else n j) - C (cfg n))
        - (C (cfg fun j ↦ if j ∈ A₁ then n j + d else n j)
          - C (cfg (Function.update n i (n i + d)))) := by ring
  rw [e2, two_mul]
  exact (abs_sub _ _).trans (add_le_add k1 k2)

end Direction

/-! ## 5. Directions carried by a permutation of the axes -/

/-- a permutation of the axes on the cells -/
def onAxes (σ : Equiv.Perm (Fin 4)) : Cell →+ Cell where
  toFun v := v ∘ σ
  map_zero' := rfl
  map_add' _ _ := rfl

lemma comp_symm_comp (σ : Equiv.Perm (Fin 4)) (v : Cell) : (v ∘ σ.symm) ∘ σ = v :=
  funext fun ν ↦ congrArg v (σ.symm_apply_apply ν)

lemma comp_comp_symm (σ : Equiv.Perm (Fin 4)) (v : Cell) : (v ∘ σ) ∘ σ.symm = v :=
  funext fun ν ↦ congrArg v (σ.apply_symm_apply ν)

lemma Far.comp {D : ℤ} {v v' : Cell} (h : Far D v v') (σ : Equiv.Perm (Fin 4)) :
    Far D (v ∘ σ) (v' ∘ σ) := by
  obtain ⟨ν, hν⟩ := h
  refine ⟨σ.symm ν, ?_⟩
  change D ≤ |v (σ (σ.symm ν)) - v' (σ (σ.symm ν))|
  rwa [σ.apply_symm_apply]

/-- **A DIRECTION, CARRIED BY A PERMUTATION OF THE AXES.** -/
theorem Direction.pull {C : Multiset Cell → ℝ} {Λ : ℤ} {κ : ℕ} {ε : ℝ} {R : Cell → Cell}
    {d : Cell} {π : Cell →+ ℤ} (h : Direction C Λ κ ε R d π)
    (hC : ∀ (τ : Equiv.Perm (Fin 4)) (w : Multiset Cell), C (w.map fun v ↦ v ∘ τ) = C w)
    (σ : Equiv.Perm (Fin 4)) :
    Direction C Λ κ ε (fun v ↦ R (v ∘ σ) ∘ σ.symm) (d ∘ σ.symm) (π.comp (onAxes σ)) := by
  have hC2 : ∀ (g : Cell → Cell) (x y : Multiset Cell),
      C (x.map (fun v ↦ g (v ∘ σ) ∘ σ.symm) + y)
        = C ((x.map fun v ↦ v ∘ σ).map g + y.map fun v ↦ v ∘ σ) := fun g x y ↦ by
    rw [← hC σ (x.map (fun v ↦ g (v ∘ σ) ∘ σ.symm) + y), Multiset.map_add, Multiset.map_map,
      Multiset.map_map]
    refine congrArg C (congrArg (· + _) (Multiset.map_congr rfl fun v _ ↦ ?_))
    exact comp_symm_comp σ (g (v ∘ σ))
  have hw : ∀ (w : Fin 4 → Multiset Cell), (∀ i, ∀ v ∈ w i, (∀ ν, |v ν| ≤ Λ)
      ∧ 3 ≤ (π.comp (onAxes σ)) v) → ∀ i, ∀ v ∈ (w i).map (fun v ↦ v ∘ σ),
        (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ π v := fun w hA i v hv ↦ by
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
    exact ⟨fun ν ↦ (hA i v' hv').1 (σ ν), (hA i v' hv').2⟩
  exact
    { shift := h.shift
      refl := fun w ↦ by
        have h1 := hC2 R w 0
        rw [add_zero, Multiset.map_zero, add_zero, h.refl, hC] at h1
        exact h1
      invol := fun v ↦ by
        change R ((R (v ∘ σ) ∘ σ.symm) ∘ σ) ∘ σ.symm = v
        rw [comp_symm_comp, h.invol, comp_comp_symm]
      back := fun v ↦ by
        have e : (v + d ∘ σ.symm) ∘ σ = v ∘ σ + d := by
          change v ∘ σ + (d ∘ σ.symm) ∘ σ = v ∘ σ + d
          rw [comp_symm_comp]
        change R ((v + d ∘ σ.symm) ∘ σ) ∘ σ.symm = R (v ∘ σ) ∘ σ.symm - d ∘ σ.symm
        rw [e, h.back]
        rfl
      far := fun hf ↦ (h.far (hf.comp σ)).comp σ.symm
      near := fun {_ _} hv ν ↦ h.near (fun μ ↦ hv (σ μ)) (σ.symm ν)
      step := fun ν ↦ h.step (σ.symm ν)
      height := fun v ↦ by
        change -π (v ∘ σ) - 1 ≤ π ((R (v ∘ σ) ∘ σ.symm) ∘ σ)
          ∧ π ((R (v ∘ σ) ∘ σ.symm) ∘ σ) ≤ -π (v ∘ σ)
        rw [comp_symm_comp]
        exact h.height (v ∘ σ)
      along := by
        change 0 ≤ π ((d ∘ σ.symm) ∘ σ) ∧ π ((d ∘ σ.symm) ∘ σ) ≤ 2
        rw [comp_symm_comp]
        exact h.along
      apart := fun {D v v'} hD ↦ by
        have h1 := (h.apart (D := D) (v := v ∘ σ) (v' := v' ∘ σ) hD).comp σ.symm
        rwa [comp_comp_symm, comp_comp_symm] at h1
      size := fun {_ _} hv ↦ h.size fun ν ↦ hv (σ ν)
      unit := by
        obtain ⟨u, hu, hu1⟩ := h.unit
        refine ⟨u ∘ σ.symm, ?_, fun ν ↦ hu1 (σ.symm ν)⟩
        change π ((u ∘ σ.symm) ∘ σ) = 1
        rwa [comp_symm_comp]
      nonneg := h.nonneg
      pos := fun w a hc hA ha ↦ by
        have h1 := h.pos (fun i ↦ (w i).map fun v ↦ v ∘ σ) a
          (fun i ↦ by rw [Multiset.card_map]; exact hc i) (hw w hA) ha
        simp only [hC2 R]
        exact h1
      pos' := fun w a hc hA ha ↦ by
        have h1 := h.pos' (fun i ↦ (w i).map fun v ↦ v ∘ σ) a
          (fun i ↦ by rw [Multiset.card_map]; exact hc i) (hw w hA) ha
        have e : ∀ x y : Multiset Cell,
            C (x.map (fun v ↦ R (v ∘ σ) ∘ σ.symm - d ∘ σ.symm) + y)
              = C ((x.map fun v ↦ v ∘ σ).map (fun v ↦ R v - d) + y.map fun v ↦ v ∘ σ) :=
          fun x y ↦ hC2 (fun v ↦ R v - d) x y
        simp only [e]
        exact h1 }

/-! ## 6. The three mirrors of a rung and the four directions -/

/-- the mirror of the time on the cells: the cells of the time `0` go to those of the time `-1` -/
def timeBack (v : Cell) : Cell := Function.update v 0 (-v 0 - 1)

lemma timeBack_zero (v : Cell) : timeBack v 0 = -v 0 - 1 := Function.update_self _ _ _

lemma timeBack_ne (v : Cell) {ν : Fin 4} (hν : ν ≠ 0) : timeBack v ν = v ν :=
  Function.update_of_ne hν _ _

/-- one step of the time -/
def oneTime : Cell := Pi.single 0 1

lemma oneTime_zero : oneTime 0 = 1 := Pi.single_eq_same 0 1

lemma oneTime_ne {ν : Fin 4} (hν : ν ≠ 0) : oneTime ν = 0 := Pi.single_eq_of_ne hν 1

/-- one step of the time and one step back of the first axis -/
def oneDiag : Cell := ![1, -1, 0, 0]

/-- the step `e₀ - e₂` -/
def stepA : Cell := ![1, 0, -1, 0]

/-- the step `e₁ - e₂` -/
def stepB : Cell := ![0, 1, -1, 0]

/-- the step `e₂` -/
def stepC : Cell := ![0, 0, 1, 0]

/-- the step `e₃ - e₂` -/
def stepD : Cell := ![0, 0, -1, 1]

/-- **THE MIRRORS OF A RUNG** for a function `C` of the words of cells: it does not change under
    the shifts, the permutations of the axes and the mirror of the time; its sums over the pairs of
    four words of at most `κ` cells in the cube of half side `Λ`, with coefficients of size at most
    one, are at least `-ε` in the mirror of the time through a plane of sites (`site`) and through
    a layer (`layer`), for cells of the time at least three, and in the mirror of the exchange of
    the time and the first axis (`exch`), for cells whose time is ahead of the first axis by at
    least three. -/
structure Mirrors (C : Multiset Cell → ℝ) (Λ : ℤ) (κ : ℕ) (ε : ℝ) : Prop where
  shift : ∀ (v : Cell) (w : Multiset Cell), C (w.map (· + v)) = C w
  perm : ∀ (σ : Equiv.Perm (Fin 4)) (w : Multiset Cell), C (w.map fun v ↦ v ∘ σ) = C w
  refl : ∀ w : Multiset Cell, C (w.map timeBack) = C w
  nonneg : 0 ≤ ε
  site : ∀ (w : Fin 4 → Multiset Cell) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
    (∀ i, ∀ v ∈ w i, (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ v 0) → (∀ i, |a i| ≤ 1) →
    -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map timeBack + w j)
  layer : ∀ (w : Fin 4 → Multiset Cell) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
    (∀ i, ∀ v ∈ w i, (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ v 0) → (∀ i, |a i| ≤ 1) →
    -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map (fun v ↦ timeBack v - oneTime) + w j)
  exch : ∀ (w : Fin 4 → Multiset Cell) (a : Fin 4 → ℝ), (∀ i, (w i).card ≤ κ) →
    (∀ i, ∀ v ∈ w i, (∀ ν, |v ν| ≤ Λ) ∧ 3 ≤ v 0 - v 1) → (∀ i, |a i| ≤ 1) →
    -ε ≤ ∑ i, ∑ j, a i * a j * C ((w i).map (fun v ↦ v ∘ Equiv.swap 0 1) + w j)

namespace Mirrors

variable {C : Multiset Cell → ℝ} {Λ : ℤ} {κ : ℕ} {ε : ℝ} (h : Mirrors C Λ κ ε)

include h

/-- The direction of the time. -/
theorem time : Direction C (Λ - 1) κ ε timeBack oneTime
    (Pi.evalAddMonoidHom (fun _ : Fin 4 ↦ ℤ) 0) where
  shift := h.shift
  refl := h.refl
  invol v := by
    funext ν
    by_cases hν : ν = 0
    · rw [hν, timeBack_zero, timeBack_zero]
      ring
    · rw [timeBack_ne _ hν, timeBack_ne _ hν]
  back v := by
    funext ν
    by_cases hν : ν = 0
    · rw [hν, timeBack_zero, Pi.sub_apply, timeBack_zero, Pi.add_apply, oneTime_zero]
      ring
    · rw [timeBack_ne _ hν, Pi.sub_apply, timeBack_ne _ hν, Pi.add_apply, oneTime_ne hν, add_zero,
        sub_zero]
  far {D v v'} hf := by
    obtain ⟨ν, hν⟩ := hf
    refine ⟨ν, hν.trans (le_of_eq ?_)⟩
    by_cases h0 : ν = 0
    · rw [h0, timeBack_zero, timeBack_zero, abs_sub_comm]
      congr 1
      ring
    · rw [timeBack_ne _ h0, timeBack_ne _ h0]
  near {r v} hv ν := by
    by_cases h0 : ν = 0
    · have h1 := abs_le.mp (hv 0)
      rw [h0, timeBack_zero, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    · rw [timeBack_ne _ h0]
      linarith [hv ν]
  step ν := by
    by_cases h0 : ν = 0
    · rw [h0, oneTime_zero, abs_one]
    · rw [oneTime_ne h0, abs_zero]
      exact zero_le_one
  height v := by
    change -v 0 - 1 ≤ timeBack v 0 ∧ timeBack v 0 ≤ -v 0
    rw [timeBack_zero]
    constructor <;> linarith
  along := by
    change 0 ≤ oneTime 0 ∧ oneTime 0 ≤ 2
    rw [oneTime_zero]
    constructor <;> norm_num
  apart {D v v'} hD := by
    have h1 : 2 * D ≤ |v 0 - v' 0| := hD
    refine ⟨0, ?_⟩
    linarith [abs_nonneg (v 0 - v' 0)]
  size {r v} hv := by
    change |v 0| ≤ 2 * r
    linarith [hv 0, abs_nonneg (v 0)]
  unit := ⟨oneTime, oneTime_zero, fun ν ↦ by
    by_cases h0 : ν = 0
    · rw [h0, oneTime_zero, abs_one]
    · rw [oneTime_ne h0, abs_zero]
      exact zero_le_one⟩
  nonneg := h.nonneg
  pos w a hc hA ha := h.site w a hc
    (fun i v hv ↦ ⟨fun ν ↦ ((hA i v hv).1 ν).trans (by linarith), (hA i v hv).2⟩) ha
  pos' w a hc hA ha := h.layer w a hc
    (fun i v hv ↦ ⟨fun ν ↦ ((hA i v hv).1 ν).trans (by linarith), (hA i v hv).2⟩) ha

/-- The direction of the exchange. -/
theorem diag : Direction C (Λ - 1) κ ε (fun v ↦ v ∘ Equiv.swap 0 1) oneDiag
    (Pi.evalAddMonoidHom (fun _ : Fin 4 ↦ ℤ) 0
      - Pi.evalAddMonoidHom (fun _ : Fin 4 ↦ ℤ) 1) where
  shift := h.shift
  refl := h.perm (Equiv.swap 0 1)
  invol v := by
    have hs : ∀ ν : Fin 4, Equiv.swap (0 : Fin 4) 1 (Equiv.swap 0 1 ν) = ν := by decide
    funext ν
    exact congrArg v (hs ν)
  back v := by
    have hs : ∀ ν : Fin 4, oneDiag (Equiv.swap (0 : Fin 4) 1 ν) = -oneDiag ν := by decide
    funext ν
    change v (Equiv.swap 0 1 ν) + oneDiag (Equiv.swap 0 1 ν) = v (Equiv.swap 0 1 ν) - oneDiag ν
    rw [hs, sub_eq_add_neg]
  far hf := hf.comp (Equiv.swap 0 1)
  near {r v} hv ν := by
    change |v (Equiv.swap 0 1 ν)| ≤ r + 1
    linarith [hv (Equiv.swap 0 1 ν)]
  step := by decide
  height v := by
    change -(v 0 - v 1) - 1 ≤ v 1 - v 0 ∧ v 1 - v 0 ≤ -(v 0 - v 1)
    constructor <;> linarith
  along := by
    change 0 ≤ oneDiag 0 - oneDiag 1 ∧ oneDiag 0 - oneDiag 1 ≤ 2
    decide
  apart {D v v'} hD := by
    have h1 : 2 * D ≤ |(v 0 - v 1) - (v' 0 - v' 1)| := hD
    by_cases h0 : D ≤ |v 0 - v' 0|
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      have h2 : |(v 0 - v 1) - (v' 0 - v' 1)| ≤ |v 0 - v' 0| + |v 1 - v' 1| := by
        have e : (v 0 - v 1) - (v' 0 - v' 1) = (v 0 - v' 0) - (v 1 - v' 1) := by ring
        rw [e]
        exact abs_sub _ _
      linarith [not_le.mp h0]
  size {r v} hv := by
    change |v 0 - v 1| ≤ 2 * r
    linarith [abs_sub (v 0) (v 1), hv 0, hv 1]
  unit := ⟨oneTime, by decide, by decide⟩
  nonneg := h.nonneg
  pos w a hc hA ha := h.exch w a hc
    (fun i v hv ↦ ⟨fun ν ↦ ((hA i v hv).1 ν).trans (by linarith), (hA i v hv).2⟩) ha
  pos' w a hc hA ha := by
    have hs : ∀ ν : Fin 4, oneTime (Equiv.swap (0 : Fin 4) 1 ν) = -oneDiag ν + oneTime ν := by
      decide
    have h1 := h.exch (fun i ↦ (w i).map (· + oneTime)) a
      (fun i ↦ by rw [Multiset.card_map]; exact hc i) (fun i v hv ↦ by
        obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp hv
        obtain ⟨h2, h3⟩ := hA i v' hv'
        have h3' : 3 ≤ v' 0 - v' 1 := h3
        have ht : ∀ ν : Fin 4, |oneTime ν| ≤ 1 := by decide
        refine ⟨fun ν ↦ (abs_add_le (v' ν) (oneTime ν)).trans (by linarith [h2 ν, ht ν]), ?_⟩
        have e0 : oneTime 0 = 1 := by decide
        have e1 : oneTime 1 = 0 := by decide
        rw [Pi.add_apply, Pi.add_apply, e0, e1]
        linarith) ha
    have e : ∀ x y : Multiset Cell,
        C ((x.map (· + oneTime)).map (fun v ↦ v ∘ Equiv.swap 0 1) + y.map (· + oneTime))
          = C (x.map (fun v ↦ v ∘ Equiv.swap 0 1 - oneDiag) + y) := fun x y ↦ by
      rw [← h.shift oneTime (x.map (fun v ↦ v ∘ Equiv.swap 0 1 - oneDiag) + y),
        Multiset.map_add, Multiset.map_map, Multiset.map_map]
      refine congrArg C (congrArg (· + _) (Multiset.map_congr rfl fun v _ ↦ funext fun ν ↦ ?_))
      change v (Equiv.swap 0 1 ν) + oneTime (Equiv.swap 0 1 ν)
        = v (Equiv.swap 0 1 ν) - oneDiag ν + oneTime ν
      rw [hs]
      ring
    simp only [e] at h1
    exact h1

/-- The four directions: the steps `e₀ - e₂`, `e₁ - e₂`, `e₂`, `e₃ - e₂`. -/
theorem dirA : ∃ (R : Cell → Cell) (π : Cell →+ ℤ), Direction C (Λ - 1) κ ε R stepA π ∧
    ∀ v, π v = v 0 - v 2 := by
  have e : oneDiag ∘ (Equiv.swap (1 : Fin 4) 2).symm = stepA := by decide
  have k := h.diag.pull h.perm (Equiv.swap 1 2)
  rw [e] at k
  exact ⟨_, _, k, fun v ↦ rfl⟩

theorem dirB : ∃ (R : Cell → Cell) (π : Cell →+ ℤ), Direction C (Λ - 1) κ ε R stepB π ∧
    ∀ v, π v = v 1 - v 2 := by
  have e : oneDiag ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2).symm = stepB := by decide
  have k := h.diag.pull h.perm (Equiv.swap 0 1 * Equiv.swap 1 2)
  rw [e] at k
  exact ⟨_, _, k, fun v ↦ rfl⟩

theorem dirC : ∃ (R : Cell → Cell) (π : Cell →+ ℤ), Direction C (Λ - 1) κ ε R stepC π ∧
    ∀ v, π v = v 2 := by
  have e : oneTime ∘ (Equiv.swap (0 : Fin 4) 2).symm = stepC := by decide
  have k := h.time.pull h.perm (Equiv.swap 0 2)
  rw [e] at k
  exact ⟨_, _, k, fun v ↦ rfl⟩

theorem dirD : ∃ (R : Cell → Cell) (π : Cell →+ ℤ), Direction C (Λ - 1) κ ε R stepD π ∧
    ∀ v, π v = v 3 - v 2 := by
  have e : oneDiag ∘ (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2).symm = stepD := by decide
  have k := h.diag.pull h.perm (Equiv.swap 0 3 * Equiv.swap 1 2)
  rw [e] at k
  exact ⟨_, _, k, fun v ↦ rfl⟩

end Mirrors

/-! ## 7. Along four lines to every near cell -/

section Lines

variable {f : Cell → ℝ} {c : ℝ}

lemma line_step {v s : Cell} {T : ℕ}
    (h : ∀ j : ℤ, |j| ≤ T → |f (v + j • s + s) - f (v + j • s)| ≤ c) {z : ℤ} (hz : |z| ≤ T) :
    |f (v + z • s) - f v| ≤ T * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 (by rw [abs_zero]; exact Int.natCast_nonneg T))
  have up : ∀ j : ℕ, j ≤ T → |f (v + (j : ℤ) • s) - f v| ≤ j * c := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_smul, add_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ j ih =>
      intro hj
      have h1 := h j (by rw [Nat.abs_cast]; exact_mod_cast (by omega : j ≤ T))
      have h2 := ih (by omega)
      have e : v + ((j + 1 : ℕ) : ℤ) • s = v + (j : ℤ) • s + s := by
        rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
      rw [e]
      have h3 := abs_sub_le (f (v + (j : ℤ) • s + s)) (f (v + (j : ℤ) • s)) (f v)
      push_cast
      linarith
  have down : ∀ j : ℕ, j ≤ T → |f (v + (-(j : ℤ)) • s) - f v| ≤ j * c := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, neg_zero, zero_smul, add_zero, sub_self, abs_zero, Nat.cast_zero,
        zero_mul]
    | succ j ih =>
      intro hj
      have h1 := h (-((j + 1 : ℕ) : ℤ)) (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast hj)
      have h2 := ih (by omega)
      have e : v + (-((j + 1 : ℕ) : ℤ)) • s + s = v + (-(j : ℤ)) • s := by
        have e1 : (-((j + 1 : ℕ) : ℤ)) • s + s = (-(j : ℤ)) • s := by
          have e2 : (-(j : ℤ)) = -((j + 1 : ℕ) : ℤ) + 1 := by
            push_cast
            ring
          rw [e2, add_smul, one_smul]
        rw [add_assoc, e1]
      rw [e, abs_sub_comm] at h1
      have h3 := abs_sub_le (f (v + (-((j + 1 : ℕ) : ℤ)) • s)) (f (v + (-(j : ℤ)) • s)) (f v)
      push_cast at h1 h3 ⊢
      linarith
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · have hj : j ≤ T := by
      rw [Nat.abs_cast] at hz
      exact_mod_cast hz
    exact (up j hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc)
  · have hj : j ≤ T := by
      rw [abs_neg, Nat.abs_cast] at hz
      exact_mod_cast hz
    exact (down j hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc)

lemma sum_of_steps (v₀ : Cell) (a b c' e : ℤ) :
    v₀ + a • stepA + b • stepB + c' • stepC + e • stepD = v₀ + ![a, b, -a - b + c' - e, e] := by
  refine funext (forall_four ?_ ?_ ?_ ?_)
  · change v₀ 0 + a * 1 + b * 0 + c' * 0 + e * 0 = v₀ 0 + a
    ring
  · change v₀ 1 + a * 0 + b * 1 + c' * 0 + e * 0 = v₀ 1 + b
    ring
  · change v₀ 2 + a * -1 + b * -1 + c' * 1 + e * -1 = v₀ 2 + (-a - b + c' - e)
    ring
  · change v₀ 3 + a * 0 + b * 0 + c' * 0 + e * 1 = v₀ 3 + e
    ring

/-- **ALONG FOUR LINES**: a function whose steps in the four directions are at most `c` on a cube
    changes by at most `7 t c` to every cell at a distance of at most `t`. -/
lemma along_four_lines {v₀ : Cell} {t : ℕ}
    (h : ∀ v : Cell, (∀ ν, |v ν - v₀ ν| ≤ 7 * t) → |f (v + stepA) - f v| ≤ c ∧
      |f (v + stepB) - f v| ≤ c ∧ |f (v + stepC) - f v| ≤ c ∧ |f (v + stepD) - f v| ≤ c)
    {u : Cell} (hu : ∀ ν, |u ν| ≤ t) : |f (v₀ + u) - f v₀| ≤ 7 * t * c := by
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have h0 := abs_le.mp (hu 0)
  have h1 := abs_le.mp (hu 1)
  have h2 := abs_le.mp (hu 2)
  have h3 := abs_le.mp (hu 3)
  have near : ∀ a b c' e : ℤ, |a| ≤ t → |b| ≤ t → |c'| ≤ 4 * t → |e| ≤ t →
      ∀ ν, |(v₀ + a • stepA + b • stepB + c' • stepC + e • stepD) ν - v₀ ν| ≤ 7 * t := by
    intro a b c' e ha hb hc he ν
    rw [sum_of_steps, Pi.add_apply, add_sub_cancel_left]
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have hc' := abs_le.mp hc
    have he' := abs_le.mp he
    revert ν
    refine forall_four ?_ ?_ ?_ ?_
    · change |a| ≤ 7 * t
      linarith
    · change |b| ≤ 7 * t
      linarith
    · change |-a - b + c' - e| ≤ 7 * t
      rw [abs_le]
      constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2, hc'.1, hc'.2, he'.1, he'.2]
    · change |e| ≤ 7 * t
      linarith
  have z0 : |(0 : ℤ)| ≤ t := by rwa [abs_zero]
  have z3 : |(0 : ℤ)| ≤ 4 * t := by rw [abs_zero]; linarith
  have s1 := line_step (f := f) (c := c) (v := v₀) (s := stepA) (T := t) (z := u 0) (fun j hj ↦ by
    have k := near j 0 0 0 hj z0 z3 z0
    simp only [zero_smul, add_zero] at k
    exact (h _ k).1) (hu 0)
  have s2 := line_step (f := f) (c := c) (v := v₀ + u 0 • stepA) (s := stepB) (T := t) (z := u 1)
    (fun j hj ↦ by
      have k := near (u 0) j 0 0 (hu 0) hj z3 z0
      simp only [zero_smul, add_zero] at k
      exact (h _ k).2.1) (hu 1)
  have hw : |u 0 + u 1 + u 2 + u 3| ≤ ((4 * t : ℕ) : ℤ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have s3 := line_step (f := f) (c := c) (v := v₀ + u 0 • stepA + u 1 • stepB) (s := stepC)
    (T := 4 * t) (z := u 0 + u 1 + u 2 + u 3) (fun j hj ↦ by
      have k := near (u 0) (u 1) j 0 (hu 0) (hu 1) (by exact_mod_cast hj) z0
      simp only [zero_smul, add_zero] at k
      exact (h _ k).2.2.1) hw
  have s4 := line_step (f := f) (c := c)
    (v := v₀ + u 0 • stepA + u 1 • stepB + (u 0 + u 1 + u 2 + u 3) • stepC) (s := stepD) (T := t)
    (z := u 3) (fun j hj ↦ by
      have k := near (u 0) (u 1) (u 0 + u 1 + u 2 + u 3) j (hu 0) (hu 1) (by exact_mod_cast hw) hj
      exact (h _ k).2.2.2) (hu 3)
  have e : v₀ + u 0 • stepA + u 1 • stepB + (u 0 + u 1 + u 2 + u 3) • stepC + u 3 • stepD
      = v₀ + u := by
    rw [sum_of_steps]
    refine congrArg (v₀ + ·) (funext (forall_four rfl rfl ?_ rfl))
    change -u 0 - u 1 + (u 0 + u 1 + u 2 + u 3) - u 3 = u 2
    ring
  rw [e] at s4
  push_cast at s3
  have t1 := abs_sub_le (f (v₀ + u)) (f (v₀ + u 0 • stepA + u 1 • stepB
    + (u 0 + u 1 + u 2 + u 3) • stepC)) (f v₀)
  have t2 := abs_sub_le (f (v₀ + u 0 • stepA + u 1 • stepB + (u 0 + u 1 + u 2 + u 3) • stepC))
    (f (v₀ + u 0 • stepA + u 1 • stepB)) (f v₀)
  have t3 := abs_sub_le (f (v₀ + u 0 • stepA + u 1 • stepB)) (f (v₀ + u 0 • stepA)) (f v₀)
  linarith

end Lines

/-! ## 8. Configurations with gaps in the four directions -/

/-- **THE GAPS** of a configuration in the four directions: the heights of its points along `e₂`,
    `e₀ - e₂`, `e₁ - e₂` and `e₃ - e₂` are pairwise apart by at least `q`. -/
def Gap {ι : Type*} (q : ℤ) (n : ι → Cell) : Prop :=
  ∀ i j, i ≠ j → q ≤ |(n i 0 - n i 2) - (n j 0 - n j 2)| ∧
    q ≤ |(n i 1 - n i 2) - (n j 1 - n j 2)| ∧ q ≤ |n i 2 - n j 2| ∧
      q ≤ |(n i 3 - n i 2) - (n j 3 - n j 2)|

lemma abs_near {q r x y : ℤ} (hx : q ≤ |x|) (hxy : |y - x| ≤ r) : q - r ≤ |y| := by
  have h1 := abs_sub_abs_le_abs_sub x y
  rw [abs_sub_comm] at h1
  linarith

lemma Gap.near {ι : Type*} {q : ℤ} {n m : ι → Cell} (h : Gap q n) {r : ℤ}
    (hm : ∀ i ν, |m i ν - n i ν| ≤ r) : Gap (q - 4 * r) m := by
  intro i j hij
  obtain ⟨h1, h2, h3, h4⟩ := h i j hij
  have k := fun i ν ↦ abs_le.mp (hm i ν)
  refine ⟨abs_near h1 ?_, abs_near h2 ?_, abs_near h3 ?_, abs_near h4 ?_⟩ <;> rw [abs_le]
  · constructor <;> linarith [(k i 0).1, (k i 0).2, (k i 2).1, (k i 2).2, (k j 0).1, (k j 0).2,
      (k j 2).1, (k j 2).2]
  · constructor <;> linarith [(k i 1).1, (k i 1).2, (k i 2).1, (k i 2).2, (k j 1).1, (k j 1).2,
      (k j 2).1, (k j 2).2]
  · have hr : 0 ≤ r := (abs_nonneg _).trans (hm i 0)
    constructor <;> linarith [(k i 2).1, (k i 2).2, (k j 2).1, (k j 2).2]
  · constructor <;> linarith [(k i 3).1, (k i 3).2, (k i 2).1, (k i 2).2, (k j 3).1, (k j 3).2,
      (k j 2).1, (k j 2).2]

lemma Gap.far {ι : Type*} {q D : ℤ} {n : ι → Cell} (h : Gap q n) (hD : D ≤ q) (i j : ι)
    (hij : i ≠ j) : Far D (n i) (n j) := ⟨2, hD.trans (h i j hij).2.2.1⟩

/-- **A COMMON MODULUS FROM THE THREE MIRRORS**: if the points of `n'` are within `t` of those of
    `n` along every axis and the heights of the points of `n` in the four directions are pairwise
    apart by `4 M + 32 t + 20`, the correlators differ by at most the number of the points times
    `7 t` times twice the bound of one step of a cluster. -/
theorem Mirrors.move {C : Multiset Cell → ℝ} {Λ : ℤ} {κ : ℕ} {ε : ℝ} (h : Mirrors C Λ κ ε)
    {M : ℕ} (hM : 0 < M) {B : ℝ}
    (hB : ∀ w : Multiset Cell, w.card ≤ 2 * κ → Apart M w → (∀ v ∈ w, ∀ ν, |v ν| ≤ Λ) →
      |C w| ≤ B)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ κ) {n n' : ι → Cell} {t : ℕ}
    (hnn : ∀ i ν, |n' i ν - n i ν| ≤ t) {r : ℤ} (hin : ∀ i ν, |n i ν| ≤ r)
    (hgap : Gap (4 * M + 32 * t + 20) n) (hΛ : 3 * (r + 7 * t + 1) + 10 * M + 20 ≤ Λ) :
    |C (cfg n') - C (cfg n)|
      ≤ Fintype.card ι * (7 * t * (2 * (4 * B / M + ε * (M + 1) / 4))) := by
  classical
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hB' : ∀ w : Multiset Cell, w.card ≤ 2 * κ → Apart M w →
      (∀ v ∈ w, ∀ ν, |v ν| ≤ Λ - 1) → |C w| ≤ B := fun w h1 h2 h3 ↦
    hB w h1 h2 fun v hv ν ↦ (h3 v hv ν).trans (by linarith)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 * (4 * B / M + ε * (M + 1) / 4) := ⟨_, rfl⟩
  rw [← hτ]
  -- one step of one point near `n`
  have one : ∀ {R : Cell → Cell} {s : Cell} {π : Cell →+ ℤ}, Direction C (Λ - 1) κ ε R s π →
      (∀ {q : ℤ} {m : ι → Cell}, Gap q m → ∀ i j, j ≠ i → q ≤ |π (m j) - π (m i)|) →
      ∀ (m : ι → Cell), (∀ j ν, |m j ν - n j ν| ≤ 7 * t) → ∀ i,
        |C (cfg (Function.update m i (m i + s))) - C (cfg m)| ≤ τ := by
    intro R s π hd hπ m hm i
    have hm' : ∀ j ν, |Function.update m i (m i + s) j ν - n j ν| ≤ 7 * t + 1 := fun j ν ↦ by
      by_cases e : j = i
      · rw [e, Function.update_self, Pi.add_apply, add_sub_right_comm]
        exact (abs_add_le _ _).trans (add_le_add (hm i ν) (hd.step ν))
      · rw [Function.update_of_ne e]
        linarith [hm j ν]
    have g1 := hgap.near fun j ν ↦ (hm j ν).trans (by linarith : 7 * (t : ℤ) ≤ 7 * t + 1)
    have g2 := hgap.near hm'
    have hr : ∀ {p : ι → Cell}, (∀ j ν, |p j ν - n j ν| ≤ 7 * t + 1) →
        ∀ j ν, |p j ν| ≤ r + 7 * t + 1 := fun {p} hp j ν ↦ by
      have h1 := abs_add_le (p j ν - n j ν) (n j ν)
      rw [sub_add_cancel] at h1
      linarith [hp j ν, hin j ν]
    rw [hτ]
    exact hd.move_one hM hB' hι i (g1.far (by linarith)) (g2.far (by linarith))
      (hr fun j ν ↦ (hm j ν).trans (by linarith)) (hr hm') (by linarith)
      fun j hj ↦ le_trans (by linarith) (hπ g1 i j hj)
  obtain ⟨RA, πA, hA, eA⟩ := h.dirA
  obtain ⟨RB, πB, hB1, eB⟩ := h.dirB
  obtain ⟨RC, πC, hC1, eC⟩ := h.dirC
  obtain ⟨RD, πD, hD1, eD⟩ := h.dirD
  have claim : ∀ T : Finset ι,
      |C (cfg (T.piecewise n' n)) - C (cfg n)| ≤ T.card * (7 * t * τ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    | insert i T hi ih =>
      have hT : ∀ j ν, |T.piecewise n' n j ν - n j ν| ≤ t := fun j ν ↦ by
        by_cases e : j ∈ T
        · rw [Finset.piecewise_eq_of_mem _ _ _ e]
          exact hnn j ν
        · rw [Finset.piecewise_eq_of_notMem _ _ _ e, sub_self, abs_zero]
          exact ht
      have hTi : T.piecewise n' n i = n i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have key := along_four_lines (f := fun v ↦ C (cfg (Function.update (T.piecewise n' n) i v)))
        (c := τ) (v₀ := n i) (t := t) (fun v hv ↦ by
          have hm : ∀ j ν, |Function.update (T.piecewise n' n) i v j ν - n j ν| ≤ 7 * t :=
            fun j ν ↦ by
              by_cases e : j = i
              · rw [e, Function.update_self]
                exact hv ν
              · rw [Function.update_of_ne e]
                linarith [hT j ν]
          have up : ∀ s : Cell, Function.update (Function.update (T.piecewise n' n) i v) i
              (Function.update (T.piecewise n' n) i v i + s)
                = Function.update (T.piecewise n' n) i (v + s) := fun s ↦ by
            rw [Function.update_self, Function.update_idem]
          have k1 := one hA (fun hg i j hj ↦ by
            rw [eA, eA]
            exact (hg j i hj).1) _ hm i
          have k2 := one hB1 (fun hg i j hj ↦ by
            rw [eB, eB]
            exact (hg j i hj).2.1) _ hm i
          have k3 := one hC1 (fun hg i j hj ↦ by
            rw [eC, eC]
            exact (hg j i hj).2.2.1) _ hm i
          have k4 := one hD1 (fun hg i j hj ↦ by
            rw [eD, eD]
            exact (hg j i hj).2.2.2) _ hm i
          rw [up] at k1 k2 k3 k4
          exact ⟨k1, k2, k3, k4⟩) (u := n' i - n i) (hnn i)
      have e1 : Function.update (T.piecewise n' n) i (n i + (n' i - n i))
          = (insert i T).piecewise n' n := by
        rw [add_sub_cancel, Finset.piecewise_insert]
      have e2 : Function.update (T.piecewise n' n) i (n i) = T.piecewise n' n := by
        rw [← hTi, Function.update_eq_self]
      simp only [e1, e2] at key
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      have h3 := abs_sub_le (C (cfg ((insert i T).piecewise n' n))) (C (cfg (T.piecewise n' n)))
        (C (cfg n))
      linarith
  have h1 := claim Finset.univ
  rwa [Finset.piecewise_univ, Finset.card_univ] at h1

end

end Aperanton.MovesOfThePointsOfACorrelatorFromTheMirrorsOfFourDirections4D
