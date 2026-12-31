/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeGaugeModel4D

/-!
# The largest plaquettes of all levels of a chain, from inequalities of single steps

Namespace `Aperanton.LargestPlaquettesOfAllLevelsOfAChainFromOneStepInequalities4D`.

## What it binds

Six sequences of real numbers `≥ 0` over the levels `n` of a chain with `J` steps, the level `0` the
coarsest, and numbers `L`, `C`, `c`, `p`, collected in the structure `Ladder`. In the use of the
module `f n` is the largest plaquette of the level `n`, `g n` the root of its action, `e n` at most
`L² f n` and at most `g n`, `u n` and `k n` the largest value and the square norm of the forces of
the noises of the step from the level `n`, and `r (n + 1)` what this step adds to the forces of the
next level. The fields of the structure are the inequalities of one step, each one asked only where
`e (n + 1) ≤ c`:

    k (n+1) ≤ k n / L + r (n+1) ,          u (n+1) ≤ u n / L³ + r (n+1) ,
    r (n+1) ≤ (C / L) (e (n+1) + u n) k n ,
    f n ≤ L² f (n+1) (1 + C e (n+1)) + 8 u n ,    g n ≤ g (n+1) (1 + C e (n+1)) + C k n ,

with `k n ≤ p` below the last level and `g J ≤ p`, and one inequality for the last level: seen from
any level `n = J - (N + 1)` with calm levels below it,

    L ^ (2 (N+1)) f J ≤ C ( p + k n + Σ_(m ≤ N) L ^ (2 (m+1)) r (n+m+1) ) .

## What it holds

ALL LEVELS (`Ladder.plaquettes_le`): if `L ≥ 2`, `C ≥ 1`, `400000 C⁴ p ≤ 1` and `30000 C³ p ≤ c`,
then

    g n ≤ 10 C p   for n ≤ J ,        L ^ (2 n) f n ≤ 12000 C³ p (1 + p L)   for 1 ≤ n ≤ J .

No number depends on `J`, and the smallness asked of `p` does not depend on `L`. On the way:
products of factors near one along a chain (`growth`, `growth_back`) and one window of levels whose
calmness has a small sum (`window`, `Ladder.of_calm`).

## From which hypotheses, and what supplies each

The inequalities of the structure. `PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D` proves all
of them for the least chains of framed block steps over Wilson's action, with `C = 10 ^ 18`, `c = 10
^ (-9)` and `p` eight times the root of the least value.

## The names that this module holds

`geom_le`; `growth`; `growth_back`; `window_algebra`; `window`; `Ladder`; `Ladder.of_calm`;
`Ladder.plaquettes_le`.

## The domain of the statement

Real sequences, every number `J` of steps, every real `L ≥ 2`.

## The proof

A window of levels below the level `n` is taken as long as the sum of the numbers `e` in it is at
most `1 / (8 C)`. In a window all factors multiply to at most two. The square norm `k` falls like `L
^ (-m)`, what the steps add is a product of it with `e + u`, and the largest value of an inherited
force falls like `L ^ (-3 m)`; so in units of `L ^ (-2 m)` the inherited part is a geometric series
and what is added is of the second order. The inequality of the last level then bounds `L ^ (2
(N+1)) f J`, and the inequality for `f` carries the bound up to every level of the window. With it
`e` at the level `m` below the top of the window is at most `L ^ (-2 (m-1))` times a small number,
so the sum of the window stays below its limit, and the window can be made longer by one level.
After `J` levels it is the whole chain.

## The constants at the values the hypotheses force

AGAINST THE QUANTITY IT STANDS BESIDE: a plaquette of the level zero of the size `p` is the product
of `L ^ (2 n)` plaquettes of the level `n`, so `p / L ^ (2 n)` is the least order of the largest of
them. The statement has this order up to the factor `1 + p L`, which is at most two for `p ≤ 1 / L`.

## The row

A chain of steps whose bound falls by a factor `ε < 1/2` for a small field at every step gives `ε ^
n` only. Here the rate is `L ^ (-2)` for each step, because the coarse levels act on the finest one
through layers that are read together, not step by step.

## The controls

All sequences zero: every inequality holds. The forged claim puts zero in the place of `12000`: for
`J = 1`, `f 1 = p / L²` and all other sequences zero the inequalities hold and `f 1` is not zero. It
is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
sum over the levels of a least chain, for the second hypothesis of the end theorem of SU(2) (root
2935).
-/

set_option autoImplicit false

namespace Aperanton.LargestPlaquettesOfAllLevelsOfAChainFromOneStepInequalities4D

noncomputable section

open Finset

/-! ## Section 1. Sums of geometric series, and growth by factors with a small sum -/

theorem geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) (n : ℕ) : ∑ i ∈ range n, q ^ i ≤ 2 := by
  induction n with
  | zero =>
    rw [range_zero, sum_empty]
    norm_num
  | succ n ih =>
    rw [sum_range_succ', pow_zero]
    have e : ∑ i ∈ range n, q ^ (i + 1) = q * ∑ i ∈ range n, q ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ pow_succ' q i
    have h2 : 0 ≤ ∑ i ∈ range n, q ^ i := sum_nonneg fun i _ ↦ pow_nonneg h0 i
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    rw [e]
    linarith

/-- **GROWTH BY FACTORS WITH A SMALL SUM**: numbers that grow from one place to the next by the
    factor `1 + x` and the summand `b` stay below twice the first number and all summands, if the
    sum of all `x` is at most `1 / 2`. -/
theorem growth {a x b : ℕ → ℝ} {n : ℕ} (ha : ∀ i ≤ n, 0 ≤ a i) (hx : ∀ i < n, 0 ≤ x i)
    (hb : ∀ i < n, 0 ≤ b i) (h : ∀ i < n, a (i + 1) ≤ a i * (1 + x i) + b i)
    (hs : ∑ i ∈ range n, x i ≤ 1 / 2) : a n ≤ 2 * (a 0 + ∑ i ∈ range n, b i) := by
  have key : ∀ m ≤ n, a m * (1 - ∑ i ∈ range m, x i) ≤ a 0 + ∑ i ∈ range m, b i := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [range_zero, sum_empty, sum_empty, sub_zero, mul_one, add_zero]
    | succ m ih =>
      intro hm
      have hm' : m < n := hm
      have h1 := ih hm'.le
      have h2 := h m hm'
      have h3 := hx m hm'
      have h4 := hb m hm'
      have h5 := ha m hm'.le
      have h6 : 0 ≤ ∑ i ∈ range m, x i :=
        sum_nonneg fun i hi ↦ hx i ((mem_range.mp hi).trans hm')
      have h7 : ∑ i ∈ range m, x i + x m ≤ 1 / 2 := by
        rw [← sum_range_succ]
        exact (sum_le_sum_of_subset_of_nonneg (range_mono hm)
          fun i hi _ ↦ hx i (mem_range.mp hi)).trans hs
      rw [sum_range_succ, sum_range_succ]
      set s := ∑ i ∈ range m, x i
      have h8 : a (m + 1) * (1 - (s + x m)) ≤ (a m * (1 + x m) + b m) * (1 - (s + x m)) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have h9 : 0 ≤ a m * (x m * (s + x m)) :=
        mul_nonneg h5 (mul_nonneg h3 (add_nonneg h6 h3))
      have h10 : 0 ≤ b m * (s + x m) := mul_nonneg h4 (add_nonneg h6 h3)
      have e : (a m * (1 + x m) + b m) * (1 - (s + x m)) =
          a m * (1 - s) - a m * (x m * (s + x m)) + (b m - b m * (s + x m)) := by ring
      linarith
  have h1 := key n le_rfl
  have h2 := ha n le_rfl
  have h3 : a n * (1 / 2) ≤ a n * (1 - ∑ i ∈ range n, x i) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  linarith

/-- The same, read from the last place back. -/
theorem growth_back {a x b : ℕ → ℝ} {n : ℕ} (ha : ∀ i ≤ n, 0 ≤ a i) (hx : ∀ i < n, 0 ≤ x i)
    (hb : ∀ i < n, 0 ≤ b i) (h : ∀ i < n, a i ≤ a (i + 1) * (1 + x i) + b i)
    (hs : ∑ i ∈ range n, x i ≤ 1 / 2) {m : ℕ} (hm : m ≤ n) :
    a m ≤ 2 * (a n + ∑ i ∈ range n, b i) := by
  have hle : ∀ c : ℕ → ℝ, (∀ i < n, 0 ≤ c i) →
      ∑ i ∈ range (n - m), c (n - 1 - i) ≤ ∑ i ∈ range n, c i := by
    intro c hc
    rw [← sum_range_reflect c n]
    refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n m)) fun i hi _ ↦ hc _ ?_
    have := mem_range.mp hi
    omega
  have key : a (n - (n - m)) ≤ 2 * (a (n - 0) + ∑ i ∈ range (n - m), b (n - 1 - i)) :=
    growth (a := fun i ↦ a (n - i)) (x := fun i ↦ x (n - 1 - i)) (b := fun i ↦ b (n - 1 - i))
      (n := n - m) (fun i _ ↦ ha _ (Nat.sub_le _ _)) (fun i hi ↦ hx _ (by omega))
      (fun i hi ↦ hb _ (by omega))
      (fun i hi ↦ by
        have e1 : n - (i + 1) = n - 1 - i := by omega
        have e2 : n - i = n - 1 - i + 1 := by omega
        have k := h (n - 1 - i) (by omega)
        rw [← e2, ← e1] at k
        change a (n - (i + 1)) ≤ a (n - i) * (1 + x (n - 1 - i)) + b (n - 1 - i)
        rw [← e1]
        exact k)
      ((hle x hx).trans hs)
  have e3 : n - (n - m) = m := by omega
  rw [e3, Nat.sub_zero] at key
  have := hle b hb
  linarith

/-! ## Section 2. One window of levels -/

/-- The last numbers of a window. -/
theorem window_algebra {C L p T Φ Z F : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 288 * C ^ 2 * p ≤ 1) (hF : F ≤ C * (2 * p + T)) (hΦ : Φ ≤ 2 * (F + 8 * Z))
    (hZ : Z ≤ 2 * (p + T)) (hT0 : 0 ≤ T)
    (hT : T ≤ 11 * C ^ 2 * L * p ^ 2 + 4 * C * p * (Φ + Z)) :
    Φ ≤ 12000 * C ^ 3 * p * (1 + p * L) := by
  have hCp : p ≤ C * p := le_mul_of_one_le_left hp0 hC
  have hCT : T ≤ C * T := le_mul_of_one_le_left hT0 hC
  have h1 : Φ ≤ 36 * (C * p) + 34 * (C * T) := by linarith
  have h2 : Φ + Z ≤ 38 * (C * p) + 36 * (C * T) := by linarith
  have h3 : 4 * C * p * (Φ + Z) ≤ 4 * C * p * (38 * (C * p) + 36 * (C * T)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 144 * C ^ 2 * p * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right (by linarith) hT0
  have h5 : T ≤ 22 * C ^ 2 * L * p ^ 2 + 304 * C ^ 2 * p ^ 2 := by linarith
  have h6 : C * T ≤ C * (22 * C ^ 2 * L * p ^ 2 + 304 * C ^ 2 * p ^ 2) :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have h7 : C * p ≤ C ^ 3 * p := by
    have := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ C * p)
    linarith
  have h8 : C ^ 3 * p ^ 2 ≤ C ^ 3 * p := by
    have := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ C ^ 3 * p)
    linarith
  have h9 : 0 ≤ C ^ 3 * L * p ^ 2 := by positivity
  have h10 : 0 ≤ C ^ 3 * p := by positivity
  linarith

/-- **ONE WINDOW OF LEVELS.** The numbers of a window of `N` steps, read from its top and scaled:
    `F` the largest plaquettes, `z` and `K` the largest value and the square norm of the forces of
    the noises, `R` what is added to the forces at a step, `E` the calmness. -/
theorem window {N : ℕ} {L C p : ℝ} (hL : 2 ≤ L) (hC : 1 ≤ C) (hp0 : 0 ≤ p)
    (hp : 288 * C ^ 2 * p ≤ 1) {F z K E R : ℕ → ℝ} (hF0 : ∀ m, 0 ≤ F m) (hz0 : ∀ m, 0 ≤ z m)
    (hK0 : ∀ m, 0 ≤ K m) (hE0 : ∀ m, 0 ≤ E m) (hR0 : ∀ m, 0 ≤ R m)
    (hE1 : E 1 ≤ 10 * C * p) (hE : C * ∑ m ∈ range (N + 1), E (m + 1) ≤ 1 / 8)
    (K0 : K 0 ≤ p) (z0 : z 0 ≤ p)
    (hK : ∀ m < N + 1, K (m + 1) ≤ K m * (1 + C * (E (m + 1) + (1 / L) ^ m * K m)))
    (hz : ∀ m < N + 1, z (m + 1) ≤ 1 / L * z m + R (m + 1))
    (hR1 : R 1 ≤ C * (L * E 1 + L * z 0) * K 0)
    (hR2 : ∀ m < N, R (m + 2) ≤ C * ((1 / L) ^ m * (F (m + 2) + z (m + 1))) * K (m + 1))
    (hF : ∀ m < N + 1, F m ≤ F (m + 1) * (1 + C * E (m + 1)) + 8 * z m)
    (hlast : F (N + 1) ≤ C * (2 * p + ∑ m ∈ range (N + 1), R (m + 1))) :
    (∀ m ≤ N + 1, K m ≤ 2 * p) ∧
      ∀ m ≤ N + 1, F m ≤ 12000 * C ^ 3 * p * (1 + p * L) := by
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 ≤ 1 / L := by positivity
  have hq1 : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hCp : p ≤ C ^ 2 * p := le_mul_of_one_le_left hp0 hC2
  have hCC : C * p ≤ C ^ 2 * p := by
    have := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ C * p)
    linarith
  have hp1 : p ≤ 1 := by linarith
  have hsub : ∀ m ≤ N + 1, ∑ i ∈ range m, E (i + 1) ≤ ∑ i ∈ range (N + 1), E (i + 1) :=
    fun m hm ↦ sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i _ _ ↦ hE0 _
  -- the square norms of the forces
  have hKb : ∀ m ≤ N + 1, K m ≤ 2 * p := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have h1 : ∑ i ∈ range m, C * (E (i + 1) + (1 / L) ^ i * K i) ≤ 1 / 2 := by
        calc ∑ i ∈ range m, C * (E (i + 1) + (1 / L) ^ i * K i) ≤
              ∑ i ∈ range m, (C * E (i + 1) + C * (2 * p) * (1 / L) ^ i) :=
              sum_le_sum fun i hi ↦ by
                have hi' := mem_range.mp hi
                have k1 := mul_le_mul_of_nonneg_left (ih i hi' (hi'.le.trans hm))
                  (mul_nonneg hC0 (pow_nonneg hq0 i))
                linarith
          _ = C * ∑ i ∈ range m, E (i + 1) + C * (2 * p) * ∑ i ∈ range m, (1 / L) ^ i := by
              rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          _ ≤ 1 / 8 + C * (2 * p) * 2 := add_le_add
              ((mul_le_mul_of_nonneg_left (hsub m hm) hC0).trans hE)
              (mul_le_mul_of_nonneg_left (geom_le hq0 hq1 m) (by positivity))
          _ ≤ 1 / 2 := by linarith
      have h2 := growth (a := K) (x := fun i ↦ C * (E (i + 1) + (1 / L) ^ i * K i))
        (b := fun _ ↦ 0) (n := m) (fun i _ ↦ hK0 i)
        (fun i _ ↦ mul_nonneg hC0 (add_nonneg (hE0 _) (mul_nonneg (pow_nonneg hq0 i) (hK0 i))))
        (fun _ _ ↦ le_rfl) (fun i hi ↦ by
          rw [add_zero]
          exact hK i (hi.trans_le hm)) h1
      rw [sum_const_zero, add_zero] at h2
      linarith
  refine ⟨hKb, ?_⟩
  -- the sums over the window
  set T : ℝ := ∑ m ∈ range (N + 1), R (m + 1) with hT
  set Z : ℝ := ∑ m ∈ range (N + 1), z m with hZ
  have hT0 : 0 ≤ T := sum_nonneg fun m _ ↦ hR0 _
  have hzZ : ∀ m ≤ N, z m ≤ Z := fun m hm ↦
    single_le_sum (f := z) (fun i _ ↦ hz0 i) (mem_range.mpr (by omega))
  have hZb : Z ≤ 2 * (p + T) := by
    have k1 : Z = ∑ m ∈ range N, z (m + 1) + z 0 := sum_range_succ' z N
    have k2 : ∑ m ∈ range N, z (m + 1) ≤ ∑ m ∈ range N, (1 / L * z m + R (m + 1)) :=
      sum_le_sum fun m hm ↦ hz m ((mem_range.mp hm).trans (Nat.lt_succ_self N))
    rw [sum_add_distrib, ← mul_sum] at k2
    have k3 : ∑ m ∈ range N, z m ≤ Z :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun i _ _ ↦ hz0 i
    have k4 : ∑ m ∈ range N, R (m + 1) ≤ T :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun i _ _ ↦ hR0 _
    have k5 : 0 ≤ ∑ m ∈ range N, z m := sum_nonneg fun i _ ↦ hz0 i
    have k6 := mul_le_mul hq1 k3 k5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  -- the largest plaquettes from the one of the last level
  set Φ : ℝ := 2 * (F (N + 1) + 8 * Z) with hΦ
  have hx : ∑ i ∈ range (N + 1), C * E (i + 1) ≤ 1 / 2 := by
    rw [← mul_sum]
    linarith
  have hFb : ∀ m ≤ N + 1, F m ≤ Φ := by
    intro m hm
    have k : F m ≤ 2 * (F (N + 1) + ∑ i ∈ range (N + 1), 8 * z i) :=
      growth_back (a := F) (x := fun i ↦ C * E (i + 1)) (b := fun i ↦ 8 * z i)
        (n := N + 1) (fun i _ ↦ hF0 i) (fun i _ ↦ mul_nonneg hC0 (hE0 _))
        (fun i _ ↦ mul_nonneg (by norm_num) (hz0 i)) hF hx hm
    rw [← mul_sum] at k
    exact k
  have hΦ0 : 0 ≤ Φ := (hF0 0).trans (hFb 0 (Nat.zero_le _))
  have hZ0 : 0 ≤ Z := sum_nonneg fun i _ ↦ hz0 i
  -- the sum of what is added to the forces
  have hTb : T ≤ 11 * C ^ 2 * L * p ^ 2 + 4 * C * p * (Φ + Z) := by
    have k1 : T = ∑ m ∈ range N, R (m + 2) + R 1 := sum_range_succ' (fun m ↦ R (m + 1)) N
    have k2 : R 1 ≤ 11 * C ^ 2 * L * p ^ 2 := by
      have t1 : L * E 1 + L * z 0 ≤ L * (11 * (C * p)) := by
        have s1 := mul_le_mul_of_nonneg_left hE1 hL0.le
        have s2 := mul_le_mul_of_nonneg_left (z0.trans (le_mul_of_one_le_left hp0 hC)) hL0.le
        linarith
      calc R 1 ≤ C * (L * E 1 + L * z 0) * K 0 := hR1
        _ ≤ C * (L * (11 * (C * p))) * p :=
            mul_le_mul (mul_le_mul_of_nonneg_left t1 hC0) K0 (hK0 0) (by positivity)
        _ = 11 * C ^ 2 * L * p ^ 2 := by ring
    have k3 : ∑ m ∈ range N, R (m + 2) ≤ ∑ m ∈ range N, 2 * C * p * (Φ + Z) * (1 / L) ^ m := by
      refine sum_le_sum fun m hm ↦ ?_
      have hm' := mem_range.mp hm
      have t1 : F (m + 2) + z (m + 1) ≤ Φ + Z := add_le_add (hFb _ (by omega)) (hzZ _ hm')
      have t2 := pow_nonneg hq0 m
      calc R (m + 2) ≤ C * ((1 / L) ^ m * (F (m + 2) + z (m + 1))) * K (m + 1) := hR2 m hm'
        _ ≤ C * ((1 / L) ^ m * (Φ + Z)) * (2 * p) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 t2) hC0)
              (hKb _ (by omega)) (hK0 _) (by positivity)
        _ = 2 * C * p * (Φ + Z) * (1 / L) ^ m := by ring
    rw [← mul_sum] at k3
    have k4 : 2 * C * p * (Φ + Z) * ∑ m ∈ range N, (1 / L) ^ m ≤ 2 * C * p * (Φ + Z) * 2 :=
      mul_le_mul_of_nonneg_left (geom_le hq0 hq1 N) (by positivity)
    linarith
  have hfin := window_algebra hC hL0.le hp0 hp1 hp hlast le_rfl hZb hT0 hTb
  exact fun m hm ↦ (hFb m hm).trans hfin

/-! ## Section 3. All levels of a chain -/

/-- **THE NUMBERS OF A CHAIN OF BLOCK STEPS.** The levels are counted from the coarse field
    downward, the level `J` is the finest one. `f` and `g` are the largest value and the square norm
    of the plaquettes, `u` and `k` those of the forces of the noises, `r` what is added to the
    forces at a step, `e` the calmness of a level: the inequalities of a step need it small. -/
structure Ladder (J : ℕ) (L C c p : ℝ) (f g e u k r : ℕ → ℝ) : Prop where
  f_nonneg : ∀ n, 0 ≤ f n
  g_nonneg : ∀ n, 0 ≤ g n
  e_nonneg : ∀ n, 0 ≤ e n
  u_nonneg : ∀ n, 0 ≤ u n
  k_nonneg : ∀ n, 0 ≤ k n
  r_nonneg : ∀ n, 0 ≤ r n
  e_le_f : ∀ n, e n ≤ L ^ 2 * f n
  e_le_g : ∀ n, e n ≤ g n
  u_le_k : ∀ n, u n ≤ k n
  noises : ∀ n < J, k n ≤ p
  last : g J ≤ p
  step_k : ∀ n < J, e (n + 1) ≤ c → k (n + 1) ≤ 1 / L * k n + r (n + 1)
  step_u : ∀ n < J, e (n + 1) ≤ c → u (n + 1) ≤ 1 / L ^ 3 * u n + r (n + 1)
  step_r : ∀ n < J, e (n + 1) ≤ c → r (n + 1) ≤ C / L * (e (n + 1) + u n) * k n
  step_f : ∀ n < J, e (n + 1) ≤ c → f n ≤ L ^ 2 * f (n + 1) * (1 + C * e (n + 1)) + 8 * u n
  step_g : ∀ n < J, e (n + 1) ≤ c → g n ≤ g (n + 1) * (1 + C * e (n + 1)) + C * k n
  layers : ∀ n N, n + (N + 1) = J → (∀ m < N + 1, e (n + (m + 1)) ≤ c) →
    L ^ (2 * (N + 1)) * f J ≤
      C * (p + k n + ∑ m ∈ range (N + 1), L ^ (2 * (m + 1)) * r (n + (m + 1)))

variable {J : ℕ} {L C c p : ℝ} {f g e u k r : ℕ → ℝ}

/-- The window of a chain whose top is the level `n`, if its levels are calm. -/
theorem Ladder.of_calm (h : Ladder J L C c p f g e u k r) (hL : 2 ≤ L) (hC : 1 ≤ C) (hp0 : 0 ≤ p)
    (hp : 288 * C ^ 2 * p ≤ 1) {n N : ℕ} (hn : n + (N + 1) = J)
    (hc : ∀ m < N + 1, e (n + (m + 1)) ≤ c) (hE1 : e (n + 1) ≤ 10 * C * p)
    (hE : C * ∑ m ∈ range (N + 1), e (n + (m + 1)) ≤ 1 / 8) :
    (∀ m ≤ N + 1, g (n + m) ≤ 10 * C * p) ∧
      ∀ m ≤ N + 1, L ^ (2 * m) * f (n + m) ≤ 12000 * C ^ 3 * p * (1 + p * L) := by
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 ≤ 1 / L := by positivity
  have hq1 : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  have hlt : ∀ m < N + 1, n + m < J := fun m hm ↦ by omega
  have hqL : ∀ m : ℕ, (1 / L) ^ m * L ^ m = 1 := fun m ↦ by
    rw [← mul_pow, one_div_mul_cancel hL0.ne', one_pow]
  have hk0 : k n ≤ p := h.noises n (by omega)
  -- the calm step in the scaled numbers
  have hr : ∀ m < N + 1, L ^ (2 * (m + 1)) * r (n + (m + 1)) ≤
      C * (L ^ (m + 1) * e (n + (m + 1)) + L ^ (m + 1) * u (n + m)) * (L ^ m * k (n + m)) := by
    intro m hm
    have h1 := mul_le_mul_of_nonneg_left (h.step_r (n + m) (hlt m hm) (hc m hm))
      (by positivity : 0 ≤ L ^ (2 * (m + 1)))
    refine h1.trans (le_of_eq ?_)
    have h2 : L ^ (2 * (m + 1)) * (C / L) = C * (L ^ (m + 1) * L ^ m) := by
      calc L ^ (2 * (m + 1)) * (C / L) = C * (L ^ (m + 1) * L ^ m) * (1 / L * L) := by ring
        _ = _ := by rw [one_div_mul_cancel hL0.ne', mul_one]
    calc L ^ (2 * (m + 1)) * (C / L * (e (n + m + 1) + u (n + m)) * k (n + m)) =
          L ^ (2 * (m + 1)) * (C / L) * ((e (n + m + 1) + u (n + m)) * k (n + m)) := by ring
      _ = _ := by
          rw [h2]
          change C * (L ^ (m + 1) * L ^ m) * ((e (n + m + 1) + u (n + m)) * k (n + m)) =
            C * (L ^ (m + 1) * e (n + m + 1) + L ^ (m + 1) * u (n + m)) * (L ^ m * k (n + m))
          ring
  have hw := window (N := N) hL hC hp0 hp (F := fun m ↦ L ^ (2 * m) * f (n + m))
    (z := fun m ↦ L ^ (2 * m) * u (n + m)) (K := fun m ↦ L ^ m * k (n + m))
    (E := fun m ↦ e (n + m)) (R := fun m ↦ L ^ (2 * m) * r (n + m))
    (fun m ↦ mul_nonneg (by positivity) (h.f_nonneg _))
    (fun m ↦ mul_nonneg (by positivity) (h.u_nonneg _))
    (fun m ↦ mul_nonneg (by positivity) (h.k_nonneg _)) (fun m ↦ h.e_nonneg _)
    (fun m ↦ mul_nonneg (by positivity) (h.r_nonneg _)) hE1 hE
    (by
      show L ^ 0 * k (n + 0) ≤ p
      rw [pow_zero, one_mul]
      exact hk0)
    (by
      show L ^ (2 * 0) * u (n + 0) ≤ p
      rw [mul_zero, pow_zero, one_mul]
      exact (h.u_le_k n).trans hk0)
    (fun m hm ↦ by
      show L ^ (m + 1) * k (n + (m + 1)) ≤
        L ^ m * k (n + m) * (1 + C * (e (n + (m + 1)) + (1 / L) ^ m * (L ^ m * k (n + m))))
      have h1 := (h.step_k (n + m) (hlt m hm) (hc m hm)).trans
        (add_le_add le_rfl (h.step_r (n + m) (hlt m hm) (hc m hm)))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ (m + 1))
      have e1 : (1 / L) ^ m * (L ^ m * k (n + m)) = k (n + m) := by
        rw [← mul_assoc, hqL, one_mul]
      have e2 : L ^ (m + 1) * (1 / L * k (n + m) +
          C / L * (e (n + m + 1) + u (n + m)) * k (n + m)) =
          L ^ m * k (n + m) * (1 + C * (e (n + m + 1) + u (n + m))) * (L * (1 / L)) := by ring
      rw [e2, mul_one_div_cancel hL0.ne', mul_one] at h2
      rw [e1]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (by positivity) (h.k_nonneg _)))
      have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (e (n + m + 1)))
        (h.u_le_k (n + m))) hC0
      change 1 + C * (e (n + m + 1) + u (n + m)) ≤ 1 + C * (e (n + m + 1) + k (n + m))
      linarith)
    (fun m hm ↦ by
      show L ^ (2 * (m + 1)) * u (n + (m + 1)) ≤ 1 / L * (L ^ (2 * m) * u (n + m)) +
        L ^ (2 * (m + 1)) * r (n + (m + 1))
      have h1 := mul_le_mul_of_nonneg_left (h.step_u (n + m) (hlt m hm) (hc m hm))
        (by positivity : 0 ≤ L ^ (2 * (m + 1)))
      have e1 : L ^ (2 * (m + 1)) * (1 / L ^ 3) = 1 / L * L ^ (2 * m) := by
        rw [mul_one_div, one_div_mul_eq_div, div_eq_div_iff (by positivity) hL0.ne']
        ring
      have e2 : L ^ (2 * (m + 1)) * (1 / L ^ 3 * u (n + m) + r (n + m + 1)) =
          L ^ (2 * (m + 1)) * (1 / L ^ 3) * u (n + m) + L ^ (2 * (m + 1)) * r (n + m + 1) := by
        ring
      rw [e2, e1, mul_assoc] at h1
      exact h1)
    (by
      show L ^ (2 * 1) * r (n + 1) ≤ C * (L * e (n + 1) + L * (L ^ (2 * 0) * u (n + 0))) *
        (L ^ 0 * k (n + 0))
      have h1 := hr 0 (Nat.succ_pos N)
      simp only [zero_add, pow_one, mul_one, mul_zero, pow_zero, one_mul, add_zero] at h1 ⊢
      exact h1)
    (fun m hm ↦ by
      show L ^ (2 * (m + 2)) * r (n + (m + 2)) ≤ C * ((1 / L) ^ m *
        (L ^ (2 * (m + 2)) * f (n + (m + 2)) + L ^ (2 * (m + 1)) * u (n + (m + 1)))) *
          (L ^ (m + 1) * k (n + (m + 1)))
      refine (hr (m + 1) (by omega)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hC0) (mul_nonneg (by positivity) (h.k_nonneg _)))
      have h1 := mul_le_mul_of_nonneg_left (h.e_le_f (n + (m + 2)))
        (by positivity : 0 ≤ L ^ (m + 2))
      have e1 : L ^ (m + 2) * (L ^ 2 * f (n + (m + 2))) =
          (1 / L) ^ m * (L ^ (2 * (m + 2)) * f (n + (m + 2))) := by
        calc L ^ (m + 2) * (L ^ 2 * f (n + (m + 2))) =
              (1 / L) ^ m * L ^ m * (L ^ (m + 2) * (L ^ 2 * f (n + (m + 2)))) := by
              rw [hqL, one_mul]
          _ = _ := by ring
      have e2 : L ^ (m + 2) * u (n + (m + 1)) =
          (1 / L) ^ m * (L ^ (2 * (m + 1)) * u (n + (m + 1))) := by
        calc L ^ (m + 2) * u (n + (m + 1)) =
              (1 / L) ^ m * L ^ m * (L ^ (m + 2) * u (n + (m + 1))) := by rw [hqL, one_mul]
          _ = _ := by ring
      have e3 : (1 / L) ^ m * (L ^ (2 * (m + 2)) * f (n + (m + 2)) +
          L ^ (2 * (m + 1)) * u (n + (m + 1))) = L ^ (m + 2) * (L ^ 2 * f (n + (m + 2))) +
            L ^ (m + 2) * u (n + (m + 1)) := by rw [mul_add, e1, e2]
      rw [e3]
      exact add_le_add h1 le_rfl)
    (fun m hm ↦ by
      show L ^ (2 * m) * f (n + m) ≤ L ^ (2 * (m + 1)) * f (n + (m + 1)) *
        (1 + C * e (n + (m + 1))) + 8 * (L ^ (2 * m) * u (n + m))
      have h1 := mul_le_mul_of_nonneg_left (h.step_f (n + m) (hlt m hm) (hc m hm))
        (by positivity : 0 ≤ L ^ (2 * m))
      refine h1.trans (le_of_eq ?_)
      change L ^ (2 * m) * (L ^ 2 * f (n + m + 1) * (1 + C * e (n + m + 1)) + 8 * u (n + m)) =
        L ^ (2 * (m + 1)) * f (n + m + 1) * (1 + C * e (n + m + 1)) + 8 * (L ^ (2 * m) * u (n + m))
      ring)
    (by
      show L ^ (2 * (N + 1)) * f (n + (N + 1)) ≤ C * (2 * p +
        ∑ m ∈ range (N + 1), L ^ (2 * (m + 1)) * r (n + (m + 1)))
      have h1 := h.layers n N hn hc
      rw [hn]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
      linarith)
  obtain ⟨hK, hF⟩ := hw
  refine ⟨fun m hm ↦ ?_, hF⟩
  have hk : ∀ m ≤ N + 1, k (n + m) ≤ 2 * p * (1 / L) ^ m := by
    intro m hm
    have h1 := mul_le_mul_of_nonneg_left (hK m hm) (pow_nonneg hq0 m)
    have e1 : (1 / L) ^ m * (L ^ m * k (n + m)) = k (n + m) := by
      rw [← mul_assoc, hqL, one_mul]
    rw [e1] at h1
    linarith
  have hx : ∑ m ∈ range (N + 1), C * e (n + (m + 1)) ≤ 1 / 2 := by
    rw [← mul_sum]
    linarith
  have h2 : g (n + m) ≤ 2 * (g (n + (N + 1)) + ∑ m ∈ range (N + 1), C * k (n + m)) :=
    growth_back (a := fun m ↦ g (n + m)) (x := fun m ↦ C * e (n + (m + 1)))
      (b := fun m ↦ C * k (n + m)) (n := N + 1) (fun _ _ ↦ h.g_nonneg _)
      (fun _ _ ↦ mul_nonneg hC0 (h.e_nonneg _)) (fun _ _ ↦ mul_nonneg hC0 (h.k_nonneg _))
      (fun m hm ↦ h.step_g (n + m) (hlt m hm) (hc m hm)) hx hm
  have h3 : ∑ m ∈ range (N + 1), C * k (n + m) ≤ C * (2 * p * 2) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc ∑ m ∈ range (N + 1), k (n + m) ≤ ∑ m ∈ range (N + 1), 2 * p * (1 / L) ^ m :=
          sum_le_sum fun m hm ↦ hk m (mem_range.mp hm).le
      _ = 2 * p * ∑ m ∈ range (N + 1), (1 / L) ^ m := by rw [mul_sum]
      _ ≤ 2 * p * 2 := mul_le_mul_of_nonneg_left (geom_le hq0 hq1 _) (by positivity)
  have h4 : g (n + (N + 1)) ≤ p := by
    rw [hn]
    exact h.last
  have h5 : p ≤ C * p := le_mul_of_one_le_left hp0 hC
  linarith

/-- **ALL LEVELS OF A CHAIN.** If the numbers `p` of the noises and of the action are small, at a
    rate that sees neither the number of levels nor the side of a step, then the largest plaquette
    `n` steps below the coarse field is at most a number times `p (1 + p L) L⁻²ⁿ`. -/
theorem Ladder.plaquettes_le (h : Ladder J L C c p f g e u k r) (hL : 2 ≤ L) (hC : 1 ≤ C)
    (hp0 : 0 ≤ p) (hp : 400000 * C ^ 4 * p ≤ 1) (hpc : 30000 * C ^ 3 * p ≤ c) :
    (∀ n ≤ J, g n ≤ 10 * C * p) ∧
      ∀ n, 1 ≤ n → n ≤ J → L ^ (2 * n) * f n ≤ 12000 * C ^ 3 * p * (1 + p * L) := by
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 < L := by linarith
  have hC1 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hp1 : p ≤ C ^ 3 * p := le_mul_of_one_le_left hp0 hC1
  have hp2 : C * p ≤ C ^ 3 * p := by
    have := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ C * p)
    linarith
  have hp3 : C ^ 3 * p ≤ C ^ 4 * p := by
    have := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ C ^ 3 * p)
    linarith
  have hp4 : C ^ 2 * p ≤ C ^ 4 * p := by
    have := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ C ^ 2 * p)
    linarith
  have hp5 : p ≤ 1 := by linarith
  have hCp : p ≤ C * p := le_mul_of_one_le_left hp0 hC
  set A : ℝ := 12000 * C ^ 3 * p with hA
  have hA0 : 0 ≤ A := by positivity
  have hq0 : 0 ≤ 1 / L := by positivity
  have hq1 : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  have hB0 : 0 ≤ 10 * C * p + 2 * A := by positivity
  have key : ∀ N n, n + N = J → (∀ m ≤ N, g (n + m) ≤ 10 * C * p) ∧
      ∀ m, 1 ≤ m → m ≤ N → L ^ (2 * m) * f (n + m) ≤ A * (1 + p * L) := by
    intro N
    induction N with
    | zero =>
      intro n hn
      refine ⟨fun m hm ↦ ?_, fun m h1 h2 ↦ absurd (h1.trans h2) (by norm_num)⟩
      have e1 : n + m = J := by omega
      rw [e1]
      have := h.last
      linarith
    | succ N ih =>
      intro n hn
      obtain ⟨hg, hf⟩ := ih (n + 1) (by omega)
      -- the calmness of the levels of the window, from the window that is shorter by a level
      have e0 : e (n + (0 + 1)) ≤ 10 * C * p := (h.e_le_g _).trans (hg 0 (Nat.zero_le N))
      have e1 : ∀ m < N, e (n + (m + 1 + 1)) ≤ (10 * C * p + 2 * A) * (1 / L) ^ m := by
        intro m hm
        rcases m with _ | i
        · have k1 := hg 1 hm
          rw [show n + 1 + 1 = n + (0 + 1 + 1) by omega] at k1
          have k2 := (h.e_le_g _).trans k1
          rw [pow_zero, mul_one]
          linarith
        · have k1 := hf (i + 2) (by omega) hm
          rw [show n + 1 + (i + 2) = n + (i + 1 + 1 + 1) by omega] at k1
          set a := n + (i + 1 + 1 + 1) with ha
          have k2 := h.e_le_f a
          have k3 : 1 + p * L ≤ 2 * L := by
            have := mul_le_mul_of_nonneg_right hp5 hL0.le
            linarith
          have k4 : L ^ (2 * i + 2) * e a ≤ A * (2 * L) := by
            calc L ^ (2 * i + 2) * e a ≤ L ^ (2 * i + 2) * (L ^ 2 * f a) :=
                  mul_le_mul_of_nonneg_left k2 (by positivity)
              _ = L ^ (2 * (i + 2)) * f a := by ring
              _ ≤ A * (1 + p * L) := k1
              _ ≤ A * (2 * L) := mul_le_mul_of_nonneg_left k3 hA0
          have k5 : (1 / L) ^ (2 * i + 2) * L ^ (2 * i + 2) = 1 := by
            rw [← mul_pow, one_div_mul_cancel hL0.ne', one_pow]
          have k6 := mul_le_mul_of_nonneg_left k4 (pow_nonneg hq0 (2 * i + 2))
          rw [← mul_assoc, k5, one_mul] at k6
          have k7 : (1 / L) ^ (2 * i + 2) * (A * (2 * L)) = 2 * A * (1 / L) ^ (2 * i + 1) := by
            calc (1 / L) ^ (2 * i + 2) * (A * (2 * L)) =
                  2 * A * (1 / L) ^ (2 * i + 1) * (1 / L * L) := by ring
              _ = _ := by rw [one_div_mul_cancel hL0.ne', mul_one]
          have k8 : (1 / L) ^ (2 * i + 1) ≤ (1 / L) ^ (i + 1) :=
            pow_le_pow_of_le_one hq0 (hq1.trans (by norm_num)) (by omega)
          have k9 := mul_le_mul_of_nonneg_left k8 (by positivity : 0 ≤ 2 * A)
          have k10 : 0 ≤ 10 * C * p * (1 / L) ^ (i + 1) := by positivity
          rw [k7] at k6
          linarith
      have hc : ∀ m < N + 1, e (n + (m + 1)) ≤ c := by
        intro m hm
        rcases m with _ | m
        · linarith
        · have k1 := e1 m (Nat.lt_of_succ_lt_succ hm)
          have k2 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 (hq1.trans (by norm_num)) (n := m))
            hB0
          linarith
      have hsum : ∑ m ∈ range (N + 1), e (n + (m + 1)) ≤
          10 * C * p + (10 * C * p + 2 * A) * 2 := by
        have k1 : ∑ m ∈ range N, e (n + (m + 1 + 1)) ≤
            ∑ m ∈ range N, (10 * C * p + 2 * A) * (1 / L) ^ m :=
          sum_le_sum fun m hm ↦ e1 m (mem_range.mp hm)
        rw [← mul_sum] at k1
        have k2 := mul_le_mul_of_nonneg_left (geom_le hq0 hq1 N) hB0
        rw [sum_range_succ']
        linarith
      have hsmall : C * ∑ m ∈ range (N + 1), e (n + (m + 1)) ≤ 1 / 8 := by
        have k1 := mul_le_mul_of_nonneg_left hsum hC0
        have k2 : C * (10 * C * p + (10 * C * p + 2 * A) * 2) =
            30 * (C ^ 2 * p) + 48000 * (C ^ 4 * p) := by
          rw [hA]
          ring
        rw [k2] at k1
        linarith
      obtain ⟨r1, r2⟩ := h.of_calm hL hC hp0 (by linarith) hn hc e0 hsmall
      exact ⟨r1, fun m _ hm ↦ r2 m hm⟩
  obtain ⟨r1, r2⟩ := key J 0 (zero_add J)
  refine ⟨fun n hn ↦ ?_, fun n h1 hn ↦ ?_⟩
  · have := r1 n hn
    rwa [zero_add] at this
  · have := r2 n h1 hn
    rwa [zero_add] at this

end

end Aperanton.LargestPlaquettesOfAllLevelsOfAChainFromOneStepInequalities4D
