/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-!
# The oscillation of a conditional mean falls at every clean level of a class tower

Namespace
`Aperanton.OscillationOfAConditionalMeanFallsAtEveryCleanLevelOfAClassTower4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The towers of conditional means on a class of functions `ClassCondExpectTower` (root 912) with
their rules (the constant, the sum, the multiple, the order, the tower rule).

## What it proves

1. `classTower_E_sub_le_contract`: ONE LEVEL, NO ADDITIVE TERM. For an admissible `g` with
   `a ≤ g ≤ b`, an admissible cutoff `χ` with values in `[0, 1]` whose complement has
   conditional weight at most `p ≤ 1` at the level `M`, and numbers `u, v ≥ 0` with the
   two-sided ratios
   `exp (-δ) u E_M[χ] ≤ E_M[(g - a) χ] ≤ exp δ u E_M[χ]`,
   `exp (-δ) v E_M[χ] ≤ E_M[(b - g) χ] ≤ exp δ v E_M[χ]` at every point:
   the values of `E_M[g]` at any two points differ by at most
   `(1 - (1 - p) exp (-2 δ)) (b - a)`.
2. `classTower_osc_iterate`: THE PRODUCT OVER THE LEVELS. For levels `lev 0 ≤ lev 1 ≤ …`, an
   admissible `f` with `a₀ ≤ f ≤ b₀`, and at every `k < K` the hypotheses of 1 at the level
   `lev (k + 1)` for `g = E_(lev k)[f]` and every pair of bounds of it, with the numbers
   `δ k ≥ 0`, `0 ≤ p k ≤ 1`: the values of `E_(lev K)[f]` at any two points differ by at most
   `(∏_{k < K} (1 - (1 - p k) exp (-2 δ k))) (b₀ - a₀)`.

## The constant at the values its hypotheses force

The factor of one level is `1 - (1 - p) exp (-2 δ)`: below one as soon as `p < 1`, at any
`δ`; at `δ = 0` and `p = 0` it is zero. The bound of 2 holds no additive term: it is the
product of the factors times the first width.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the top level difference of the dial corrected cell field (root 2290): its
pyramid mean is bounded by the oscillation over the fine exteriors of a one-rung conditional
mean (root 2296), which is asked of the size `θ (r + 1) / 16 ^ (r + 1)`. The closed form of
root 930 on the tower of root 914 holds the additive terms `2 ε₁ + 16 B exp δ (exp δ - 1)`;
here the same two-sided ratios of the ring groups are used as a minorisation, and the
oscillation is a product over the ring groups.

## The controls

With `χ = 1`, `p = 0`, `δ = 0` the hypotheses of 1 say that `E_M[g - a]` is the constant `u`,
and the conclusion is that `E_M[g]` is constant. With `p = 1` the conclusion of 1 is
`E_M[g] ω' - E_M[g] ω ≤ b - a`, which holds for every `g` between `a` and `b`.

## Domain of the theorems

Every tower of conditional means on a class of functions of any type; in 2 the type is not
empty.
-/

set_option autoImplicit false

namespace Aperanton.OscillationOfAConditionalMeanFallsAtEveryCleanLevelOfAClassTower4D

noncomputable section

open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-- **ONE LEVEL, NO ADDITIVE TERM.** Under the two-sided ratios on a clean cutoff whose
    complement weighs at most `p`, the values of the conditional mean of `g` at any two points
    differ by at most `(1 - (1 - p) exp (-2 δ)) (b - a)`. -/
theorem classTower_E_sub_le_contract {Ω : Type*} (T : ClassCondExpectTower Ω) (M : ℕ)
    {g χ : Ω → ℝ} {a b δ p u v : ℝ}
    (hga : T.Adm g) (hχa : T.Adm χ)
    (hg : ∀ x, a ≤ g x ∧ g x ≤ b) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp1 : p ≤ 1)
    (hp : ∀ ω, T.E M (fun x ↦ 1 - χ x) ω ≤ p)
    (hlo₁ : ∀ ω, Real.exp (-δ) * u * T.E M χ ω ≤ T.E M (fun x ↦ (g x - a) * χ x) ω)
    (hlo₂ : ∀ ω, Real.exp (-δ) * v * T.E M χ ω ≤ T.E M (fun x ↦ (b - g x) * χ x) ω)
    (hhi₁ : ∀ ω, T.E M (fun x ↦ (g x - a) * χ x) ω ≤ Real.exp δ * u * T.E M χ ω)
    (hhi₂ : ∀ ω, T.E M (fun x ↦ (b - g x) * χ x) ω ≤ Real.exp δ * v * T.E M χ ω)
    (ω ω' : Ω) :
    T.E M g ω' - T.E M g ω ≤ (1 - (1 - p) * Real.exp (-(2 * δ))) * (b - a) := by
  have hga_a : T.Adm (fun x ↦ g x - a) := T.adm_sub hga (T.adm_const a)
  have hga_b : T.Adm (fun x ↦ b - g x) := T.adm_sub (T.adm_const b) hga
  have h1 : T.Adm (fun x ↦ (g x - a) * χ x) := T.adm_mul hga_a hχa
  have h2 : T.Adm (fun x ↦ (b - g x) * χ x) := T.adm_mul hga_b hχa
  have h1p : 0 ≤ 1 - p := by linarith
  have hE : 0 < Real.exp (-δ) := Real.exp_pos _
  have hEχ : ∀ ω₀, 1 - p ≤ T.E M χ ω₀ := by
    intro ω₀
    have e := T.E_sub M (T.adm_const 1) hχa ω₀
    rw [T.E_const M 1 ω₀] at e
    have := hp ω₀
    linarith
  have hL : ∀ ω₀, Real.exp (-δ) * u * (1 - p) ≤ T.E M g ω₀ - a := by
    intro ω₀
    have e := T.E_sub M hga (T.adm_const a) ω₀
    rw [T.E_const M a ω₀] at e
    have hm := T.E_mono M h1 hga_a (fun x ↦ by
      have h0 : 0 ≤ g x - a := sub_nonneg.mpr (hg x).1
      nlinarith [(hχ x).1, (hχ x).2]) ω₀
    have hc : Real.exp (-δ) * u * (1 - p) ≤ Real.exp (-δ) * u * T.E M χ ω₀ :=
      mul_le_mul_of_nonneg_left (hEχ ω₀) (mul_nonneg hE.le hu)
    linarith [hlo₁ ω₀]
  have hU : ∀ ω₀, Real.exp (-δ) * v * (1 - p) ≤ b - T.E M g ω₀ := by
    intro ω₀
    have e := T.E_sub M (T.adm_const b) hga ω₀
    rw [T.E_const M b ω₀] at e
    have hm := T.E_mono M h2 hga_b (fun x ↦ by
      have h0 : 0 ≤ b - g x := sub_nonneg.mpr (hg x).2
      nlinarith [(hχ x).1, (hχ x).2]) ω₀
    have hc : Real.exp (-δ) * v * (1 - p) ≤ Real.exp (-δ) * v * T.E M χ ω₀ :=
      mul_le_mul_of_nonneg_left (hEχ ω₀) (mul_nonneg hE.le hv)
    linarith [hlo₂ ω₀]
  have hLω := hL ω
  have hUω := hU ω'
  by_cases hp' : p < 1
  · have hpos : 0 < T.E M χ ω := lt_of_lt_of_le (by linarith) (hEχ ω)
    have efun : (fun x ↦ (b - a) * χ x) = fun x ↦ (g x - a) * χ x + (b - g x) * χ x := by
      funext x
      ring
    have eadd : T.E M (fun x ↦ (b - a) * χ x) ω =
        T.E M (fun x ↦ (g x - a) * χ x) ω + T.E M (fun x ↦ (b - g x) * χ x) ω := by
      rw [efun]
      exact T.E_add M h1 h2 ω
    rw [T.E_smul M (b - a) hχa ω] at eadd
    have hsum : (b - a) * T.E M χ ω ≤ Real.exp δ * (u + v) * T.E M χ ω := by
      have h3 := hhi₁ ω
      have h4 := hhi₂ ω
      linarith
    have huv : b - a ≤ Real.exp δ * (u + v) := le_of_mul_le_mul_right hsum hpos
    have h5 : Real.exp (-(2 * δ)) * (Real.exp δ * (u + v)) = Real.exp (-δ) * (u + v) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hmain : Real.exp (-(2 * δ)) * (b - a) ≤ Real.exp (-δ) * (u + v) := by
      have h6 := mul_le_mul_of_nonneg_left huv (Real.exp_pos (-(2 * δ))).le
      linarith
    have h7 := mul_le_mul_of_nonneg_left hmain h1p
    linarith
  · have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hp')
    rw [hp_eq] at hLω hUω ⊢
    rw [sub_self, mul_zero] at hLω hUω
    rw [sub_self, zero_mul, sub_zero, one_mul]
    linarith

/-- **THE PRODUCT OVER THE LEVELS.** The values at any two points of the conditional mean of
    `f` at the level `lev K` differ by at most the product of the factors of the levels times
    the first width. -/
theorem classTower_osc_iterate {Ω : Type*} [Nonempty Ω] (T : ClassCondExpectTower Ω)
    (lev : ℕ → ℕ) (hlev : ∀ k, lev k ≤ lev (k + 1)) {f : Ω → ℝ} (hfa : T.Adm f)
    {a₀ b₀ : ℝ} (hf : ∀ x, a₀ ≤ f x ∧ f x ≤ b₀)
    (χ : ℕ → Ω → ℝ) (δ p : ℕ → ℝ) (K : ℕ)
    (hχa : ∀ k < K, T.Adm (χ k)) (hχ : ∀ k < K, ∀ x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    (hδ : ∀ k < K, 0 ≤ δ k) (hp0 : ∀ k < K, 0 ≤ p k) (hp1 : ∀ k < K, p k ≤ 1)
    (hp : ∀ k < K, ∀ ω, T.E (lev (k + 1)) (fun x ↦ 1 - χ k x) ω ≤ p k)
    (hratio : ∀ k < K, ∀ a b : ℝ,
      (∀ x, a ≤ T.E (lev k) f x ∧ T.E (lev k) f x ≤ b) →
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
        (∀ ω, Real.exp (-(δ k)) * u * T.E (lev (k + 1)) (χ k) ω ≤
          T.E (lev (k + 1)) (fun x ↦ (T.E (lev k) f x - a) * χ k x) ω) ∧
        (∀ ω, Real.exp (-(δ k)) * v * T.E (lev (k + 1)) (χ k) ω ≤
          T.E (lev (k + 1)) (fun x ↦ (b - T.E (lev k) f x) * χ k x) ω) ∧
        (∀ ω, T.E (lev (k + 1)) (fun x ↦ (T.E (lev k) f x - a) * χ k x) ω ≤
          Real.exp (δ k) * u * T.E (lev (k + 1)) (χ k) ω) ∧
        (∀ ω, T.E (lev (k + 1)) (fun x ↦ (b - T.E (lev k) f x) * χ k x) ω ≤
          Real.exp (δ k) * v * T.E (lev (k + 1)) (χ k) ω))
    (ω ω' : Ω) :
    T.E (lev K) f ω' - T.E (lev K) f ω ≤
      (∏ k ∈ Finset.range K, (1 - (1 - p k) * Real.exp (-(2 * δ k)))) * (b₀ - a₀) := by
  have hτ0 : ∀ k < K, 0 ≤ 1 - (1 - p k) * Real.exp (-(2 * δ k)) := by
    intro k hk
    have h1 : Real.exp (-(2 * δ k)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := hδ k hk
      linarith
    have h2 : (1 - p k) * Real.exp (-(2 * δ k)) ≤ 1 * 1 :=
      mul_le_mul (by have := hp0 k hk; linarith) h1 (Real.exp_pos _).le (by norm_num)
    linarith
  have key : ∀ k, k ≤ K → ∃ a b : ℝ,
      (∀ x, a ≤ T.E (lev k) f x ∧ T.E (lev k) f x ≤ b) ∧
        b - a ≤ (∏ j ∈ Finset.range k, (1 - (1 - p j) * Real.exp (-(2 * δ j)))) *
          (b₀ - a₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨a₀, b₀, fun x ↦ ⟨?_, ?_⟩, ?_⟩
      · have h := T.E_mono (lev 0) (T.adm_const a₀) hfa (fun y ↦ (hf y).1) x
        rw [T.E_const (lev 0) a₀ x] at h
        exact h
      · have h := T.E_mono (lev 0) hfa (T.adm_const b₀) (fun y ↦ (hf y).2) x
        rw [T.E_const (lev 0) b₀ x] at h
        exact h
      · rw [Finset.range_zero, Finset.prod_empty, one_mul]
    | succ k ih =>
      intro hk
      have hkK : k < K := Nat.lt_of_succ_le hk
      obtain ⟨a, b, hab, hw⟩ := ih (Nat.le_of_lt hkK)
      obtain ⟨u, v, hu, hv, hlo₁, hlo₂, hhi₁, hhi₂⟩ := hratio k hkK a b hab
      have hstep : ∀ y y' : Ω, T.E (lev (k + 1)) f y' - T.E (lev (k + 1)) f y ≤
          (1 - (1 - p k) * Real.exp (-(2 * δ k))) * (b - a) := by
        intro y y'
        have h := classTower_E_sub_le_contract T (lev (k + 1)) (T.adm_E (lev k) hfa)
          (hχa k hkK) hab (hχ k hkK) hu hv (hp1 k hkK) (hp k hkK) hlo₁ hlo₂ hhi₁ hhi₂ y y'
        rw [T.E_tower (hlev k) hfa y', T.E_tower (hlev k) hfa y] at h
        exact h
      have hbddA : BddAbove (Set.range fun x ↦ T.E (lev (k + 1)) f x) := by
        refine ⟨T.E (lev (k + 1)) f ω + (1 - (1 - p k) * Real.exp (-(2 * δ k))) * (b - a), ?_⟩
        rintro _ ⟨x, rfl⟩
        have := hstep ω x
        linarith
      have hbddB : BddBelow (Set.range fun x ↦ T.E (lev (k + 1)) f x) := by
        refine ⟨T.E (lev (k + 1)) f ω - (1 - (1 - p k) * Real.exp (-(2 * δ k))) * (b - a), ?_⟩
        rintro _ ⟨x, rfl⟩
        have := hstep x ω
        linarith
      refine ⟨⨅ x, T.E (lev (k + 1)) f x, ⨆ x, T.E (lev (k + 1)) f x,
        fun x ↦ ⟨ciInf_le hbddB x, le_ciSup hbddA x⟩, ?_⟩
      have hsup : (⨆ x, T.E (lev (k + 1)) f x) ≤ (⨅ x, T.E (lev (k + 1)) f x) +
          (1 - (1 - p k) * Real.exp (-(2 * δ k))) * (b - a) := by
        refine ciSup_le fun y' ↦ ?_
        have hinf : T.E (lev (k + 1)) f y' -
            (1 - (1 - p k) * Real.exp (-(2 * δ k))) * (b - a) ≤
            ⨅ x, T.E (lev (k + 1)) f x := by
          refine le_ciInf fun y ↦ ?_
          have := hstep y y'
          linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hw (hτ0 k hkK)
      rw [Finset.prod_range_succ]
      have e : (∏ j ∈ Finset.range k, (1 - (1 - p j) * Real.exp (-(2 * δ j)))) *
          (1 - (1 - p k) * Real.exp (-(2 * δ k))) * (b₀ - a₀) =
          (1 - (1 - p k) * Real.exp (-(2 * δ k))) *
            ((∏ j ∈ Finset.range k, (1 - (1 - p j) * Real.exp (-(2 * δ j)))) *
              (b₀ - a₀)) := by ring
      rw [e]
      linarith
  obtain ⟨a, b, hab, hw⟩ := key K le_rfl
  have h1 := (hab ω').2
  have h2 := (hab ω).1
  linarith

end

end Aperanton.OscillationOfAConditionalMeanFallsAtEveryCleanLevelOfAClassTower4D
