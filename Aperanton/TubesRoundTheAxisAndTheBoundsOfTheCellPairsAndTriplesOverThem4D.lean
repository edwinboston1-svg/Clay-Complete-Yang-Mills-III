/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D

/-!
# Tubes round the axis and the bounds of the cell pairs and triples over them

Namespace `Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D`.

## What it binds

The sites of `ℤ⁴` with their sup norm `infNormZ4` and squared norm `normSq`, the sites `ax n`
of the axis `0` (root 2416) and the cone `InCone` round the axis (root 2506).

## What it holds

1. THE TUBE (`Tube`, `Tube.sub`). A site lies in the tube of the radius `r` round the position
   `n` of the axis when its coordinate `0` is within `r` of `n` and its three other coordinates
   are at most `r` in size. The difference of a site of the tube round `n₁` and a site of the
   tube round `n₂` lies in the tube of the radius `2 r` round `n₂ - n₁`.
2. THE SIZES OF A SITE OF A TUBE (`Tube.facts`, `Tube.sq_le_normSq`, `Tube.normSq_le`). For a
   site `d` of the tube of the radius `R ≥ 0` round `n` with `R < |n|`:
   `|n| - R ≤ |d₀| ≤ |n| + R`, the three other coordinates are at most `R` in size, the sup
   norm lies between `|n| - R` and `|n| + R`, and
   `(|n| - R)² ≤ d₀² ≤ |d|² ≤ d₀² + 3 R² ≤ (|n| + 2 R)²`.
3. THE CONES (`Tube.inCone`, `Tube.stress_cone`). Such a site lies in the cone of the opening
   `ε` round the axis when `R ≤ ε (|n| - R)`, and `15 |d|² ≤ 16 d₀²` when `7 R ≤ |n| - R`.
4. THE BOUNDS OF A PAIR AND OF A TRIPLE AT THE LEAST DISTANCE (`pair_bounds`, `stress_bounds`,
   `triple_bound`). From a law of a pair at its own squared distance `Q` (the number times
   `Q⁴` within a hundredth of `α`, or between `5 α` and `10 α`) and a lower bound `L² ≤ Q`:
   the number is nonnegative and `(L²)⁴` times it has the upper bound of the law; from an
   upper bound `Q ≤ U`, `U⁴` times the number of the second kind is at least `5 α`. From a
   floor `Fl / (2 Px) ≤ Kc` of a triple at its own product `Px ≤ Pm`: `Fl ≤ 2 Pm Kc`.
5. THE COMPARISON OF THE DISTANCES OVER TUBES (`excess_geometry_wide`, `tube_comparison`). For
   `s > 0`, `3 s / 2 ≤ p`, `3 s ≤ q`, `2 s ≤ r ≤ 3 s` (the least distances) and nonnegative
   `p' ≤ 101 p / 100`, `s' ≤ 101 s / 100`, `r' ≤ 101 r / 100` (the largest distances of the
   triangle): `40 P² (ua ub + (101/100)² (ua ub + uc²)) ≤ (3/36864 · 23000)² ua ub uc² w` at
   `ua = p⁸`, `ub = q⁸`, `uc = r⁸`, `w = p⁸`, `P = (p' s' r')⁴`.

## The constants at the values their hypotheses force

`(101/100)²⁴ = 1.2697`, at most `13/10`; the left side of 5 is at most
`52 (2.0201 / 256 + 1.0201 · 256 / 6561) = 2.4801` times `p¹⁶ q⁸ r¹⁶` against `3.5034` on the
right: the room is `1.41` after a hundredth of slack in each of the three long distances. For
tubes of the radius `r` round the positions `t`, `2 t` and their reflections `1 - t`,
`1 - 2 t`, with `1000000 r ≤ t`: the least distances are `2 t - 1 - 2 r`, `4 t - 1 - 2 r`,
`3 t - 1 - 2 r`, the largest of the triangle `2 t - 1 + 4 r`, `t + 4 r`, `3 t - 1 + 4 r`, and
`2 r ≤ (t - 2 r) / 200000`, the condition of the cone of the opening `1 / 200000`.

## The controls

At the radius `0` a tube is one site of the axis, `Tube.facts` gives `|d₀| = |n|` and the
squared norm `n²` (`normSq_ax` of root 2416), and 5 at `p' = p`, `s' = s`, `r' = r` is
`excess_geometry` of the module of the excess at the scale of the lattice. With
`p' = 11 p / 10` in each of the three the left side of 5 is `18.8` times `p¹⁶ q⁸ r¹⁶` and 5
fails: the tubes have to be thin against the distances.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): for test functions supported in thin tubes round
three points of the axis, 1 to 3 place every pair and every triple of cells of the sums of
the conjunct in the windows and the cones of the laws of the cells, 4 turns each law at its
own distance into the uniform bound that the excess over cells takes, and 5 is its comparison
of the distances.
-/

set_option autoImplicit false

namespace Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D

/-! ## Section 1. Tubes round the axis -/

section Tubes

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq natAbs_le_infNorm)
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
  (sq_coord_le_normSq)
open Aperanton.KernelOfAStressCubeAndTwoCubesInAConeRoundTheAxis4D (InCone)

/-- **The tube of the radius `r` round the position `n` of the axis `0`**: the coordinate `0`
    is within `r` of `n` and the three other coordinates are at most `r` in size. -/
def Tube (r n : ℤ) (x : SiteZ4) : Prop :=
  (n - r ≤ x 0 ∧ x 0 ≤ n + r) ∧ ∀ μ : Fin 4, μ ≠ 0 → -r ≤ x μ ∧ x μ ≤ r

/-- The difference of a site of the tube round `n₁` and a site of the tube round `n₂` lies in
    the tube of twice the radius round `n₂ - n₁`. -/
theorem Tube.sub {r n₁ n₂ : ℤ} {x y : SiteZ4} (hx : Tube r n₁ x) (hy : Tube r n₂ y) :
    Tube (2 * r) (n₂ - n₁) (y - x) := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3⟩ := hy
  refine ⟨⟨?_, ?_⟩, fun μ hμ ↦ ?_⟩
  · rw [Pi.sub_apply]
    omega
  · rw [Pi.sub_apply]
    omega
  · obtain ⟨c1, c2⟩ := a3 μ hμ
    obtain ⟨c3, c4⟩ := b3 μ hμ
    rw [Pi.sub_apply]
    constructor <;> omega

/-- **THE SIZES OF A SITE OF A TUBE.** For a site `d` of the tube of the radius `R ≥ 0` round
    `n` with `R < |n|`: `|n| - R ≤ |d₀| ≤ |n| + R`, the three other coordinates are at most
    `R` in size, and the sup norm lies between `|n| - R` and `|n| + R`. -/
theorem Tube.facts {R n : ℤ} {d : SiteZ4} (h : Tube R n d) (hR : 0 ≤ R) (hn : R < |n|) :
    ((|n| : ℤ) : ℝ) - (R : ℝ) ≤ |(d 0 : ℝ)| ∧ |(d 0 : ℝ)| ≤ ((|n| : ℤ) : ℝ) + (R : ℝ) ∧
      (∀ μ : Fin 4, μ ≠ 0 → |(d μ : ℝ)| ≤ (R : ℝ)) ∧
      (|n| - R).toNat ≤ infNormZ4 d ∧ infNormZ4 d ≤ (|n| + R).toNat := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  have hoffR : ∀ μ : Fin 4, μ ≠ 0 → |(d μ : ℝ)| ≤ (R : ℝ) := fun μ hμ ↦ by
    obtain ⟨b1, b2⟩ := a3 μ hμ
    rw [abs_le]
    constructor
    · exact_mod_cast b1
    · exact_mod_cast b2
  rcases abs_cases n with ⟨hc, hn0⟩ | ⟨hc, hn0⟩
  · rw [hc] at hn ⊢
    have hpos : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast (by omega : 0 < d 0)
    refine ⟨?_, ?_, hoffR, ?_, ?_⟩
    · rw [abs_of_pos hpos]
      exact_mod_cast a1
    · rw [abs_of_pos hpos]
      exact_mod_cast a2
    · exact (by omega : (n - R).toNat ≤ (d 0).natAbs).trans (natAbs_le_infNorm d 0)
    · unfold infNormZ4
      refine Finset.sup_le fun μ _ ↦ ?_
      by_cases hμ : μ = 0
      · subst hμ
        omega
      · obtain ⟨b1, b2⟩ := a3 μ hμ
        omega
  · rw [hc] at hn ⊢
    have hneg : (d 0 : ℝ) < 0 := by exact_mod_cast (by omega : d 0 < 0)
    refine ⟨?_, ?_, hoffR, ?_, ?_⟩
    · rw [abs_of_neg hneg]
      exact_mod_cast (by omega : -n - R ≤ -(d 0))
    · rw [abs_of_neg hneg]
      exact_mod_cast (by omega : -(d 0) ≤ -n + R)
    · exact (by omega : (-n - R).toNat ≤ (d 0).natAbs).trans (natAbs_le_infNorm d 0)
    · unfold infNormZ4
      refine Finset.sup_le fun μ _ ↦ ?_
      by_cases hμ : μ = 0
      · subst hμ
        omega
      · obtain ⟨b1, b2⟩ := a3 μ hμ
        omega

/-- The square of `|n| - R` is at most the square of the coordinate `0` and at most the
    squared norm. -/
theorem Tube.sq_le_normSq {R n : ℤ} {d : SiteZ4} (h : Tube R n d) (hR : 0 ≤ R)
    (hn : R < |n|) :
    (((|n| : ℤ) : ℝ) - (R : ℝ)) ^ 2 ≤ (d 0 : ℝ) ^ 2 ∧
      (((|n| : ℤ) : ℝ) - (R : ℝ)) ^ 2 ≤ normSq d := by
  obtain ⟨f1, -, -, -, -⟩ := h.facts hR hn
  have hL0 : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) - (R : ℝ) := by
    have h1 : ((R : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast hn.le
    linarith
  have h2 : (((|n| : ℤ) : ℝ) - (R : ℝ)) ^ 2 ≤ |(d 0 : ℝ)| ^ 2 := pow_le_pow_left₀ hL0 f1 2
  rw [sq_abs] at h2
  exact ⟨h2, h2.trans (sq_coord_le_normSq d 0)⟩

/-- The squared norm is at most the square of the coordinate `0` plus `3 R²`, and at most the
    square of `|n| + 2 R`. -/
theorem Tube.normSq_le {R n : ℤ} {d : SiteZ4} (h : Tube R n d) (hR : 0 ≤ R) (hn : R < |n|) :
    normSq d ≤ (d 0 : ℝ) ^ 2 + 3 * (R : ℝ) ^ 2 ∧
      normSq d ≤ (((|n| : ℤ) : ℝ) + 2 * (R : ℝ)) ^ 2 := by
  obtain ⟨-, f2, f3, -, -⟩ := h.facts hR hn
  have e : normSq d = (d 0 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 + (d 2 : ℝ) ^ 2 + (d 3 : ℝ) ^ 2 := by
    unfold normSq
    rw [Fin.sum_univ_four]
  have g : ∀ μ : Fin 4, μ ≠ 0 → (d μ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := fun μ hμ ↦ by
    have h2 := pow_le_pow_left₀ (abs_nonneg ((d μ : ℤ) : ℝ)) (f3 μ hμ) 2
    rwa [sq_abs] at h2
  have g1 := g 1 (by decide)
  have g2 := g 2 (by decide)
  have g3 := g 3 (by decide)
  have h1 : normSq d ≤ (d 0 : ℝ) ^ 2 + 3 * (R : ℝ) ^ 2 := by
    rw [e]
    linarith
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hc0 : (0 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg n
  have h0 : (d 0 : ℝ) ^ 2 ≤ (((|n| : ℤ) : ℝ) + (R : ℝ)) ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg ((d 0 : ℤ) : ℝ)) f2 2
    rwa [sq_abs] at h2
  refine ⟨h1, ?_⟩
  nlinarith [h1, h0, mul_nonneg hc0 hR0]

/-- **A site of a thin tube lies in the cone.** For `R ≤ ε (|n| - R)` the site lies in the
    cone of the opening `ε` round the axis. -/
theorem Tube.inCone {R n : ℤ} {d : SiteZ4} (h : Tube R n d) (hR : 0 ≤ R) (hn : R < |n|)
    {ε : ℝ} (hε : 0 ≤ ε) (hcone : (R : ℝ) ≤ ε * (((|n| : ℤ) : ℝ) - (R : ℝ))) :
    InCone ε d := by
  obtain ⟨f1, -, f3, -, -⟩ := h.facts hR hn
  intro μ hμ
  calc |(d μ : ℝ)| ≤ (R : ℝ) := f3 μ hμ
    _ ≤ ε * (((|n| : ℤ) : ℝ) - (R : ℝ)) := hcone
    _ ≤ ε * |(d 0 : ℝ)| := mul_le_mul_of_nonneg_left f1 hε

/-- **The cone of the pair of two stress cubes.** For `7 R ≤ |n| - R`:
    `15 |d|² ≤ 16 d₀²`. -/
theorem Tube.stress_cone {R n : ℤ} {d : SiteZ4} (h : Tube R n d) (hR : 0 ≤ R)
    (hn : R < |n|) (h7 : 7 * (R : ℝ) ≤ ((|n| : ℤ) : ℝ) - (R : ℝ)) :
    15 * normSq d ≤ 16 * (d 0 : ℝ) ^ 2 := by
  obtain ⟨g1, -⟩ := h.sq_le_normSq hR hn
  obtain ⟨g2, -⟩ := h.normSq_le hR hn
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h49 : 49 * (R : ℝ) ^ 2 ≤ (((|n| : ℤ) : ℝ) - (R : ℝ)) ^ 2 := by
    have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hR0) h7 2
    linarith [h2]
  linarith [g1, g2, h49, sq_nonneg ((d 0 : ℤ) : ℝ)]

end Tubes

/-! ## Section 2. The bounds of a pair and of a triple at the least distance -/

section Bounds

/-- **The pair of the first kind at the least distance.** From the law of the pair at its own
    squared distance `Q` within a hundredth of `α`, and `L² ≤ Q` with `L > 0`: the number is
    nonnegative and `(L²)⁴` times it is at most `101 α / 100`. -/
theorem pair_bounds {Q Ac α L : ℝ} (hα : 0 < α) (hL : 0 < L) (hQ : L ^ 2 ≤ Q)
    (h : |Q ^ 4 * Ac - α| ≤ α / 100) :
    0 ≤ Ac ∧ (L ^ 2) ^ 4 * Ac ≤ 101 / 100 * α := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  have hQ0 : 0 < Q := lt_of_lt_of_le hL2 hQ
  have hQ4 : 0 < Q ^ 4 := pow_pos hQ0 4
  have hA : 0 ≤ Ac := by
    by_contra hcon
    have h0 : Ac ≤ 0 := (not_le.mp hcon).le
    have h3 := mul_nonneg hQ4.le (neg_nonneg.mpr h0)
    linarith
  have h4 : (L ^ 2) ^ 4 ≤ Q ^ 4 := pow_le_pow_left₀ hL2.le hQ 4
  have h5 := mul_le_mul_of_nonneg_right h4 hA
  exact ⟨hA, by linarith⟩

/-- **The pair of the second kind at the least and at the largest distance.** From the law of
    the pair at its own squared distance `Q` between `5 α` and `10 α`, `L² ≤ Q ≤ U` with
    `L > 0`: the number is nonnegative, `(L²)⁴` times it is at most `10 α` and `U⁴` times it
    is at least `5 α`. -/
theorem stress_bounds {Q Dc α L U : ℝ} (hα : 0 < α) (hL : 0 < L) (hQ : L ^ 2 ≤ Q)
    (hQU : Q ≤ U) (hlo : 5 * α ≤ Q ^ 4 * Dc) (hhi : Q ^ 4 * Dc ≤ 10 * α) :
    0 ≤ Dc ∧ (L ^ 2) ^ 4 * Dc ≤ 10 * α ∧ 5 * α ≤ U ^ 4 * Dc := by
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  have hQ0 : 0 < Q := lt_of_lt_of_le hL2 hQ
  have hQ4 : 0 < Q ^ 4 := pow_pos hQ0 4
  have hD : 0 ≤ Dc := by
    by_contra hcon
    have h0 : Dc ≤ 0 := (not_le.mp hcon).le
    have h3 := mul_nonneg hQ4.le (neg_nonneg.mpr h0)
    linarith
  have h4 : (L ^ 2) ^ 4 ≤ Q ^ 4 := pow_le_pow_left₀ hL2.le hQ 4
  have h5 := mul_le_mul_of_nonneg_right h4 hD
  have h6 : Q ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ hQ0.le hQU 4
  have h7 := mul_le_mul_of_nonneg_right h6 hD
  exact ⟨hD, by linarith, by linarith⟩

/-- **The triple at the largest product.** From the floor of a triple at its own product
    `Px > 0` and `Px ≤ Pm`: `Fl ≤ 2 Pm Kc`. -/
theorem triple_bound {Fl Px Pm Kc : ℝ} (hFl : 0 < Fl) (hPx : 0 < Px) (hle : Px ≤ Pm)
    (h : Fl / (2 * Px) ≤ Kc) : Fl ≤ 2 * Pm * Kc := by
  have h2P : 0 < 2 * Px := by linarith
  have hK : 0 < Kc := lt_of_lt_of_le (div_pos hFl h2P) h
  rw [div_le_iff₀ h2P] at h
  have h1 := mul_le_mul_of_nonneg_right hle hK.le
  linarith

/-! ## Section 3. The comparison of the distances over tubes -/

/-- **THE COMPARISON OF THE DISTANCES WITH A HUNDREDTH OF SLACK.** For `s > 0`,
    `3 s / 2 ≤ p`, `3 s ≤ q`, `2 s ≤ r ≤ 3 s` and nonnegative `p' ≤ 101 p / 100`,
    `s' ≤ 101 s / 100`, `r' ≤ 101 r / 100`. -/
theorem excess_geometry_wide {p q r s p' s' r' : ℝ} (hs : 0 < s) (hp : 3 / 2 * s ≤ p)
    (hq : 3 * s ≤ q) (hr : 2 * s ≤ r) (hr' : r ≤ 3 * s)
    (hp'0 : 0 ≤ p') (hs'0 : 0 ≤ s') (hr'0 : 0 ≤ r')
    (hp' : p' ≤ 101 / 100 * p) (hs' : s' ≤ 101 / 100 * s) (hr'' : r' ≤ 101 / 100 * r) :
    40 * ((p' * s' * r') ^ 4) ^ 2 *
        (1 * (p ^ 8 * q ^ 8) + (101 / 100) ^ 2 * (p ^ 8 * q ^ 8 + (r ^ 8) ^ 2)) ≤
      (3 / 36864 * 23000) ^ 2 * (p ^ 8 * q ^ 8 * (r ^ 8) ^ 2 * p ^ 8) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have f2 : 256 * s ^ 8 ≤ r ^ 8 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le) hr 8
    have e : (2 * s) ^ 8 = 256 * s ^ 8 := by ring
    rw [e] at h
    exact h
  have f3 : 6561 * (s ^ 8 * r ^ 8) ≤ 256 * (p ^ 8 * q ^ 8) := by
    have hpq : 3 * (s * r) ≤ 2 * (p * q) := by
      have h1 : 3 / 2 * s * (3 * s) ≤ p * q := mul_le_mul hp hq (by linarith) hp0.le
      have h2 : s * r ≤ s * (3 * s) := mul_le_mul_of_nonneg_left hr' hs.le
      linarith [h1, h2]
    have h := pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hs.le hr0.le)) hpq 8
    have e1 : (3 * (s * r)) ^ 8 = 6561 * (s ^ 8 * r ^ 8) := by ring
    have e2 : (2 * (p * q)) ^ 8 = 256 * (p ^ 8 * q ^ 8) := by ring
    rw [e1, e2] at h
    exact h
  have hX : 0 ≤ p ^ 8 * r ^ 8 := by positivity
  have hPQ : 0 ≤ p ^ 8 * q ^ 8 := by positivity
  have hR8 : 0 ≤ r ^ 8 := by positivity
  have hM : 0 ≤ p ^ 16 * q ^ 8 * r ^ 16 := by positivity
  have g1 : p ^ 8 * r ^ 8 * (256 * s ^ 8 * (p ^ 8 * q ^ 8)) ≤
      p ^ 8 * r ^ 8 * (r ^ 8 * (p ^ 8 * q ^ 8)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f2 hPQ) hX
  have g2 : p ^ 8 * r ^ 8 * (6561 * (s ^ 8 * r ^ 8) * r ^ 8) ≤
      p ^ 8 * r ^ 8 * (256 * (p ^ 8 * q ^ 8) * r ^ 8) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f3 hR8) hX
  -- the three long distances with their hundredth
  have k1 : p' * s' ≤ 101 / 100 * p * (101 / 100 * s) :=
    mul_le_mul hp' hs' hs'0 (mul_nonneg (by norm_num) hp0.le)
  have k2 : p' * s' * r' ≤ 101 / 100 * p * (101 / 100 * s) * (101 / 100 * r) :=
    mul_le_mul k1 hr'' hr'0
      (mul_nonneg (mul_nonneg (by norm_num) hp0.le) (mul_nonneg (by norm_num) hs.le))
  have k3 : (p' * s' * r') ^ 8 ≤ (101 / 100 * p * (101 / 100 * s) * (101 / 100 * r)) ^ 8 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hp'0 hs'0) hr'0) k2 8
  have e24 : (101 / 100 * p * (101 / 100 * s) * (101 / 100 * r)) ^ 8 =
      (101 / 100 : ℝ) ^ 24 * (p * s * r) ^ 8 := by ring
  have h24 : ((101 : ℝ) / 100) ^ 24 ≤ 13 / 10 := by norm_num
  have hB0 : 0 ≤ (p * s * r) ^ 8 := by positivity
  have hXw : ((p' * s' * r') ^ 4) ^ 2 ≤ 13 / 10 * (p * s * r) ^ 8 := by
    have e8 : ((p' * s' * r') ^ 4) ^ 2 = (p' * s' * r') ^ 8 := by ring
    rw [e8]
    rw [e24] at k3
    exact k3.trans (mul_le_mul_of_nonneg_right h24 hB0)
  have hcf : (7 / 2 : ℝ) ≤ (3 / 36864 * 23000) ^ 2 := by norm_num
  have e101 : ((101 : ℝ) / 100) ^ 2 = 10201 / 10000 := by norm_num
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = (3 / 36864 * 23000) ^ 2 := ⟨_, rfl⟩
  rw [e101, ← hc2]
  rw [← hc2] at hcf
  have hBr : 0 ≤ 1 * (p ^ 8 * q ^ 8) + 10201 / 10000 * (p ^ 8 * q ^ 8 + (r ^ 8) ^ 2) := by
    positivity
  have h4 := mul_le_mul_of_nonneg_right hXw hBr
  have g3 := mul_le_mul_of_nonneg_right hcf hM
  linarith [h4, g1, g2, g3, hM]

/-- **THE COMPARISON OF THE DISTANCES OVER TUBES**, in the letters of the excess over cells:
    at `ua = p⁸`, `ub = q⁸`, `uc = r⁸`, `w = p⁸`, `P = (p' s' r')⁴`. -/
theorem tube_comparison {p q r s p' s' r' ua ub uc w P : ℝ} (hs : 0 < s)
    (hp : 3 / 2 * s ≤ p) (hq : 3 * s ≤ q) (hr : 2 * s ≤ r) (hr' : r ≤ 3 * s)
    (hp'0 : 0 ≤ p') (hs'0 : 0 ≤ s') (hr'0 : 0 ≤ r')
    (hp' : p' ≤ 101 / 100 * p) (hs' : s' ≤ 101 / 100 * s) (hr'' : r' ≤ 101 / 100 * r)
    (hua : ua = p ^ 8) (hub : ub = q ^ 8) (huc : uc = r ^ 8) (hw : w = p ^ 8)
    (hP : P = (p' * s' * r') ^ 4) :
    40 * P ^ 2 * (1 * (ua * ub) + (101 / 100) ^ 2 * (ua * ub + uc ^ 2)) ≤
      (3 / 36864 * 23000) ^ 2 * (ua * ub * uc ^ 2 * w) := by
  rw [hua, hub, huc, hw, hP]
  exact excess_geometry_wide hs hp hq hr hr' hp'0 hs'0 hr'0 hp' hs' hr''

end Bounds

end Aperanton.TubesRoundTheAxisAndTheBoundsOfTheCellPairsAndTriplesOverThem4D
