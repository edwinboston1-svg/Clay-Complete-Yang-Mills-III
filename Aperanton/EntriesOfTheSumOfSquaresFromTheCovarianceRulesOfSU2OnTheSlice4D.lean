/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovarianceOfAProductWithAWalkOfSU2ThroughFreeLinksOnTheSlice4D

/-!
# Entries of the sum of squares from the covariance rules of SU(2) on the slice

## What it binds
`su2_abs_cov_walk_le` of root 2024; `su2_abs_cov_square_le`, `su2_abs_cov_square_one_link_le`,
`su2_abs_cov_square_two_links_le` of root 2018; `su2_integral_walk_sq_le_window_rep` of root
2020; `su2_square_sq_bound` of root 2017; `spatW` of `Aperanton.BondMoveDecimation4D`;
`wilsonP` of `Aperanton.LayerBlockSplit4D`; `sliceHaar3D` of `Aperanton.LatticeGaugeModel4D`.

## The statement it supplies
With `q` the integral of the weight of the slice and `⟨f⟩` the integral of `f` against it, the
entry of two functions `X`, `H` in the sum of squares of the centred form (root 2015) is the
square of `q ⟨X H⟩ − ⟨X⟩ ⟨H⟩`. The covariance rules bound `|q ⟨X H⟩ − ⟨X⟩ ⟨H⟩|` by `ω` times
`⟨|q H − ⟨H⟩|⟩`. This module turns each rule into a ceiling of the entry,

    (q ⟨X H⟩ − ⟨X⟩ ⟨H⟩)²   ≤   ω² q³ ⟨H²⟩,     and   ≤ ω² m q⁴   when ⟨H²⟩ ≤ m q,

for SU(2) on the window `0.32956 ≤ β ≤ 0.32957`: `ω = 2 (0.5251)^{card T}` when `X` is the
character of a walk through a mutually free set `T` and `H` is free of `T`; `ω = 0.06485`,
`0.15925`, `0.41605` when `X` is the character of a square and `H` is free of its four links, of
three of them, of two of them. With no rule: `(q ⟨F H⟩ − ⟨F⟩ ⟨H⟩)² ≤ q ⟨F²⟩ · q ⟨H²⟩`. The second
moments at their upper ends: `⟨χ_g²⟩ ≤ (1 + 3 (0.2035)^{card T}) q` for a walk and
`⟨χ_p²⟩ ≤ 1.0747 q` for a square.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the entries `q G_ij − g_i g_j` of the sum of squares in
`centred_le_of_expansion_posType` (root 2026) for an index set of closed walks.

## What it proves
* `sq_integral_mul_weight_le`: `⟨f⟩² ≤ q ⟨f²⟩`.
* `sq_cov_le_mul`, `sq_cov_le_mul_of_sq_le`: the entry with no rule.
* `sq_le_of_abs_le_peel`, `sq_le_of_abs_le_peel_of_sq_le`: the entry from a rule.
* `su2_sq_cov_walk_le`, `su2_sq_cov_square_le`, `su2_sq_cov_square_one_link_le`,
  `su2_sq_cov_square_two_links_le`: the four rules as entries.
* `su2_integral_walk_sq_le_total`, `su2_integral_square_sq_le_total`: the second moments.

## From which hypotheses
The weights of the planes are continuous and not negative; the functions are continuous; for
SU(2) the sides of the slice are even (at least three for a square) and
`32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology in the section 1; SU(2) at
Wilson's weight on the window of the first rung in the section 2.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.GramEntriesFromTheRules4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksThatRepeatLinks4D (su2_integral_walk_sq_le_window_rep)
open Aperanton.SecondMomentOfAFamily4D (su2_square_sq_bound)
open Aperanton.CovarianceWithASquarePeeled4D
open Aperanton.CovarianceWithAWalk4D
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The entries for every compact group -/

section Weight

variable (G : Type*) [Group G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The weight of the slice is not negative when the weights of the planes are not. -/
theorem weight_nonneg {w : Plane4 → G → ℝ} (hw0 : ∀ p g, 0 ≤ w p g) (V : Link3D M → G) :
    0 ≤ spatW G w V := by
  unfold spatW
  exact Finset.prod_nonneg fun p _ ↦ hw0 _ _

end Weight

section General

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The square of a mean is at most the total times the mean of the square**, against the
weight of the slice. -/
theorem sq_integral_mul_weight_le {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ p g, 0 ≤ w p g) {f : (Link3D M → G) → ℝ} (hf : Continuous f) :
    (∫ V, f V * spatW G w V ∂(sliceHaar3D G M)) ^ 2 ≤
      (∫ V, spatW G w V ∂(sliceHaar3D G M)) *
        ∫ V, f V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have i1 : Integrable (fun V : Link3D M → G ↦ f V ^ 2 * spatW G w V) (sliceHaar3D G M) :=
    ((hf.pow 2).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → G ↦ f V * spatW G w V) (sliceHaar3D G M) :=
    (hf.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i3 : Integrable (fun V : Link3D M → G ↦ spatW G w V) (sliceHaar3D G M) :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ V, spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ∫ V, f V * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ V, f V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  rw [← hq, ← hb, ← hc]
  have key : ∀ s : ℝ, 0 ≤ q * (s * s) + -2 * b * s + c := by
    intro s
    have h0 : 0 ≤ ∫ V, (f V - s) ^ 2 * spatW G w V ∂(sliceHaar3D G M) :=
      integral_nonneg fun V ↦ mul_nonneg (sq_nonneg _) (weight_nonneg G hw0 V)
    have i2s : Integrable (fun V : Link3D M → G ↦ 2 * s * (f V * spatW G w V))
        (sliceHaar3D G M) := i2.const_mul (2 * s)
    have i12 : Integrable (fun V : Link3D M → G ↦
        f V ^ 2 * spatW G w V - 2 * s * (f V * spatW G w V)) (sliceHaar3D G M) := i1.sub i2s
    have i3s : Integrable (fun V : Link3D M → G ↦ s ^ 2 * spatW G w V) (sliceHaar3D G M) :=
      i3.const_mul (s ^ 2)
    have e1 : (fun V : Link3D M → G ↦ (f V - s) ^ 2 * spatW G w V) = fun V ↦
        f V ^ 2 * spatW G w V - 2 * s * (f V * spatW G w V) + s ^ 2 * spatW G w V := by
      funext V
      ring
    have e : ∫ V, (f V - s) ^ 2 * spatW G w V ∂(sliceHaar3D G M) =
        c - 2 * s * b + s ^ 2 * q := by
      rw [e1, integral_add i12 i3s, integral_sub i1 i2s, integral_const_mul,
        integral_const_mul, ← hq, ← hb, ← hc]
    have e2 : q * (s * s) + -2 * b * s + c = c - 2 * s * b + s ^ 2 * q := by ring
    rw [e2, ← e]
    exact h0
  have hd := discrim_le_zero key
  have e3 : discrim q (-2 * b) c = 4 * (b ^ 2 - q * c) := by
    rw [discrim]
    ring
  rw [e3] at hd
  linarith

/-- **The entry with no rule.** The square of `q ⟨F H⟩ − ⟨F⟩ ⟨H⟩` is at most `q ⟨F²⟩` times
`q ⟨H²⟩`. -/
theorem sq_cov_le_mul {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ p g, 0 ≤ w p g) {F H : (Link3D M → G) → ℝ} (hFc : Continuous F)
    (hHc : Continuous H) :
    ((∫ V, spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
        (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, H V * spatW G w V ∂(sliceHaar3D G M)) ^ 2 ≤
      ((∫ V, spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, F V ^ 2 * spatW G w V ∂(sliceHaar3D G M)) *
        ((∫ V, spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M)) := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have iF2 : Integrable (fun V : Link3D M → G ↦ F V ^ 2 * spatW G w V) (sliceHaar3D G M) :=
    ((hFc.pow 2).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iH2 : Integrable (fun V : Link3D M → G ↦ H V ^ 2 * spatW G w V) (sliceHaar3D G M) :=
    ((hHc.pow 2).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iFH : Integrable (fun V : Link3D M → G ↦ F V * H V * spatW G w V)
      (sliceHaar3D G M) :=
    ((hFc.mul hHc).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iF : Integrable (fun V : Link3D M → G ↦ F V * spatW G w V) (sliceHaar3D G M) :=
    (hFc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iH : Integrable (fun V : Link3D M → G ↦ H V * spatW G w V) (sliceHaar3D G M) :=
    (hHc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF1 := sq_integral_mul_weight_le G hw hw0 hFc
  have hH1 := sq_integral_mul_weight_le G hw hw0 hHc
  have key0 : ∀ s : ℝ,
      (∫ V, (F V + s * H V) * spatW G w V ∂(sliceHaar3D G M)) ^ 2 ≤
        (∫ V, spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, (F V + s * H V) ^ 2 * spatW G w V ∂(sliceHaar3D G M) := fun s ↦
    sq_integral_mul_weight_le G hw hw0 (hFc.add (continuous_const.mul hHc))
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ V, spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ V, F V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = ∫ V, F V * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ∫ V, H V * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  rw [← hq, ← ha, ← hf] at hF1
  rw [← hq, ← hc, ← hh] at hH1
  rw [← hq, ← ha, ← hc, ← hm, ← hf, ← hh]
  have key : ∀ s : ℝ,
      0 ≤ (q * c - h ^ 2) * (s * s) + 2 * (q * m - f * h) * s + (q * a - f ^ 2) := by
    intro s
    have h0 := key0 s
    have iHs : Integrable (fun V : Link3D M → G ↦ s * (H V * spatW G w V))
        (sliceHaar3D G M) := iH.const_mul s
    have iFHs : Integrable (fun V : Link3D M → G ↦ 2 * s * (F V * H V * spatW G w V))
        (sliceHaar3D G M) := iFH.const_mul (2 * s)
    have iH2s : Integrable (fun V : Link3D M → G ↦ s ^ 2 * (H V ^ 2 * spatW G w V))
        (sliceHaar3D G M) := iH2.const_mul (s ^ 2)
    have iA : Integrable (fun V : Link3D M → G ↦
        F V ^ 2 * spatW G w V + 2 * s * (F V * H V * spatW G w V)) (sliceHaar3D G M) :=
      iF2.add iFHs
    have e1 : (fun V : Link3D M → G ↦ (F V + s * H V) * spatW G w V) = fun V ↦
        F V * spatW G w V + s * (H V * spatW G w V) := by
      funext V
      ring
    have e2 : (fun V : Link3D M → G ↦ (F V + s * H V) ^ 2 * spatW G w V) = fun V ↦
        F V ^ 2 * spatW G w V + 2 * s * (F V * H V * spatW G w V) +
          s ^ 2 * (H V ^ 2 * spatW G w V) := by
      funext V
      ring
    rw [e1, e2, integral_add iF iHs, integral_add iA iH2s, integral_add iF2 iFHs,
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← hq, ← ha, ← hc, ← hm, ← hf, ← hh] at h0
    nlinarith [h0]
  have hd := discrim_le_zero key
  have e3 : discrim (q * c - h ^ 2) (2 * (q * m - f * h)) (q * a - f ^ 2) =
      4 * ((q * m - f * h) ^ 2 - (q * c - h ^ 2) * (q * a - f ^ 2)) := by
    rw [discrim]
    ring
  rw [e3] at hd
  have h1 : (q * c - h ^ 2) * (q * a - f ^ 2) ≤ q * c * (q * a) :=
    mul_le_mul (by linarith [sq_nonneg h]) (by linarith [sq_nonneg f]) (by linarith)
      (by linarith [sq_nonneg h])
  nlinarith [hd, h1]

/-- **The entry with no rule, in the units of the total.** If `⟨F²⟩ ≤ m₁ q` and
`⟨H²⟩ ≤ m₂ q`, the square of `q ⟨F H⟩ − ⟨F⟩ ⟨H⟩` is at most `m₁ m₂ q⁴`. -/
theorem sq_cov_le_mul_of_sq_le {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ p g, 0 ≤ w p g) {F H : (Link3D M → G) → ℝ} (hFc : Continuous F)
    (hHc : Continuous H) {m₁ m₂ : ℝ}
    (h1 : ∫ V, F V ^ 2 * spatW G w V ∂(sliceHaar3D G M) ≤
      m₁ * ∫ V, spatW G w V ∂(sliceHaar3D G M))
    (h2 : ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M) ≤
      m₂ * ∫ V, spatW G w V ∂(sliceHaar3D G M)) :
    ((∫ V, spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
        (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, H V * spatW G w V ∂(sliceHaar3D G M)) ^ 2 ≤
      m₁ * m₂ * (∫ V, spatW G w V ∂(sliceHaar3D G M)) ^ 4 := by
  have h0 := sq_cov_le_mul G hw hw0 hFc hHc
  have hq0 : 0 ≤ ∫ V, spatW G w V ∂(sliceHaar3D G M) :=
    integral_nonneg fun V ↦ weight_nonneg G hw0 V
  have hc0 : 0 ≤ ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M) :=
    integral_nonneg fun V ↦ mul_nonneg (sq_nonneg _) (weight_nonneg G hw0 V)
  have ha0 : 0 ≤ ∫ V, F V ^ 2 * spatW G w V ∂(sliceHaar3D G M) :=
    integral_nonneg fun V ↦ mul_nonneg (sq_nonneg _) (weight_nonneg G hw0 V)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ V, spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ V, F V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  rw [← hq, ← ha, ← hc] at h0
  rw [← hq, ← ha] at h1
  rw [← hq, ← hc] at h2
  rw [← hq] at hq0 ⊢
  rw [← hc] at hc0
  rw [← ha] at ha0
  have h3 : q * a * (q * c) ≤ q * (m₁ * q) * (q * (m₂ * q)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hq0) (mul_le_mul_of_nonneg_left h2 hq0)
      (mul_nonneg hq0 hc0) (mul_nonneg hq0 (le_trans ha0 h1))
  have e : q * (m₁ * q) * (q * (m₂ * q)) = m₁ * m₂ * q ^ 4 := by ring
  rw [e] at h3
  exact h0.trans h3

/-- **The entry from a rule.** If `|A| ≤ ω ⟨|q H − ⟨H⟩|⟩`, then `A² ≤ ω² q³ ⟨H²⟩`. -/
theorem sq_le_of_abs_le_peel {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ p g, 0 ≤ w p g) {H : (Link3D M → G) → ℝ} (hHc : Continuous H) {A ω : ℝ}
    (hA : |A| ≤ ω * ∫ V, |(∫ V, spatW G w V ∂(sliceHaar3D G M)) * H V -
        ∫ V, H V * spatW G w V ∂(sliceHaar3D G M)| * spatW G w V ∂(sliceHaar3D G M)) :
    A ^ 2 ≤ ω ^ 2 * ((∫ V, spatW G w V ∂(sliceHaar3D G M)) ^ 3 *
      ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M)) := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have iH2 : Integrable (fun V : Link3D M → G ↦ H V ^ 2 * spatW G w V) (sliceHaar3D G M) :=
    ((hHc.pow 2).mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iH : Integrable (fun V : Link3D M → G ↦ H V * spatW G w V) (sliceHaar3D G M) :=
    (hHc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iW : Integrable (fun V : Link3D M → G ↦ spatW G w V) (sliceHaar3D G M) :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq0 : 0 ≤ ∫ V, spatW G w V ∂(sliceHaar3D G M) :=
    integral_nonneg fun V ↦ weight_nonneg G hw0 V
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ V, spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ∫ V, H V * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  rw [← hq, ← hh] at hA
  rw [← hq] at hq0 ⊢
  rw [← hc]
  have hJ0 : 0 ≤ ∫ V, |q * H V - h| * spatW G w V ∂(sliceHaar3D G M) :=
    integral_nonneg fun V ↦ mul_nonneg (abs_nonneg _) (weight_nonneg G hw0 V)
  have hcs := sq_integral_mul_weight_le G hw hw0 (f := fun V : Link3D M → G ↦ |q * H V - h|)
    (continuous_abs.comp ((continuous_const.mul hHc).sub continuous_const))
  have iHq : Integrable (fun V : Link3D M → G ↦ q ^ 2 * (H V ^ 2 * spatW G w V))
      (sliceHaar3D G M) := iH2.const_mul (q ^ 2)
  have iHh : Integrable (fun V : Link3D M → G ↦ 2 * q * h * (H V * spatW G w V))
      (sliceHaar3D G M) := iH.const_mul (2 * q * h)
  have iWh : Integrable (fun V : Link3D M → G ↦ h ^ 2 * spatW G w V) (sliceHaar3D G M) :=
    iW.const_mul (h ^ 2)
  have iA : Integrable (fun V : Link3D M → G ↦
      q ^ 2 * (H V ^ 2 * spatW G w V) - 2 * q * h * (H V * spatW G w V))
      (sliceHaar3D G M) := iHq.sub iHh
  have e1 : (fun V : Link3D M → G ↦ |q * H V - h| ^ 2 * spatW G w V) = fun V ↦
      q ^ 2 * (H V ^ 2 * spatW G w V) - 2 * q * h * (H V * spatW G w V) +
        h ^ 2 * spatW G w V := by
    funext V
    rw [sq_abs]
    ring
  rw [← hq, e1, integral_add iA iWh, integral_sub iHq iHh, integral_const_mul,
    integral_const_mul, integral_const_mul, ← hq, ← hh, ← hc] at hcs
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ V, |q * H V - h| * spatW G w V ∂(sliceHaar3D G M) :=
    ⟨_, rfl⟩
  rw [← hJ] at hA hJ0 hcs
  have h1 : A ^ 2 ≤ (ω * J) ^ 2 := by
    rw [← sq_abs A]
    exact pow_le_pow_left₀ (abs_nonneg A) hA 2
  have h2 : J ^ 2 ≤ q ^ 3 * c := by nlinarith [hcs, mul_nonneg (mul_nonneg hq0 hq0) (sq_nonneg h)]
  calc A ^ 2 ≤ (ω * J) ^ 2 := h1
    _ = ω ^ 2 * J ^ 2 := by ring
    _ ≤ ω ^ 2 * (q ^ 3 * c) := mul_le_mul_of_nonneg_left h2 (sq_nonneg ω)

/-- **The entry from a rule, in the units of the total.** If `|A| ≤ ω ⟨|q H − ⟨H⟩|⟩` and
`⟨H²⟩ ≤ m q`, then `A² ≤ ω² m q⁴`. -/
theorem sq_le_of_abs_le_peel_of_sq_le {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hw0 : ∀ p g, 0 ≤ w p g) {H : (Link3D M → G) → ℝ} (hHc : Continuous H) {A ω m : ℝ}
    (hA : |A| ≤ ω * ∫ V, |(∫ V, spatW G w V ∂(sliceHaar3D G M)) * H V -
        ∫ V, H V * spatW G w V ∂(sliceHaar3D G M)| * spatW G w V ∂(sliceHaar3D G M))
    (hm : ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M) ≤
      m * ∫ V, spatW G w V ∂(sliceHaar3D G M)) :
    A ^ 2 ≤ ω ^ 2 * m * (∫ V, spatW G w V ∂(sliceHaar3D G M)) ^ 4 := by
  have h0 := sq_le_of_abs_le_peel G hw hw0 hHc hA
  have hq0 : 0 ≤ ∫ V, spatW G w V ∂(sliceHaar3D G M) :=
    integral_nonneg fun V ↦ weight_nonneg G hw0 V
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ V, spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  rw [← hq] at h0 hm hq0 ⊢
  have h3 : ω ^ 2 * (q ^ 3 * ∫ V, H V ^ 2 * spatW G w V ∂(sliceHaar3D G M)) ≤
      ω ^ 2 * (q ^ 3 * (m * q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (pow_nonneg hq0 3)) (sq_nonneg ω)
  have e : ω ^ 2 * (q ^ 3 * (m * q)) = ω ^ 2 * m * q ^ 4 := by ring
  rw [e] at h3
  exact h0.trans h3

end General

/-! ## Section 2. SU(2) on the window of the first rung -/

section SU2

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The entry of a walk through free links.** For a walk `g` whose links in the mutually free
set `T` are different and that holds every link of `T`, and a continuous `H` free of `T`: the
square of `q ⟨χ_g H⟩ − ⟨χ_g⟩ ⟨H⟩` is at most `(2 (0.5251) ^ card T)² q³ ⟨H²⟩`. -/
theorem su2_sq_cov_walk_le (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {H : (Link3D M → SU2Group) → ℝ} (hHc : Continuous H)
    (hH : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (walkVal g V) * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (walkVal g V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      (2 * (5251 / 10000) ^ T.card) ^ 2 *
        ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 3 *
          ∫ V, H V ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have h := su2_abs_cov_walk_le hM hβ1 hβ2 hT hnd hTg (F := fun _ ↦ 1) continuous_const hHc
    (fun _ _ _ _ ↦ rfl) hH
  simp only [mul_one, one_mul] at h
  exact sq_le_of_abs_le_peel SU2Group (fun q ↦ continuous_wilsonP β q)
    (fun p x ↦ (wilsonP_pos β p x).le) hHc h

/-- **The entry of a square, the other function off it.** For a square `p` and a continuous `H`
free of its four links: the square of `q ⟨χ_p H⟩ − ⟨χ_p⟩ ⟨H⟩` is at most
`(0.06485)² q³ ⟨H²⟩`. -/
theorem su2_sq_cov_square_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {H : (Link3D M → SU2Group) → ℝ} (hHc : Continuous H)
    (hH : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      (6485 / 100000) ^ 2 *
        ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 3 *
          ∫ V, H V ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have h := su2_abs_cov_square_le hM hM3 hβ1 hβ2 p (F := fun _ ↦ 1) continuous_const hHc
    (fun _ _ _ _ ↦ rfl) hH
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero] at h
  exact sq_le_of_abs_le_peel SU2Group (fun q ↦ continuous_wilsonP β q)
    (fun p x ↦ (wilsonP_pos β p x).le) hHc h

/-- **The entry of a square, the other function on one of its links.** For a square `p`, one of
its links `j` and a continuous `H` free of the three other links: the square of
`q ⟨χ_p H⟩ − ⟨χ_p⟩ ⟨H⟩` is at most `(0.15925)² q³ ⟨H²⟩`. -/
theorem su2_sq_cov_square_one_link_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (j : Fin 4)
    {H : (Link3D M → SU2Group) → ℝ} (hHc : Continuous H)
    (hH : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V (plaqLinks3D p i) x) = H V) :
    ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      (15925 / 100000) ^ 2 *
        ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 3 *
          ∫ V, H V ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have h := su2_abs_cov_square_one_link_le hM hM3 hβ1 hβ2 p j (F := fun _ ↦ 1)
    continuous_const hHc (fun _ _ _ _ ↦ rfl) hH
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero] at h
  exact sq_le_of_abs_le_peel SU2Group (fun q ↦ continuous_wilsonP β q)
    (fun p x ↦ (wilsonP_pos β p x).le) hHc h

/-- **The entry of a square, the other function on two of its links.** For a square `p`, two
of its links and a continuous `H` free of the two other links: the square of
`q ⟨χ_p H⟩ − ⟨χ_p⟩ ⟨H⟩` is at most `(0.41605)² q³ ⟨H²⟩`. -/
theorem su2_sq_cov_square_two_links_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) {H : (Link3D M → SU2Group) → ℝ} (hHc : Continuous H)
    (hH : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V (plaqLinks3D p i) x) = H V) :
    ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      (41605 / 100000) ^ 2 *
        ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 3 *
          ∫ V, H V ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) := by
  have h := su2_abs_cov_square_two_links_le hM hM3 hβ1 hβ2 p hj (F := fun _ ↦ 1)
    continuous_const hHc (fun _ _ _ _ _ ↦ rfl) hH
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero] at h
  exact sq_le_of_abs_le_peel SU2Group (fun q ↦ continuous_wilsonP β q)
    (fun p x ↦ (wilsonP_pos β p x).le) hHc h

/-- **The second moment of a walk through free links, against the whole weight**: at most
`1 + 3 (0.2035) ^ card T` times the total. -/
theorem su2_integral_walk_sq_le_total (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (2035 / 10000) ^ T.card) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := su2_integral_walk_sq_le_window_rep hM hβ1 hβ2 hT hnd hTg (Φ := fun _ ↦ 1)
    continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  simpa only [mul_one, one_mul] using h

/-- **The second moment of a square, against the whole weight**: at most `1.0747` times the
total. -/
theorem su2_integral_square_sq_le_total (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) :
    ∫ V, χ (plaquetteHolonomy3D V p) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      10747 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := su2_square_sq_bound hM hM3 hβ1 hβ2 p (fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl)
  simpa only [mul_one, one_mul] using h

end SU2

end

end Aperanton.GramEntriesFromTheRules4D
