/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RungOrbitUnboundedCold4D

/-!
# The last cold coupling shadows the inverse flow of the entry box
(`Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D`, `SHF1` to `SHF10`)

The matching form of the flow (roots 1083, 1087, 1139) asks its clauses along the last cold
schedule, which is an unknown of the problem: the slope of the box test on a window about the last
cold coupling of every rung, and the window. Here both are derived at every rung from ONE box, the
entry box, and a matching stated above a threshold.

Couplings of the rung `k` are read in the BASE COORDINATE: `β = R^[k] x`, with `R` the inverse
step (from the coarse coupling to the fine one) and `x` a coupling of the entry box. The matching
then compares functions on one fixed half-line `[X, ∞)`, and no constant shrinks from rung to
rung.

## What it binds

`swapDefect4D`, `lastColdOf`, `lastColdOf_bar`, `hot_above_lastColdOf`, `UnboundedCold`,
`unboundedCold_of_dyadic_tendsto`.

## What it proves

1. **`SHF1`, `SHF2` (`abs_sub_base_le_sum`, `abs_sub_base_increment_le_sum`).** One-step bounds of
   the matching error in the base coordinate, and of its increments, add up along the rungs.
2. **`SHF3` (`lastCold_shadows_inverse_flow`).** THE SHADOWING. Let `Lc k` be the last point at
   which `B k` is at the bar (`B k (Lc k) = bar`, above it `B k > bar`). If `B 0` rises with the
   slope `κ₀` on the window of half-width `w₀` about `Lc 0` and stays above `bar + η₀` beyond it,
   and the matching errors add up to `Δ < min (κ₀ t) η₀` on `[X, ∞)`, `X ≤ Lc 0 - w₀`, `t ≤ w₀`,
   then for every `k` there is `x` with `|x - Lc 0| ≤ t` and `R^[k] x = Lc k`.
3. **`SHF4` (`slope_at_every_rung_of_shadowing`).** If moreover the iterates of `R` are
   bi-Lipschitz on `[X, ∞)` with the constants `c_lo`, `c_hi` and the increments of the matching
   errors add up to `E ≤ κ₀`, then `B k` rises with the slope `(κ₀ - E) / c_hi` on the window of
   half-width `c_lo (w₀ - t)` about `Lc k`, at every `k`.
4. **`SHF5` (`one_step_preimage_near_lastCold`).** `Lc (k + 1) = R y` with
   `|y - Lc k| ≤ 2 c_hi t`: the window clause.
5. **`SHF6`, `SHF7` (`iterate_ge_of_step`, `lastCold_ge_of_shadowing`).** If `R` raises every
   coupling above `X` by at least `c`, then `Lc 0 - t + c k ≤ Lc k`.
6. **`SHF8` (`unboundedCold_of_entry_box_and_matching`).** For the swap defect of a compact
   connected simple group on the sides `2 ^ k M₁`: the entry box `M₁` with a clean crossing above
   the threshold and the matching above the threshold give unbounded cold.
7. **`SHF9` (`slope_and_window_at_every_rung_of_entry_box`).** In the same setting with the
   bi-Lipschitz iterates and the increments of the matching errors: the slope clause
   `κ |β - β'| ≤ |A β - A β'|` on a window of fixed half-width about the last cold coupling of
   every rung, and the window clause for every left inverse `S` of the step.
8. **`SHF10` (`shadowing_hypotheses_inhabited`).** The hypotheses of `SHF3` hold together at
   `B k β = β - k`, `R y = y + 1`.

## Its strength

`SHF1` to `SHF7` are statements on real functions. `SHF8`, `SHF9` take the entry box and the
matching as hypotheses: the clean crossing of one box above the threshold, the matching of the
box tests of consecutive rungs above the threshold, and the bounds on the iterates of the inverse
step. None of the three is derived here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D

noncomputable section

/-! ## Section 1. The matching in the base coordinate -/

/-- **`SHF1` (`abs_sub_base_le_sum`).** One-step bounds of the matching error in the base
    coordinate add up: `|B k (R^[k] x) - B 0 x| ≤ ∑ j < k, δ j`. -/
theorem abs_sub_base_le_sum {B : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {X : ℝ} {δ : ℕ → ℝ}
    (hmatch : ∀ k x, X ≤ x → |B (k + 1) (R^[k + 1] x) - B k (R^[k] x)| ≤ δ k) :
    ∀ k x, X ≤ x → |B k (R^[k] x) - B 0 x| ≤ ∑ j ∈ Finset.range k, δ j := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [Finset.sum_range_succ]
    have h1 := abs_le.mp (ih x hx)
    have h2 := abs_le.mp (hmatch k x hx)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`SHF2` (`abs_sub_base_increment_le_sum`).** One-step bounds of the increments of the
    matching error in the base coordinate add up. -/
theorem abs_sub_base_increment_le_sum {B : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {X : ℝ} {ε : ℕ → ℝ}
    (hlip : ∀ k x' x, X ≤ x' → x' ≤ x →
      |(B (k + 1) (R^[k + 1] x) - B k (R^[k] x)) -
        (B (k + 1) (R^[k + 1] x') - B k (R^[k] x'))| ≤ ε k * (x - x')) :
    ∀ k x' x, X ≤ x' → x' ≤ x →
      |(B k (R^[k] x) - B 0 x) - (B k (R^[k] x') - B 0 x')| ≤
        (∑ j ∈ Finset.range k, ε j) * (x - x') := by
  intro k
  induction k with
  | zero =>
    intro x' x _ _
    simp
  | succ k ih =>
    intro x' x hx' hxx
    rw [Finset.sum_range_succ, add_mul]
    have h1 := abs_le.mp (ih x' x hx' hxx)
    have h2 := abs_le.mp (hlip k x' x hx' hxx)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Section 2. The shadowing -/

/-- **`SHF3` (`lastCold_shadows_inverse_flow`).** THE SHADOWING: the last point of the rung `k`
    at the bar is the `k`-fold inverse flow of a base coupling within `t` of the last point of
    the base rung at the bar. -/
theorem lastCold_shadows_inverse_flow {B : ℕ → ℝ → ℝ} {Lc : ℕ → ℝ} {R : ℝ → ℝ}
    {bar X w₀ κ₀ η₀ t Δ : ℝ} {δ : ℕ → ℝ}
    (hbar : ∀ k, B k (Lc k) = bar) (hhot : ∀ k β, Lc k < β → bar < B k β)
    (hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x)
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ Lc 0 - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, Lc 0 - w₀ ≤ x' → x' ≤ x → x ≤ Lc 0 + w₀ →
      κ₀ * (x - x') ≤ B 0 x - B 0 x')
    (hmargin0 : ∀ x, Lc 0 + w₀ ≤ x → bar + η₀ ≤ B 0 x)
    (hmatch : ∀ k x, X ≤ x → |B (k + 1) (R^[k + 1] x) - B k (R^[k] x)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    ∀ k, ∃ x, |x - Lc 0| ≤ t ∧ R^[k] x = Lc k := by
  intro k
  have hB0a : B 0 (Lc 0) = bar := hbar 0
  have hD : ∀ x, X ≤ x → |B k (R^[k] x) - B 0 x| ≤ Δ := fun x hx ↦
    (abs_sub_base_le_sum hmatch k x hx).trans (hΔ k)
  -- the point `Lc 0 - t` is below the bar at the depth `k`
  have hXat : X ≤ Lc 0 - t := by linarith
  have hlow : B k (R^[k] (Lc 0 - t)) < bar := by
    have h1 := hslope0 (Lc 0 - t) (Lc 0) (by linarith) (by linarith) (by linarith)
    have h2 := (abs_le.mp (hD (Lc 0 - t) hXat)).2
    have h3 : Lc 0 - (Lc 0 - t) = t := by ring
    rw [h3, hB0a] at h1
    linarith
  have hle : R^[k] (Lc 0 - t) ≤ Lc k := by
    by_contra hcon
    have := hhot k _ (not_le.mp hcon)
    linarith
  -- a preimage of the last point at the bar
  have hXle : R^[k] X ≤ R^[k] (Lc 0 - t) := by
    rcases eq_or_lt_of_le hXat with h | h
    · rw [h]
    · exact (hstrict k X (Lc 0 - t) le_rfl h).le
  obtain ⟨x, hxX, hxL⟩ := hsurj k (Lc k) (hXle.trans hle)
  refine ⟨x, ?_, hxL⟩
  have hDx : B k (R^[k] x) = bar := by rw [hxL]; exact hbar k
  rw [abs_le]
  constructor
  · by_contra hcon
    have hlt : x < Lc 0 - t := by linarith [not_le.mp hcon]
    have hlt' := hstrict k x (Lc 0 - t) hxX hlt
    rw [hxL] at hlt'
    linarith
  · by_contra hcon
    have hgt : Lc 0 + t < x := by linarith [not_le.mp hcon]
    have h2 := (abs_le.mp (hD x hxX)).1
    rw [hDx] at h2
    rcases le_or_gt x (Lc 0 + w₀) with hin | hout
    · have h1 := hslope0 (Lc 0) x (by linarith) (by linarith) hin
      rw [hB0a] at h1
      have h4 : κ₀ * t < κ₀ * (x - Lc 0) := mul_lt_mul_of_pos_left (by linarith) hκ₀
      linarith
    · have h1 := hmargin0 x hout.le
      linarith

/-- **`SHF4` (`slope_at_every_rung_of_shadowing`).** The slope clause at every rung, with
    constants that do not depend on the rung. -/
theorem slope_at_every_rung_of_shadowing {B : ℕ → ℝ → ℝ} {Lc : ℕ → ℝ} {R : ℝ → ℝ}
    {bar X w₀ κ₀ η₀ t Δ E c_lo c_hi : ℝ} {δ ε : ℕ → ℝ}
    (hbar : ∀ k, B k (Lc k) = bar) (hhot : ∀ k β, Lc k < β → bar < B k β)
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ k x' x, X ≤ x' → x' ≤ x → c_lo * (x - x') ≤ R^[k] x - R^[k] x')
    (hhi : ∀ k x' x, X ≤ x' → x' ≤ x → R^[k] x - R^[k] x' ≤ c_hi * (x - x'))
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ Lc 0 - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, Lc 0 - w₀ ≤ x' → x' ≤ x → x ≤ Lc 0 + w₀ →
      κ₀ * (x - x') ≤ B 0 x - B 0 x')
    (hmargin0 : ∀ x, Lc 0 + w₀ ≤ x → bar + η₀ ≤ B 0 x)
    (hmatch : ∀ k x, X ≤ x → |B (k + 1) (R^[k + 1] x) - B k (R^[k] x)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀)
    (hlip : ∀ k x' x, X ≤ x' → x' ≤ x →
      |(B (k + 1) (R^[k + 1] x) - B k (R^[k] x)) -
        (B (k + 1) (R^[k + 1] x') - B k (R^[k] x'))| ≤ ε k * (x - x'))
    (hE : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E) (hEκ : E ≤ κ₀) :
    ∀ k β' β, |β' - Lc k| ≤ c_lo * (w₀ - t) → |β - Lc k| ≤ c_lo * (w₀ - t) → β' ≤ β →
      (κ₀ - E) / c_hi * (β - β') ≤ B k β - B k β' := by
  have hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x := fun k x' x hx' hlt ↦ by
    have h := hlo k x' x hx' hlt.le
    have hpos : 0 < c_lo * (x - x') := mul_pos hc_lo (sub_pos.mpr hlt)
    linarith
  intro k β' β hβ' hβ hle
  obtain ⟨xk, hxk, hxkL⟩ := lastCold_shadows_inverse_flow hbar hhot hstrict hsurj hX ht0 ht hκ₀
    hslope0 hmargin0 hmatch hΔ hΔκ hΔη k
  have hxk' := abs_le.mp hxk
  have hXxk : X ≤ xk := by linarith
  -- the window lies in the range of the `k`-fold inverse flow
  have hrange : R^[k] X ≤ Lc k - c_lo * (w₀ - t) := by
    have h := hlo k X xk le_rfl hXxk
    rw [hxkL] at h
    have h2 : c_lo * (w₀ - t) ≤ c_lo * (xk - X) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_lo.le
    linarith
  have hpre : ∀ b, |b - Lc k| ≤ c_lo * (w₀ - t) →
      ∃ x, X ≤ x ∧ R^[k] x = b ∧ |x - Lc 0| ≤ w₀ := by
    intro b hb
    have hb' := abs_le.mp hb
    obtain ⟨x, hxX, hxb⟩ := hsurj k b (by linarith)
    refine ⟨x, hxX, hxb, ?_⟩
    have hdist : |x - xk| ≤ w₀ - t := by
      rw [abs_le]
      constructor
      · by_contra hcon
        have hlt : x - xk < -(w₀ - t) := not_le.mp hcon
        have h := hlo k x xk hxX (by linarith)
        rw [hxkL, hxb] at h
        have h2 : c_lo * (w₀ - t) < c_lo * (xk - x) :=
          mul_lt_mul_of_pos_left (by linarith) hc_lo
        linarith
      · by_contra hcon
        have hlt : w₀ - t < x - xk := not_le.mp hcon
        have h := hlo k xk x hXxk (by linarith)
        rw [hxkL, hxb] at h
        have h2 : c_lo * (w₀ - t) < c_lo * (x - xk) :=
          mul_lt_mul_of_pos_left hlt hc_lo
        linarith
    have hd := abs_le.mp hdist
    rw [abs_le]
    constructor <;> linarith [hd.1, hd.2, hxk'.1, hxk'.2]
  obtain ⟨x', hx'X, hx'b, hx'a⟩ := hpre β' hβ'
  obtain ⟨x, hxX, hxb, hxa⟩ := hpre β hβ
  have hord : x' ≤ x := by
    by_contra hcon
    have h := hstrict k x x' hxX (not_le.mp hcon)
    rw [hxb, hx'b] at h
    linarith
  have hx'a' := abs_le.mp hx'a
  have hxa' := abs_le.mp hxa
  have h0 := hslope0 x' x (by linarith) hord (by linarith)
  have hinc := abs_le.mp (abs_sub_base_increment_le_sum hlip k x' x hx'X hord)
  have hxx : 0 ≤ x - x' := sub_nonneg.mpr hord
  have h5 : (∑ j ∈ Finset.range k, ε j) * (x - x') ≤ E * (x - x') :=
    mul_le_mul_of_nonneg_right (hE k) hxx
  have hDdiff : (κ₀ - E) * (x - x') ≤ B k (R^[k] x) - B k (R^[k] x') := by
    have hexp : (κ₀ - E) * (x - x') = κ₀ * (x - x') - E * (x - x') := by ring
    rw [hexp]
    linarith [hinc.1, h0, h5]
  have hβdiff := hhi k x' x hx'X hord
  rw [hxb, hx'b] at hβdiff hDdiff
  have hκE : 0 ≤ κ₀ - E := by linarith
  have hc : c_hi ≠ 0 := hc_hi.ne'
  calc (κ₀ - E) / c_hi * (β - β') ≤ (κ₀ - E) / c_hi * (c_hi * (x - x')) :=
        mul_le_mul_of_nonneg_left hβdiff (div_nonneg hκE hc_hi.le)
    _ = (κ₀ - E) * (x - x') := by field_simp
    _ ≤ B k β - B k β' := hDdiff

/-- **`SHF5` (`one_step_preimage_near_lastCold`).** THE WINDOW CLAUSE: the last point of the rung
    `k + 1` at the bar is the inverse step of a point within `2 c_hi t` of the last point of the
    rung `k` at the bar. -/
theorem one_step_preimage_near_lastCold {B : ℕ → ℝ → ℝ} {Lc : ℕ → ℝ} {R : ℝ → ℝ}
    {bar X w₀ κ₀ η₀ t Δ c_lo c_hi : ℝ} {δ : ℕ → ℝ}
    (hbar : ∀ k, B k (Lc k) = bar) (hhot : ∀ k β, Lc k < β → bar < B k β)
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ k x' x, X ≤ x' → x' ≤ x → c_lo * (x - x') ≤ R^[k] x - R^[k] x')
    (hhi : ∀ k x' x, X ≤ x' → x' ≤ x → R^[k] x - R^[k] x' ≤ c_hi * (x - x'))
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ Lc 0 - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, Lc 0 - w₀ ≤ x' → x' ≤ x → x ≤ Lc 0 + w₀ →
      κ₀ * (x - x') ≤ B 0 x - B 0 x')
    (hmargin0 : ∀ x, Lc 0 + w₀ ≤ x → bar + η₀ ≤ B 0 x)
    (hmatch : ∀ k x, X ≤ x → |B (k + 1) (R^[k + 1] x) - B k (R^[k] x)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    ∀ k, ∃ x, X ≤ x ∧ R^[k + 1] x = Lc (k + 1) ∧ |R^[k] x - Lc k| ≤ c_hi * (2 * t) := by
  have hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x := fun k x' x hx' hlt ↦ by
    have h := hlo k x' x hx' hlt.le
    have hpos : 0 < c_lo * (x - x') := mul_pos hc_lo (sub_pos.mpr hlt)
    linarith
  intro k
  obtain ⟨xk, hxk, hxkL⟩ := lastCold_shadows_inverse_flow hbar hhot hstrict hsurj hX ht0 ht hκ₀
    hslope0 hmargin0 hmatch hΔ hΔκ hΔη k
  obtain ⟨xs, hxs, hxsL⟩ := lastCold_shadows_inverse_flow hbar hhot hstrict hsurj hX ht0 ht hκ₀
    hslope0 hmargin0 hmatch hΔ hΔκ hΔη (k + 1)
  have hxk' := abs_le.mp hxk
  have hxs' := abs_le.mp hxs
  have hXxk : X ≤ xk := by linarith
  have hXxs : X ≤ xs := by linarith
  refine ⟨xs, hXxs, hxsL, ?_⟩
  rw [← hxkL, abs_le]
  rcases le_total xk xs with hle | hle
  · have h1 := hlo k xk xs hXxk hle
    have h2 := hhi k xk xs hXxk hle
    have h3 : 0 ≤ c_lo * (xs - xk) := mul_nonneg hc_lo.le (sub_nonneg.mpr hle)
    have h4 : c_hi * (xs - xk) ≤ c_hi * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_hi.le
    have h5 : 0 ≤ c_hi * (2 * t) := by positivity
    constructor <;> linarith
  · have h1 := hlo k xs xk hXxs hle
    have h2 := hhi k xs xk hXxs hle
    have h3 : 0 ≤ c_lo * (xk - xs) := mul_nonneg hc_lo.le (sub_nonneg.mpr hle)
    have h4 : c_hi * (xk - xs) ≤ c_hi * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hc_hi.le
    have h5 : 0 ≤ c_hi * (2 * t) := by positivity
    constructor <;> linarith

/-! ## Section 3. The growth -/

/-- **`SHF6` (`iterate_ge_of_step`).** A step that raises every point above `X` by at least
    `c ≥ 0` raises it by at least `c k` in `k` steps. -/
theorem iterate_ge_of_step {R : ℝ → ℝ} {X c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ y, X ≤ y → y + c ≤ R y) :
    ∀ (k : ℕ) (x : ℝ), X ≤ x → x + c * (k : ℝ) ≤ R^[k] x := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have h1 := ih x hx
    have h2 : X ≤ R^[k] x := by
      have : 0 ≤ c * (k : ℝ) := mul_nonneg hc (Nat.cast_nonneg k)
      linarith
    have h3 := hstep _ h2
    push_cast
    linarith

/-- **`SHF7` (`lastCold_ge_of_shadowing`).** Under the shadowing, with a step that raises every
    point above `X` by at least `c ≥ 0`: `Lc 0 - t + c k ≤ Lc k`. -/
theorem lastCold_ge_of_shadowing {B : ℕ → ℝ → ℝ} {Lc : ℕ → ℝ} {R : ℝ → ℝ}
    {bar X w₀ κ₀ η₀ t Δ c : ℝ} {δ : ℕ → ℝ}
    (hbar : ∀ k, B k (Lc k) = bar) (hhot : ∀ k β, Lc k < β → bar < B k β)
    (hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x)
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ Lc 0 - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, Lc 0 - w₀ ≤ x' → x' ≤ x → x ≤ Lc 0 + w₀ →
      κ₀ * (x - x') ≤ B 0 x - B 0 x')
    (hmargin0 : ∀ x, Lc 0 + w₀ ≤ x → bar + η₀ ≤ B 0 x)
    (hmatch : ∀ k x, X ≤ x → |B (k + 1) (R^[k + 1] x) - B k (R^[k] x)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀)
    (hc : 0 ≤ c) (hstep : ∀ y, X ≤ y → y + c ≤ R y) :
    ∀ k : ℕ, Lc 0 - t + c * (k : ℝ) ≤ Lc k := by
  intro k
  obtain ⟨x, hx, hxL⟩ := lastCold_shadows_inverse_flow hbar hhot hstrict hsurj hX ht0 ht hκ₀
    hslope0 hmargin0 hmatch hΔ hΔκ hΔη k
  have hx' := abs_le.mp hx
  have h := iterate_ge_of_step hc hstep k x (by linarith)
  rw [hxL] at h
  linarith

/-! ## Section 4. The swap defect -/

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`SHF8` (`unboundedCold_of_entry_box_and_matching`).** UNBOUNDED COLD FROM THE ENTRY BOX AND
    THE MATCHING ABOVE THE THRESHOLD. -/
theorem unboundedCold_of_entry_box_and_matching (L : IsCompactConnectedSimpleLieGroup G)
    {M₁ : ℕ} (hM₁ : 0 < M₁) {R : ℝ → ℝ} {X w₀ κ₀ η₀ t Δ c : ℝ} {δ : ℕ → ℝ}
    (hc : 0 < c) (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x)
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x → x ≤ lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁ -
        swapDefect4D G L.carrier.wilsonPlaq x' M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hmatch : ∀ k x, X ≤ x →
      |swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
        swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hpos : ∀ k, 0 < 2 ^ k * M₁ := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM₁
  have hgrow := lastCold_ge_of_shadowing
    (B := fun k β ↦ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₁))
    (Lc := fun k ↦ lastColdOf G L (2 ^ k * M₁)) (R := R) (bar := 1 / 80) (X := X) (w₀ := w₀)
    (κ₀ := κ₀) (η₀ := η₀) (t := t) (Δ := Δ) (c := c) (δ := δ)
    (fun k ↦ lastColdOf_bar G L (hpos k))
    (fun k β h ↦ hot_above_lastColdOf G L (hpos k) h)
    hstrict hsurj (by simpa using hX) ht0 ht hκ₀ (by simpa using hslope0)
    (by simpa using hmargin0) hmatch hΔ hΔκ hΔη hc.le hstep
  have hgrow' : ∀ k : ℕ, lastColdOf G L M₁ - t + c * (k : ℝ) ≤ lastColdOf G L (2 ^ k * M₁) :=
    fun k ↦ by simpa using hgrow k
  refine unboundedCold_of_dyadic_tendsto G L hM₁ (tendsto_atTop_mono hgrow' ?_)
  exact tendsto_atTop_add_const_left _ _
    (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)

/-- **`SHF9` (`slope_and_window_at_every_rung_of_entry_box`).** THE SLOPE CLAUSE AND THE WINDOW
    CLAUSE AT EVERY RUNG FROM THE ENTRY BOX. -/
theorem slope_and_window_at_every_rung_of_entry_box (L : IsCompactConnectedSimpleLieGroup G)
    {M₁ : ℕ} (hM₁ : 0 < M₁) {R S : ℝ → ℝ} {X w₀ κ₀ η₀ t Δ E c_lo c_hi : ℝ} {δ ε : ℕ → ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hlo : ∀ k x' x, X ≤ x' → x' ≤ x → c_lo * (x - x') ≤ R^[k] x - R^[k] x')
    (hhi : ∀ k x' x, X ≤ x' → x' ≤ x → R^[k] x - R^[k] x' ≤ c_hi * (x - x'))
    (hsurj : ∀ k β, R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β)
    (hSR : ∀ k x, X ≤ x → S (R^[k + 1] x) = R^[k] x)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x → x ≤ lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁ -
        swapDefect4D G L.carrier.wilsonPlaq x' M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hmatch : ∀ k x, X ≤ x →
      |swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
        swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀)
    (hlip : ∀ k x' x, X ≤ x' → x' ≤ x →
      |(swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
          swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)) -
        (swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x') (2 ^ (k + 1) * M₁) -
          swapDefect4D G L.carrier.wilsonPlaq (R^[k] x') (2 ^ k * M₁))| ≤ ε k * (x - x'))
    (hE : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E) (hEκ : E ≤ κ₀) :
    (∀ (k : ℕ) (β β' : ℝ), |β - lastColdOf G L (2 ^ k * M₁)| ≤ c_lo * (w₀ - t) →
      |β' - lastColdOf G L (2 ^ k * M₁)| ≤ c_lo * (w₀ - t) →
      (κ₀ - E) / c_hi * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₁) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ k * M₁)|) ∧
    (∀ k : ℕ, |S (lastColdOf G L (2 ^ (k + 1) * M₁)) - lastColdOf G L (2 ^ k * M₁)| ≤
      c_hi * (2 * t)) := by
  have hpos : ∀ k, 0 < 2 ^ k * M₁ := fun k ↦ Nat.mul_pos (pow_pos two_pos k) hM₁
  have hκE : 0 ≤ (κ₀ - E) / c_hi := div_nonneg (by linarith) hc_hi.le
  constructor
  · have hmono := slope_at_every_rung_of_shadowing
      (B := fun k β ↦ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₁))
      (Lc := fun k ↦ lastColdOf G L (2 ^ k * M₁)) (R := R) (bar := 1 / 80) (X := X) (w₀ := w₀)
      (κ₀ := κ₀) (η₀ := η₀) (t := t) (Δ := Δ) (E := E) (c_lo := c_lo) (c_hi := c_hi)
      (δ := δ) (ε := ε)
      (fun k ↦ lastColdOf_bar G L (hpos k))
      (fun k β h ↦ hot_above_lastColdOf G L (hpos k) h)
      hc_lo hc_hi hlo hhi hsurj (by simpa using hX) ht0 ht hκ₀ (by simpa using hslope0)
      (by simpa using hmargin0) hmatch hΔ hΔκ hΔη hlip hE hEκ
    intro k β β' hβ hβ'
    rcases le_total β' β with hle | hle
    · have h := hmono k β' β hβ' hβ hle
      have h0 : 0 ≤ (κ₀ - E) / c_hi * (β - β') := mul_nonneg hκE (sub_nonneg.mpr hle)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h.trans (le_abs_self _)
    · have h := hmono k β β' hβ hβ' hle
      rw [abs_sub_comm β β', abs_of_nonneg (sub_nonneg.mpr hle),
        abs_sub_comm (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₁))]
      exact h.trans (le_abs_self _)
  · have hwin := one_step_preimage_near_lastCold
      (B := fun k β ↦ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₁))
      (Lc := fun k ↦ lastColdOf G L (2 ^ k * M₁)) (R := R) (bar := 1 / 80) (X := X) (w₀ := w₀)
      (κ₀ := κ₀) (η₀ := η₀) (t := t) (Δ := Δ) (c_lo := c_lo) (c_hi := c_hi) (δ := δ)
      (fun k ↦ lastColdOf_bar G L (hpos k))
      (fun k β h ↦ hot_above_lastColdOf G L (hpos k) h)
      hc_lo hc_hi hlo hhi hsurj (by simpa using hX) ht0 ht hκ₀ (by simpa using hslope0)
      (by simpa using hmargin0) hmatch hΔ hΔκ hΔη
    intro k
    obtain ⟨x, hxX, hxL, hxw⟩ := hwin k
    have hS := hSR k x hxX
    have hxL' : R^[k + 1] x = lastColdOf G L (2 ^ (k + 1) * M₁) := hxL
    rw [← hxL', hS]
    exact hxw

end

/-! ## Section 5. The hypotheses hold together -/

/-- The `k`-fold iterate of the unit translation. -/
theorem iterate_add_one (k : ℕ) (x : ℝ) : (fun y : ℝ ↦ y + 1)^[k] x = x + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    ring

/-- **`SHF10` (`shadowing_hypotheses_inhabited`).** The hypotheses of `SHF3` hold together at
    `B k β = β - k`, `Lc k = k`, `R y = y + 1`, the bar `0`, `X = -1`, `w₀ = κ₀ = η₀ = 1`,
    `t = 1 / 2`, `Δ = 0`; its conclusion is read there. -/
theorem shadowing_hypotheses_inhabited :
    ∀ k : ℕ, ∃ x : ℝ, |x - ((0 : ℕ) : ℝ)| ≤ 1 / 2 ∧ (fun y : ℝ ↦ y + 1)^[k] x = (k : ℝ) := by
  refine lastCold_shadows_inverse_flow
    (B := fun k β ↦ β - (k : ℝ)) (Lc := fun k ↦ (k : ℝ)) (R := fun y ↦ y + 1) (bar := 0)
    (X := -1) (w₀ := 1) (κ₀ := 1) (η₀ := 1) (t := 1 / 2) (Δ := 0) (δ := fun _ ↦ 0)
    (fun k ↦ by simp) (fun k β h ↦ by simpa using h) ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) one_pos ?_ ?_ ?_ (fun k ↦ by simp) (by norm_num) one_pos
  · intro k x' x _ hlt
    rw [iterate_add_one, iterate_add_one]
    linarith
  · intro k β hβ
    rw [iterate_add_one] at hβ
    exact ⟨β - (k : ℝ), by linarith, by rw [iterate_add_one]; ring⟩
  · intro x' x _ _ _
    simp
  · intro x hx
    have hx' : (1 : ℝ) ≤ x := by simpa using hx
    simpa using hx'
  · intro k x _
    rw [iterate_add_one, iterate_add_one]
    push_cast
    have h : x + ((k : ℝ) + 1) - ((k : ℝ) + 1) - (x + (k : ℝ) - (k : ℝ)) = 0 := by ring
    rw [h, abs_zero]

end Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D
