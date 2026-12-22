/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
/-!
# The second difference of three points of minimum of a layered energy, as a system over the layers

Namespace
`Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D`.

## What it binds

The layers of a vector, the layer distance `layerDist` and the weighted bounds of a system of
inequalities (`le_weight_of_system`) of root 2085; midpoint convexity on a box with a modulus
(`MidConvexOn`, root 868); the derivative of a function of one real variable as the limit of
its slopes.

## What it proves

1. `layerPart`, `layerNorm`, `second_difference_system`: THE SYSTEM OF THE SECOND DIFFERENCE
   OF THREE POINTS. For first variations `Φ` of an energy and `Γm`, `Γ0`, `Γp` of three
   changes, and three points at which the first variations of the three changed energies
   vanish along the part `d` of a vector `D` on the layer `k`: if `Φ` is monotone along `d`
   with the modulus `κ` and coupled to the other layers with the couplings `ℓ k j`, the second
   difference of `Φ` over `xp - D`, `x0`, `xm` along `d` is at most `τ` times the length of
   `d`, and the second difference of the first variations of the changes is at most `γ` times
   that length, then `κ * layerNorm k D ≤ ∑ j ≠ k, ℓ k j * layerNorm j D + τ + γ`. For
   `D = xp + xm - 2 x0` the point `xp - D` is the reflection `2 x0 - xm` of `xm` through `x0`,
   and the second difference of `Φ` is a symmetric one.
2. `second_difference_le_weight`: with positive weights whose rows obey
   `∑ j ≠ k, ℓ k j * w j ≤ q * w k`, sources at most `F * w k` and `q < κ`:
   `layerNorm k D ≤ F / (κ - q) * w k`.
3. `hasDerivAt_zero_le_of_midConvex`, `hasDerivAt_one_ge_of_midConvex`: for `φ` midpoint
   convex on `[0, 1]` with the modulus `c`: a derivative `a` at `0` is at most
   `φ 1 - φ 0 - c / 2`, and a derivative `b` at `1` is at least `φ 1 - φ 0 + c / 2`.
4. `fderiv_gap_of_midConvex_on_segment`, `midConvex_on_segment_of_midConvexOn`,
   `fderiv_gap_of_midConvexOn`: THE GAP OF THE DERIVATIVE. For `W` on a real normed space,
   midpoint convex along the segment from `z` to `z + d` with the modulus `c`, with the
   derivatives `A` at `z` and `B` at `z + d`: `c ≤ B d - A d`; for `W` midpoint convex on a
   box of `Fin D → ℝ` with the modulus `κ`: `κ * ∑ i, d i ^ 2 ≤ B d - A d`. This is the
   monotonicity that statement 1 asks of the first variation.

## The field it works towards

The law in the dial (root 2066) is read on the chart potentials of three coarse fields, each
in the frame of its own point of minimum. Root 2085 bounds the first differences of the three
frames layer by layer. The forms of roots 2042 and 2046 for a term at three backgrounds take,
beside the first differences `ε x`, the second differences `φ x` of the backgrounds (the
fields `h2` of `frobNorm_mixed22_stapledPath_le` and of the plaquette statement at three
backgrounds). Statements 1 and 2 bound the second difference of the three frames layer by
layer, with the sources `τ` (of the order of the squares of the first differences) and `γ`
(the second difference of the three changes), and through these fields they work towards the
hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066).

## Domain of the theorems

Statements 1 and 2 hold for every finite index type, every map to the layers and all
functions `Φ`, `Γ` of a point and a direction with the stated bounds; statement 3 for every
real function with the two derivatives; statement 4 on every real normed space and on the
boxes of `Fin D → ℝ`.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D

noncomputable section

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-! ## Section 1. The system of the second difference of three points -/

/-- The part of a vector on the layer `k`. -/
def layerPart (lay : ι → ℕ) (k : ℕ) (D : ι → ℝ) : ι → ℝ := fun i ↦ if lay i = k then D i else 0

/-- The length of a vector on the layer `k`. -/
def layerNorm (lay : ι → ℕ) (k : ℕ) (D : ι → ℝ) : ℝ := layerDist lay k D 0

theorem layerNorm_nonneg (lay : ι → ℕ) (k : ℕ) (D : ι → ℝ) : 0 ≤ layerNorm lay k D :=
  layerDist_nonneg lay k D 0

/-- **THE SYSTEM OF THE SECOND DIFFERENCE OF THREE POINTS.** For first variations `Φ` of an
    energy and `Γm`, `Γ0`, `Γp` of three changes, three points `xm`, `x0`, `xp` at which the
    first variations of the three changed energies vanish along the part `d` of a vector `D`
    on the layer `k`: if `Φ` is monotone along `d` with the modulus `κ`, coupled to the other
    layers with the couplings `ℓ k j`, its second difference over `xp - D`, `x0`, `xm` along
    `d` is at most `τ` times the length of `d`, and the second difference of the first
    variations of the changes is at most `γ` times that length, then
    `κ * layerNorm k D ≤ ∑ j ≠ k, ℓ k j * layerNorm j D + τ + γ`. For
    `D = xp + xm - 2 x0` the point `xp - D` is the reflection `2 x0 - xm`. -/
theorem second_difference_system (lay : ι → ℕ) {Φ Γm Γ0 Γp : (ι → ℝ) → (ι → ℝ) → ℝ}
    {ℓ : ℕ → ℕ → ℝ} {κ τ γ : ℝ} {xm x0 xp D : ι → ℝ} {L : Finset ℕ} {k : ℕ}
    (hℓ : ∀ j, 0 ≤ ℓ k j) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (hcp : Φ xp (layerPart lay k D) + Γp xp (layerPart lay k D) = 0)
    (hcm : Φ xm (layerPart lay k D) + Γm xm (layerPart lay k D) = 0)
    (hc0 : Φ x0 (layerPart lay k D) + Γ0 x0 (layerPart lay k D) = 0)
    (hmono : κ * layerNorm lay k D ^ 2 ≤ Φ xp (layerPart lay k D) -
      Φ (fun i ↦ xp i - layerPart lay k D i) (layerPart lay k D))
    (hcross : |Φ (fun i ↦ xp i - layerPart lay k D i) (layerPart lay k D) -
        Φ (fun i ↦ xp i - D i) (layerPart lay k D)| ≤
      layerNorm lay k D * ∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D)
    (hthird : |Φ (fun i ↦ xp i - D i) (layerPart lay k D) + Φ xm (layerPart lay k D) -
        2 * Φ x0 (layerPart lay k D)| ≤ τ * layerNorm lay k D)
    (hsource : |Γp xp (layerPart lay k D) + Γm xm (layerPart lay k D) -
        2 * Γ0 x0 (layerPart lay k D)| ≤ γ * layerNorm lay k D) :
    κ * layerNorm lay k D ≤ ∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D + τ + γ := by
  have hn0 : 0 ≤ layerNorm lay k D := layerNorm_nonneg lay k D
  have hsum0 : 0 ≤ ∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hℓ j) (layerNorm_nonneg lay j D)
  have c1 := (abs_le.mp hcross).1
  have c2 := (abs_le.mp hthird).1
  have c3 := (abs_le.mp hsource).1
  have hmain : κ * layerNorm lay k D ^ 2 ≤
      (∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D + τ + γ) * layerNorm lay k D := by
    have e : (∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D + τ + γ) * layerNorm lay k D =
        layerNorm lay k D * ∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D +
          τ * layerNorm lay k D + γ * layerNorm lay k D := by ring
    rw [e]
    linarith
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact add_nonneg (add_nonneg hsum0 hτ) hγ
  · have e : κ * layerNorm lay k D ^ 2 = κ * layerNorm lay k D * layerNorm lay k D := by ring
    rw [e] at hmain
    exact le_of_mul_le_mul_right hmain hpos

/-- **The second difference under the weights.** If on every layer of `L` the system
    `κ * layerNorm k D ≤ ∑ j ≠ k, ℓ k j * layerNorm j D + s k` holds with sources
    `s k ≤ F * w k`, positive weights with the rows `∑ j ≠ k, ℓ k j * w j ≤ q * w k` and
    `q < κ`, then `layerNorm k D ≤ F / (κ - q) * w k`. -/
theorem second_difference_le_weight (lay : ι → ℕ) {ℓ : ℕ → ℕ → ℝ} {s w : ℕ → ℝ} {κ q F : ℝ}
    {D : ι → ℝ} {L : Finset ℕ} (hℓ : ∀ k j, 0 ≤ ℓ k j) (hw : ∀ k ∈ L, 0 < w k)
    (hq : q < κ)
    (hsys : ∀ k ∈ L, κ * layerNorm lay k D ≤ ∑ j ∈ L.erase k, ℓ k j * layerNorm lay j D + s k)
    (hrow : ∀ k ∈ L, ∑ j ∈ L.erase k, ℓ k j * w j ≤ q * w k)
    (hs : ∀ k ∈ L, s k ≤ F * w k) :
    ∀ k ∈ L, layerNorm lay k D ≤ F / (κ - q) * w k :=
  le_weight_of_system (a := fun j ↦ layerNorm lay j D) (T := ℓ) (f := s)
    (fun j _ ↦ layerNorm_nonneg lay j D) hw (fun k _ j _ ↦ hℓ k j) hq hsys hrow hs

/-! ## Section 2. The derivative of a midpoint convex function with a modulus -/

/-- **At the left end.** For `φ` midpoint convex on `[0, 1]` with the modulus `c` and with the
    derivative `a` at `0`: `a ≤ φ 1 - φ 0 - c / 2`. -/
theorem hasDerivAt_zero_le_of_midConvex {φ : ℝ → ℝ} {a c : ℝ}
    (hmid : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      φ ((s + t) / 2) ≤ (φ s + φ t) / 2 - c / 8 * (s - t) ^ 2)
    (ha : HasDerivAt φ a 0) : a ≤ φ 1 - φ 0 - c / 2 := by
  have hmem : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hstep : ∀ n : ℕ, 2 ^ (n + 1) * (φ ((1 / 2 : ℝ) ^ (n + 1)) - φ 0) ≤
      2 ^ n * (φ ((1 / 2 : ℝ) ^ n) - φ 0) - c / 2 * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have h := hmid 0 ((1 / 2 : ℝ) ^ n) ⟨le_refl 0, zero_le_one⟩ (hmem n)
    have e1 : (0 + (1 / 2 : ℝ) ^ n) / 2 = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      ring
    rw [e1] at h
    have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h h2
    have e3 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have e2 : (2 : ℝ) ^ (n + 1) *
        ((φ 0 + φ ((1 / 2 : ℝ) ^ n)) / 2 - c / 8 * (0 - (1 / 2 : ℝ) ^ n) ^ 2) =
        2 ^ (n + 1) * φ 0 + 2 ^ n * (φ ((1 / 2 : ℝ) ^ n) - φ 0) -
          c / 2 * (1 / 2 : ℝ) ^ (n + 1) := by
      linear_combination (-(c / 4) * (1 / 2 : ℝ) ^ n) * e3
    rw [e2] at h3
    linarith
  have hall : ∀ n : ℕ, 2 ^ n * (φ ((1 / 2 : ℝ) ^ n) - φ 0) ≤
      φ 1 - φ 0 - c / 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep n
      have e : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by
        rw [pow_succ]
        ring
      rw [e] at h ⊢
      linarith
  have ht0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
      (Filter.Eventually.of_forall fun n ↦ pow_ne_zero n (by norm_num))
  have hs := ha.tendsto_slope_zero.comp ht
  have hfun : ((fun t : ℝ ↦ t⁻¹ • (φ (0 + t) - φ 0)) ∘ fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) =
      fun n : ℕ ↦ 2 ^ n * (φ ((1 / 2 : ℝ) ^ n) - φ 0) := by
    funext n
    simp only [Function.comp, zero_add, smul_eq_mul]
    rw [← inv_pow]
    norm_num
  rw [hfun] at hs
  have hr : Tendsto (fun n : ℕ ↦ φ 1 - φ 0 - c / 2 * (1 - (1 / 2 : ℝ) ^ n)) atTop
      (𝓝 (φ 1 - φ 0 - c / 2 * (1 - 0))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub ht0).const_mul (c / 2))
  have hlim := le_of_tendsto_of_tendsto' hs hr hall
  rw [sub_zero, mul_one] at hlim
  exact hlim

/-- **At the right end.** For `φ` midpoint convex on `[0, 1]` with the modulus `c` and with
    the derivative `b` at `1`: `φ 1 - φ 0 + c / 2 ≤ b`. -/
theorem hasDerivAt_one_ge_of_midConvex {φ : ℝ → ℝ} {b c : ℝ}
    (hmid : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      φ ((s + t) / 2) ≤ (φ s + φ t) / 2 - c / 8 * (s - t) ^ 2)
    (hb : HasDerivAt φ b 1) : φ 1 - φ 0 + c / 2 ≤ b := by
  have hψmid : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      φ (1 - (s + t) / 2) ≤ (φ (1 - s) + φ (1 - t)) / 2 - c / 8 * (s - t) ^ 2 := by
    intro s t hs ht
    have h := hmid (1 - s) (1 - t) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 : (1 - s + (1 - t)) / 2 = 1 - (s + t) / 2 := by ring
    have e2 : (1 - s - (1 - t)) ^ 2 = (s - t) ^ 2 := by ring
    rw [e1, e2] at h
    exact h
  have hψ : HasDerivAt (fun t : ℝ ↦ φ (1 - t)) (-b) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
    have hb' : HasDerivAt φ b (1 - 0) := by
      rw [sub_zero]
      exact hb
    have h2 := hb'.comp (0 : ℝ) h1
    have e : b * -1 = -b := by ring
    rw [e] at h2
    exact h2
  have h := hasDerivAt_zero_le_of_midConvex (φ := fun t ↦ φ (1 - t)) hψmid hψ
  have h' : -b ≤ φ (1 - 1) - φ (1 - 0) - c / 2 := h
  rw [sub_self, sub_zero] at h'
  linarith

/-- **THE GAP OF THE DERIVATIVE ALONG A SEGMENT.** For `W` on a real normed space, midpoint
    convex along the segment from `z` to `z + d` with the modulus `c`, with the derivatives `A`
    at `z` and `B` at `z + d`: `c ≤ B d - A d`. -/
theorem fderiv_gap_of_midConvex_on_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → ℝ} {A B : E →L[ℝ] ℝ} {z d : E} {c : ℝ}
    (hmid : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      W (z + ((s + t) / 2) • d) ≤ (W (z + s • d) + W (z + t • d)) / 2 - c / 8 * (s - t) ^ 2)
    (hA : HasFDerivAt W A z) (hB : HasFDerivAt W B (z + d)) : c ≤ B d - A d := by
  have hcurve : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • d) d t := fun t ↦ by
    have h := ((hasDerivAt_id' t).smul_const d).const_add z
    rw [one_smul] at h
    exact h
  have hA' : HasFDerivAt W A (z + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact hA
  have hB' : HasFDerivAt W B (z + (1 : ℝ) • d) := by
    rw [one_smul]
    exact hB
  have ha : HasDerivAt (fun s : ℝ ↦ W (z + s • d)) (A d) 0 :=
    hA'.comp_hasDerivAt (0 : ℝ) (hcurve 0)
  have hb : HasDerivAt (fun s : ℝ ↦ W (z + s • d)) (B d) 1 :=
    hB'.comp_hasDerivAt (1 : ℝ) (hcurve 1)
  have h1 := hasDerivAt_zero_le_of_midConvex (φ := fun s ↦ W (z + s • d)) hmid ha
  have h2 := hasDerivAt_one_ge_of_midConvex (φ := fun s ↦ W (z + s • d)) hmid hb
  have h1' : A d ≤ W (z + (1 : ℝ) • d) - W (z + (0 : ℝ) • d) - c / 2 := h1
  have h2' : W (z + (1 : ℝ) • d) - W (z + (0 : ℝ) • d) + c / 2 ≤ B d := h2
  linarith

/-- Midpoint convexity on a box gives midpoint convexity along every segment of the box, with
    the modulus `κ` times the square of the length of the segment. -/
theorem midConvex_on_segment_of_midConvexOn {D : ℕ} {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hmc : MidConvexOn D a b W κ) {z d : Fin D → ℝ} (hz : ∀ i, z i ∈ Set.Icc a b)
    (hzd : ∀ i, z i + d i ∈ Set.Icc a b) (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    W (z + ((s + t) / 2) • d) ≤
      (W (z + s • d) + W (z + t • d)) / 2 - (κ * ∑ i, d i ^ 2) / 8 * (s - t) ^ 2 := by
  have hbox : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → ∀ i, (z + r • d) i ∈ Set.Icc a b := by
    intro r hr i
    have e : (z + r • d) i = (1 - r) * z i + r * (z i + d i) := by
      change z i + r * d i = (1 - r) * z i + r * (z i + d i)
      ring
    have h1r : 0 ≤ 1 - r := by linarith [hr.2]
    have p1 := mul_le_mul_of_nonneg_left (hz i).1 h1r
    have p2 := mul_le_mul_of_nonneg_left (hzd i).1 hr.1
    have p3 := mul_le_mul_of_nonneg_left (hz i).2 h1r
    have p4 := mul_le_mul_of_nonneg_left (hzd i).2 hr.1
    rw [e]
    exact ⟨by linarith, by linarith⟩
  have h := hmc (z + s • d) (z + t • d) (hbox s hs) (hbox t ht)
  have e1 : (fun i ↦ ((z + s • d) i + (z + t • d) i) / 2) = z + ((s + t) / 2) • d := by
    funext i
    change ((z i + s * d i) + (z i + t * d i)) / 2 = z i + (s + t) / 2 * d i
    ring
  have e2 : ∑ i : Fin D, ((z + s • d) i - (z + t • d) i) ^ 2 =
      (s - t) ^ 2 * ∑ i : Fin D, d i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((z i + s * d i) - (z i + t * d i)) ^ 2 = (s - t) ^ 2 * d i ^ 2
    ring
  rw [e1, e2] at h
  have e3 : κ / 8 * ((s - t) ^ 2 * ∑ i : Fin D, d i ^ 2) =
      (κ * ∑ i : Fin D, d i ^ 2) / 8 * (s - t) ^ 2 := by ring
  rw [e3] at h
  exact h

/-- **THE GAP OF THE DERIVATIVE OF A MIDPOINT CONVEX FUNCTION ON A BOX.** For `W` midpoint
    convex on a box with the modulus `κ`, two points `z`, `z + d` of the box and the derivatives
    `A` at `z` and `B` at `z + d`: `κ * ∑ i, d i ^ 2 ≤ B d - A d`. -/
theorem fderiv_gap_of_midConvexOn {D : ℕ} {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hmc : MidConvexOn D a b W κ) {z d : Fin D → ℝ} (hz : ∀ i, z i ∈ Set.Icc a b)
    (hzd : ∀ i, z i + d i ∈ Set.Icc a b) {A B : (Fin D → ℝ) →L[ℝ] ℝ}
    (hA : HasFDerivAt W A z) (hB : HasFDerivAt W B (z + d)) :
    κ * ∑ i, d i ^ 2 ≤ B d - A d :=
  fderiv_gap_of_midConvex_on_segment
    (fun s t hs ht ↦ midConvex_on_segment_of_midConvexOn hmc hz hzd s t hs ht) hA hB

end

end Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
