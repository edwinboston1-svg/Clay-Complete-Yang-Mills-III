/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
/-!
# The classical frame of a family of potentials in a dial, as the limit of its points of minimum

Namespace
`Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D`.

## What it binds

`MidConvexOn` of root 868; `layerSq`, `layerDist`, `exists_min_with_growth` of root 2085.

## What it proves

A family `F β` of potentials on a box and a function `w`, its part linear in the dial: `F β`
is within `η β` of `β w` on the box, with `η` as small as wanted at some dial.

1. `layerDist_triangle`, `layerDist_le_sqrt_sum`: the layer distance obeys the triangle
   inequality and is at most the distance of the two points.
2. `midConvexOn_of_dial_limit`: if at those dials `F β` is midpoint convex on the box with the
   modulus `κ₀ β`, then `w` is midpoint convex on the box with the modulus `κ₀`;
   `exists_classical_min_with_growth`: a continuous `w` then has a point of the box from which
   it grows like `κ₀ / 4` times the square of the distance.
3. `sum_sq_sub_le_of_dial_approx`: a point of minimum `xβ` of `F β` on the box and such a point
   `xs` of `w` obey `κ₀ / 4 * ∑ (xβ i - xs i) ^ 2 ≤ 2 η`.
4. `layerDist_le_of_dial_approx`: A BOUND `B` OF THE LAYER DISTANCE OF THE POINTS OF MINIMUM OF
   TWO FAMILIES, at dials with `η` as small as wanted, IS A BOUND OF THE LAYER DISTANCE OF THE
   POINTS OF MINIMUM OF THEIR PARTS LINEAR IN THE DIAL.

## The field it works towards

The frame of the law in the dial: the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066) is taken in the chart at a
background that is a point of minimum of the part of the chart potential linear in the
coupling, which holds no dial. The chart potential at the coupling `β` is `β w + J + ρ_β`
with `J` bounded on the box and `ρ_β` of the order of a logarithm of `β`, so the hypothesis
of this module holds; `puncturedChart_flatChainConvex` (root 1988) gives the modulus
`kappaStapledChart ≥ β a_ker / 512` at every `β`, and
`puncturedChart_minimiser_displacement` (root 2103) gives a bound of the layer distances of
the points of minimum at two coarse fields whose numerator and denominator are both of the
first degree in `β`. Statement 4 carries that bound to the points of minimum of the parts
linear in the coupling.

## Domain of the theorems

Every dimension, every box, every family and every part with the stated closeness.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D

noncomputable section

/-! ## Section 1. The layer distance obeys the triangle inequality -/

/-- The root of a sum of squares over a finite set is subadditive. -/
theorem sqrt_sum_sq_add_le_of_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have hf : Real.sqrt (∑ i ∈ s, f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg : Real.sqrt (∑ i ∈ s, g i ^ 2) ^ 2 = ∑ i ∈ s, g i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have he : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [he, add_sq, hf, hg]
  linarith only [hcs]

/-- The square of the layer distance as a sum of squares. -/
theorem layerSq_eq_sum_sq {ι : Type*} [Fintype ι] (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) :
    layerSq lay k u v = ∑ i, (if lay i = k then u i - v i else 0) ^ 2 := by
  unfold layerSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- **The layer distance obeys the triangle inequality.** -/
theorem layerDist_triangle {ι : Type*} [Fintype ι] (lay : ι → ℕ) (k : ℕ) (x y z : ι → ℝ) :
    layerDist lay k x z ≤ layerDist lay k x y + layerDist lay k y z := by
  have hsum : ∑ i, (if lay i = k then x i - z i else 0) ^ 2 =
      ∑ i, ((if lay i = k then x i - y i else 0) + (if lay i = k then y i - z i else 0)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have h := sqrt_sum_sq_add_le_of_finset Finset.univ
    (fun i ↦ if lay i = k then x i - y i else 0) (fun i ↦ if lay i = k then y i - z i else 0)
  unfold layerDist
  rw [layerSq_eq_sum_sq, layerSq_eq_sum_sq, layerSq_eq_sum_sq, hsum]
  exact h

/-- The layer distance is at most the root of the sum of the squares of all coordinates. -/
theorem layerDist_le_sqrt_sum {ι : Type*} [Fintype ι] (lay : ι → ℕ) (k : ℕ) (u v : ι → ℝ) :
    layerDist lay k u v ≤ Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  unfold layerDist layerSq
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs
  · exact le_refl _
  · exact sq_nonneg _

/-! ## Section 2. The part of a family of potentials that is linear in the dial -/

variable {D : ℕ}

/-- **THE PART LINEAR IN THE DIAL INHERITS THE MIDPOINT CONVEXITY.** If for every `η > 0` there
    is a dial `β > 0` at which `F β` is midpoint convex on the box with the modulus `κ₀ β` and
    within `η β` of `β w` on the box, then `w` is midpoint convex on the box with the modulus
    `κ₀`. -/
theorem midConvexOn_of_dial_limit {a b κ₀ : ℝ} {F : ℝ → (Fin D → ℝ) → ℝ}
    {w : (Fin D → ℝ) → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ MidConvexOn D a b (F β) (κ₀ * β) ∧
      ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F β x - β * w x| ≤ η * β) :
    MidConvexOn D a b w κ₀ := by
  intro x y hx hy
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨β, hβ, hmc, hF⟩ := h (ε / 2) (by linarith)
  have hm : ∀ i, (x i + y i) / 2 ∈ Set.Icc a b := fun i ↦
    ⟨by linarith [(hx i).1, (hy i).1], by linarith [(hx i).2, (hy i).2]⟩
  have h1 := hmc x y hx hy
  have a1 := abs_le.mp (hF _ hm)
  have a2 := abs_le.mp (hF x hx)
  have a3 := abs_le.mp (hF y hy)
  have key : β * w (fun i ↦ (x i + y i) / 2) ≤
      (β * w x + β * w y) / 2 - κ₀ * β / 8 * ∑ i : Fin D, (x i - y i) ^ 2 +
        ε / 2 * β + ε / 2 * β := by
    linarith [a1.1, a2.2, a3.2]
  have e : (β * w x + β * w y) / 2 - κ₀ * β / 8 * ∑ i : Fin D, (x i - y i) ^ 2 +
      ε / 2 * β + ε / 2 * β =
      β * ((w x + w y) / 2 - κ₀ / 8 * ∑ i : Fin D, (x i - y i) ^ 2 + ε) := by ring
  rw [e] at key
  exact le_of_mul_le_mul_left key hβ

/-- **A point of minimum of the family is near the point of minimum of the part linear in the
    dial.** For `β > 0`, a potential `Fβ` within `η β` of `β w` on the box, a point of minimum
    `xβ` of `Fβ` on the box and a point `xs` of the box from which `w` grows like `κ₀ / 4` times
    the square of the distance: `κ₀ / 4 * ∑ (xβ i - xs i) ^ 2 ≤ 2 η`. -/
theorem sum_sq_sub_le_of_dial_approx {a b κ₀ η β : ℝ} (hβ : 0 < β)
    {Fβ w : (Fin D → ℝ) → ℝ}
    (hF : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |Fβ x - β * w x| ≤ η * β)
    {xβ xs : Fin D → ℝ} (hxβ : ∀ i, xβ i ∈ Set.Icc a b) (hxs : ∀ i, xs i ∈ Set.Icc a b)
    (hmin : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → Fβ xβ ≤ Fβ z)
    (hgrow : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      w xs + κ₀ / 4 * ∑ i, (z i - xs i) ^ 2 ≤ w z) :
    κ₀ / 4 * ∑ i, (xβ i - xs i) ^ 2 ≤ 2 * η := by
  have h1 := hgrow xβ hxβ
  have h2 := hmin xs hxs
  have a1 := abs_le.mp (hF xβ hxβ)
  have a2 := abs_le.mp (hF xs hxs)
  have h3 : β * w xβ ≤ β * w xs + η * β + η * β := by linarith [a1.1, a2.2]
  have h4 : β * (w xs + κ₀ / 4 * ∑ i, (xβ i - xs i) ^ 2) ≤ β * w xβ :=
    mul_le_mul_of_nonneg_left h1 hβ.le
  have e : β * (w xs + κ₀ / 4 * ∑ i, (xβ i - xs i) ^ 2) =
      β * w xs + β * (κ₀ / 4 * ∑ i, (xβ i - xs i) ^ 2) := by ring
  rw [e] at h4
  have key : β * (κ₀ / 4 * ∑ i, (xβ i - xs i) ^ 2) ≤ β * (2 * η) := by
    have e2 : β * (2 * η) = η * β + η * β := by ring
    rw [e2]
    linarith
  exact le_of_mul_le_mul_left key hβ

/-- **The part linear in the dial has a point of minimum with growth.** Under the hypothesis of
    `midConvexOn_of_dial_limit`, a continuous `w` has a point of the box from which it grows
    like `κ₀ / 4` times the square of the distance. -/
theorem exists_classical_min_with_growth {a b κ₀ : ℝ} (hab : a ≤ b)
    {F : ℝ → (Fin D → ℝ) → ℝ} {w : (Fin D → ℝ) → ℝ} (hw : Continuous w)
    (h : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ MidConvexOn D a b (F β) (κ₀ * β) ∧
      ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F β x - β * w x| ≤ η * β) :
    ∃ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) ∧
      ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
        w x + κ₀ / 4 * ∑ i, (z i - x i) ^ 2 ≤ w z :=
  exists_min_with_growth hab hw (midConvexOn_of_dial_limit h)

/-! ## Section 3. A bound of the layer distance passes to the classical points -/

/-- **A BOUND OF THE LAYER DISTANCE OF THE POINTS OF MINIMUM OF TWO FAMILIES PASSES TO THE
    POINTS OF MINIMUM OF THEIR PARTS LINEAR IN THE DIAL.** Two families `F'`, `F` with the
    parts `w'`, `w`, points `xs`, `ys` of the box from which `w'` and `w` grow like `κ₀ / 4`
    times the square of the distance: if for every `η > 0` there is a dial `β > 0` at which
    both families are within `η β` of `β` times their parts on the box and have points of
    minimum `xβ`, `yβ` of the box with `layerDist k xβ yβ ≤ B`, then
    `layerDist k xs ys ≤ B`. -/
theorem layerDist_le_of_dial_approx (lay : Fin D → ℕ) (k : ℕ) {a b κ₀ B : ℝ} (hκ₀ : 0 < κ₀)
    {F F' : ℝ → (Fin D → ℝ) → ℝ} {w w' : (Fin D → ℝ) → ℝ} {xs ys : Fin D → ℝ}
    (hxs : ∀ i, xs i ∈ Set.Icc a b) (hys : ∀ i, ys i ∈ Set.Icc a b)
    (hgx : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      w' xs + κ₀ / 4 * ∑ i, (z i - xs i) ^ 2 ≤ w' z)
    (hgy : ∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      w ys + κ₀ / 4 * ∑ i, (z i - ys i) ^ 2 ≤ w z)
    (h : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F' β x - β * w' x| ≤ η * β) ∧
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F β x - β * w x| ≤ η * β) ∧
      ∃ xβ yβ : Fin D → ℝ, (∀ i, xβ i ∈ Set.Icc a b) ∧ (∀ i, yβ i ∈ Set.Icc a b) ∧
        (∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → F' β xβ ≤ F' β z) ∧
        (∀ z : Fin D → ℝ, (∀ i, z i ∈ Set.Icc a b) → F β yβ ≤ F β z) ∧
        layerDist lay k xβ yβ ≤ B) :
    layerDist lay k xs ys ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨β, hβ, hF', hF, xβ, yβ, hxβ, hyβ, hminx, hminy, hB⟩ :=
    h (κ₀ * ε ^ 2 / 32) (by positivity)
  have hnear : ∀ {p q : Fin D → ℝ},
      κ₀ / 4 * ∑ i, (p i - q i) ^ 2 ≤ 2 * (κ₀ * ε ^ 2 / 32) →
      layerDist lay k p q ≤ ε / 2 := by
    intro p q hpq
    have e : 2 * (κ₀ * ε ^ 2 / 32) = κ₀ / 4 * (ε / 2) ^ 2 := by ring
    rw [e] at hpq
    have hle : ∑ i, (p i - q i) ^ 2 ≤ (ε / 2) ^ 2 :=
      le_of_mul_le_mul_left hpq (by positivity)
    calc layerDist lay k p q ≤ Real.sqrt (∑ i, (p i - q i) ^ 2) := layerDist_le_sqrt_sum lay k p q
      _ ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hle
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  have h1 : layerDist lay k xβ xs ≤ ε / 2 :=
    hnear (sum_sq_sub_le_of_dial_approx hβ hF' hxβ hxs hminx hgx)
  have h2 : layerDist lay k yβ ys ≤ ε / 2 :=
    hnear (sum_sq_sub_le_of_dial_approx hβ hF hyβ hys hminy hgy)
  have t1 := layerDist_triangle lay k xs xβ ys
  have t2 := layerDist_triangle lay k xβ yβ ys
  rw [layerDist_comm lay k xs xβ] at t1
  linarith

end

end Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
