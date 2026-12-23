/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D
/-!
# The second difference of three growth points of a layered energy, from function values

Namespace
`Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`hybrid`, `layerSq`, `layerDist`, `LayerCrossOn` of root 2085; `layerNorm` of root 2088;
`abs_tail_increment_sub_le`, `sum_sq_hybrid_Ico_sub`, `weighted_sq_le_of_tail_system`,
`le_of_weighted_tail_system` of root 2091.

## What it proves

1. `layerSq_of_half`, `layerDist_of_half`: two vectors whose difference is, coordinate by
   coordinate up to a sign, half of a vector `D` have on every layer the distance
   `layerNorm k D / 2`.
2. `tail_second_difference_inequality`: THE TAIL INEQUALITY OF THE SECOND DIFFERENCE OF THREE
   GROWTH POINTS. For an energy `E0` with the couplings `ℓ` of its layers on a box, energies
   `Ep`, `Em`, points `x0`, `xp`, `xm` of the box from which the three grow at least like
   `κ / 4` times the square of the distance, and `D = xp + xm - 2 x0`: at a cut `m`, the three
   growths are read at `xp`, `xm` and `x0` moved by half of `D` on the layers from `m` on. If
   the two increments of `Ep`, `Em` less twice the increment of `E0` at the midpoint
   `(xp + xm) / 2` are at most `1 / 2 ∑_{k ≥ m} Λ k layerNorm k D`, then
   `κ / 2 ∑_{k ≥ m} a k ^ 2 ≤ ∑_{k ≥ m} ∑_{j < m} a k (ℓ k j a j) + ∑_{k ≥ m} Λ k a k` with
   `a k = layerNorm k D`. For `Ep = E0 + gp`, `Em = E0 + gm` the hypothesis is a mixed third
   difference of `E0` (a second difference in `(xp - xm) / 2` of a first difference in the
   moved layers) plus two increments of the changes. No derivative of an energy enters.
3. `second_difference_of_growth_points_weighted`: with the weights and the rows of root 2091,
   `(κ / 2 - δ) ^ 2 ∑ (w k layerNorm k D) ^ 2 ≤ ∑ (w k Λ k) ^ 2` and
   `layerNorm k D ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ / 2 - δ) w k)`.

## The field it works towards

The second differences of the frames of three coarse fields: the fields `h2` of
`frobNorm_mixed22_stapledPath_le` (root 2046) and of the plaquette statement at three
backgrounds (root 2042), and the sum `Up + Um` of the data `MovingStep` of a step of a curve
of potentials in a moving frame (root 2153); through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066). Roots 2088 and 2095 hold
the system from first variations of the energies; here it is read from the values of the
energies at points of the box, the form in which the library holds the points of minimum of
the classical chain (growth points, roots 2149 and 2150).

## Domain of the theorems

Every finite index type with a map to the numbers of its layers below `n`, every box, all
functions on it with the stated properties, all couplings `ℓ k j ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## Section 1. The layers of a half -/

/-- The square on a layer of the distance of two vectors whose difference is, coordinate by
    coordinate up to a sign, half of a third vector. -/
theorem layerSq_of_half (lay : ι → ℕ) (k : ℕ) {u v D : ι → ℝ}
    (h : ∀ i, (u i - v i) ^ 2 = D i ^ 2 / 4) :
    layerSq lay k u v = layerSq lay k D 0 / 4 := by
  unfold layerSq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : lay i = k
  · rw [ite_eq_left hi, ite_eq_left hi, h i, Pi.zero_apply, sub_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, zero_div]

/-- The distance on a layer of two such vectors is half of the length of the third. -/
theorem layerDist_of_half (lay : ι → ℕ) (k : ℕ) {u v D : ι → ℝ}
    (h : ∀ i, (u i - v i) ^ 2 = D i ^ 2 / 4) :
    layerDist lay k u v = layerNorm lay k D / 2 := by
  unfold layerNorm layerDist
  rw [layerSq_of_half lay k h]
  have e : layerSq lay k D 0 / 4 = (Real.sqrt (layerSq lay k D 0) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (layerSq_nonneg lay k D 0)]
    norm_num
  rw [e]
  exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by norm_num))

/-! ## Section 2. The tail inequality of the second difference of three growth points -/

/-- **THE TAIL INEQUALITY OF THE SECOND DIFFERENCE OF THREE GROWTH POINTS, FROM FUNCTION
    VALUES.** For layers numbered below `n`, an energy `E0` with the couplings `ℓ` of its
    layers on a box, energies `Ep`, `Em`, and points `x0`, `xp`, `xm` of the box from which
    `E0`, `Ep`, `Em` grow at least like `κ / 4` times the square of the distance, with the two
    reflected points `x0 ± (xp - xm) / 2` in the box: let `D = xp + xm - 2 x0` and, for a cut
    `m ≤ n`, let the points `xp`, `xm` and the midpoint `c = (xp + xm) / 2` be moved by minus
    half of `D` on the layers from `m` on. If the sum of the two increments of `Ep` and `Em`
    less twice the increment of `E0` at the midpoint is at most
    `1 / 2 ∑_{k ≥ m} Λ k layerNorm k D`, then, with `a k = layerNorm k D`,
    `κ / 2 ∑_{k ≥ m} a k ^ 2 ≤ ∑_{k ≥ m} ∑_{j < m} a k (ℓ k j a j) + ∑_{k ≥ m} Λ k a k`.
    No derivative of an energy enters. -/
theorem tail_second_difference_inequality (lay : ι → ℕ) {n : ℕ} (hlay : ∀ i, lay i < n)
    {E0 Ep Em : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {Λ : ℕ → ℝ} {κ a b : ℝ} {x0 xp xm : ι → ℝ}
    (hF : LayerCrossOn lay a b E0 ℓ)
    (hx0 : ∀ i, x0 i ∈ Set.Icc a b) (hxp : ∀ i, xp i ∈ Set.Icc a b)
    (hxm : ∀ i, xm i ∈ Set.Icc a b)
    (hrp : ∀ i, x0 i + (xp i - xm i) / 2 ∈ Set.Icc a b)
    (hrm : ∀ i, x0 i - (xp i - xm i) / 2 ∈ Set.Icc a b)
    (hmin0 : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 x0 + κ / 4 * ∑ i, (z i - x0 i) ^ 2 ≤ E0 z)
    (hminp : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      Ep xp + κ / 4 * ∑ i, (z i - xp i) ^ 2 ≤ Ep z)
    (hminm : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      Em xm + κ / 4 * ∑ i, (z i - xm i) ^ 2 ≤ Em z)
    {m : ℕ} (hmn : m ≤ n)
    (hsrc : (Ep (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) - Ep xp) +
        (Em (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) - Em xm) -
        2 * (E0 (hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0) -
          E0 (fun i ↦ (xp i + xm i) / 2)) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        Λ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i)) :
    κ / 2 * ∑ k ∈ Finset.range n,
        (if m ≤ k then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) ^ 2 else 0) ≤
      ∑ k ∈ Finset.range n, (if m ≤ k then
          ∑ j ∈ Finset.range n,
            (if j < m then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) *
              (ℓ k j * layerNorm lay j (fun i ↦ xp i + xm i - 2 * x0 i)) else 0)
          else 0) +
        ∑ k ∈ Finset.range n,
          (if m ≤ k then Λ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) else 0) := by
  have hcbox : ∀ i, (fun i ↦ (xp i + xm i) / 2) i ∈ Set.Icc a b := fun i ↦ by
    have h1 := hxp i
    have h2 := hxm i
    exact ⟨by change a ≤ (xp i + xm i) / 2; linarith [h1.1, h2.1],
      by change (xp i + xm i) / 2 ≤ b; linarith [h1.2, h2.2]⟩
  have hhp : ∀ i, ((fun i ↦ x0 i + (xp i - xm i) / 2) i - xp i) ^ 2 =
      (fun i ↦ xp i + xm i - 2 * x0 i) i ^ 2 / 4 := fun i ↦ by
    change (x0 i + (xp i - xm i) / 2 - xp i) ^ 2 = (xp i + xm i - 2 * x0 i) ^ 2 / 4
    ring
  have hhm : ∀ i, ((fun i ↦ x0 i - (xp i - xm i) / 2) i - xm i) ^ 2 =
      (fun i ↦ xp i + xm i - 2 * x0 i) i ^ 2 / 4 := fun i ↦ by
    change (x0 i - (xp i - xm i) / 2 - xm i) ^ 2 = (xp i + xm i - 2 * x0 i) ^ 2 / 4
    ring
  have hhc : ∀ i, ((fun i ↦ (xp i + xm i) / 2) i - x0 i) ^ 2 =
      (fun i ↦ xp i + xm i - 2 * x0 i) i ^ 2 / 4 := fun i ↦ by
    change ((xp i + xm i) / 2 - x0 i) ^ 2 = (xp i + xm i - 2 * x0 i) ^ 2 / 4
    ring
  have eS : ∀ u v : ι → ℝ,
      (∀ i, (u i - v i) ^ 2 = (fun i ↦ xp i + xm i - 2 * x0 i) i ^ 2 / 4) →
      ∑ k ∈ Finset.range n, (if m ≤ k then layerSq lay k u v else 0) =
        1 / 4 * ∑ k ∈ Finset.range n,
          (if m ≤ k then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) ^ 2 else 0) := by
    intro u v h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : m ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk, layerSq_of_half lay k h]
      unfold layerNorm
      rw [layerDist_sq]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  have h1 := hminp _ (hybrid_mem lay (Finset.Ico m n) hrp hxp)
  have h2 := hminm _ (hybrid_mem lay (Finset.Ico m n) hrm hxm)
  have h3 := hmin0 _ (hybrid_mem lay (Finset.Ico m n) hcbox hx0)
  rw [sum_sq_hybrid_Ico_sub lay hlay, eS _ _ hhp] at h1
  rw [sum_sq_hybrid_Ico_sub lay hlay, eS _ _ hhm] at h2
  rw [sum_sq_hybrid_Ico_sub lay hlay, eS _ _ hhc] at h3
  have hx' : hybrid lay (Finset.range n) (fun i ↦ (xp i + xm i) / 2) x0 =
      fun i ↦ (xp i + xm i) / 2 :=
    hybrid_eq_left lay (fun i ↦ Finset.mem_range.mpr (hlay i)) _ x0
  have hy' : hybrid lay ∅ (fun i ↦ (xp i + xm i) / 2) x0 = x0 := hybrid_empty lay _ x0
  have hF' := abs_tail_increment_sub_le lay hF hcbox hx0 hmn
  rw [hx', hy'] at hF'
  have ecross : ∑ k ∈ Finset.Ico m n,
        layerDist lay k (fun i ↦ (xp i + xm i) / 2) x0 *
          ∑ j ∈ Finset.range m, ℓ k j * layerDist lay j (fun i ↦ (xp i + xm i) / 2) x0 =
      1 / 4 * ∑ k ∈ Finset.range n, (if m ≤ k then
          ∑ j ∈ Finset.range n,
            (if j < m then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) *
              (ℓ k j * layerNorm lay j (fun i ↦ xp i + xm i - 2 * x0 i)) else 0)
          else 0) := by
    rw [sum_Ico_eq_sum_range_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : m ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk, ← sum_range_eq_sum_range_ite hmn,
        layerDist_of_half lay k hhc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [layerDist_of_half lay j hhc]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  have eforce : ∑ k ∈ Finset.Ico m n,
        Λ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) =
      ∑ k ∈ Finset.range n,
        (if m ≤ k then Λ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) else 0) :=
    sum_Ico_eq_sum_range_ite m n _
  rw [ecross] at hF'
  rw [eforce] at hsrc
  have t1 := (abs_le.mp hF').1
  linarith

/-! ## Section 3. The weighted bound of the second difference -/

/-- **THE SECOND DIFFERENCE OF THREE GROWTH POINTS DECAYS, FROM THE JOINT MODULUS AND FUNCTION
    VALUES.** Under the hypotheses of `tail_second_difference_inequality` at every cut `m < n`,
    with couplings that are not negative, positive weights `w` that do not fall, numbers
    `s k j ≥ 0` with `w k ^ 2 - w j ^ 2 ≤ s k j (w k w j)` for `j < k`, and
    `∑_{j < k} ℓ k j s k j + ∑_{j > k} ℓ j k s j k ≤ 2 δ` on every row with `δ < κ / 2`: with
    `D = xp + xm - 2 x0`,
    `(κ / 2 - δ) ^ 2 ∑ (w k layerNorm k D) ^ 2 ≤ ∑ (w k Λ k) ^ 2`, and on every layer
    `layerNorm k D ≤ sqrt (∑ (w j Λ j) ^ 2) / ((κ / 2 - δ) w k)`. -/
theorem second_difference_of_growth_points_weighted (lay : ι → ℕ) {n : ℕ}
    (hlay : ∀ i, lay i < n)
    {E0 Ep Em : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ} {Λ : ℕ → ℝ} {κ a b : ℝ} {x0 xp xm : ι → ℝ}
    (hF : LayerCrossOn lay a b E0 ℓ) (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hx0 : ∀ i, x0 i ∈ Set.Icc a b) (hxp : ∀ i, xp i ∈ Set.Icc a b)
    (hxm : ∀ i, xm i ∈ Set.Icc a b)
    (hrp : ∀ i, x0 i + (xp i - xm i) / 2 ∈ Set.Icc a b)
    (hrm : ∀ i, x0 i - (xp i - xm i) / 2 ∈ Set.Icc a b)
    (hmin0 : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      E0 x0 + κ / 4 * ∑ i, (z i - x0 i) ^ 2 ≤ E0 z)
    (hminp : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      Ep xp + κ / 4 * ∑ i, (z i - xp i) ^ 2 ≤ Ep z)
    (hminm : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      Em xm + κ / 4 * ∑ i, (z i - xm i) ^ 2 ≤ Em z)
    (hsrc : ∀ m ∈ Finset.range n,
      (Ep (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) - Ep xp) +
        (Em (hybrid lay (Finset.Ico m n) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) - Em xm) -
        2 * (E0 (hybrid lay (Finset.range m) (fun i ↦ (xp i + xm i) / 2) x0) -
          E0 (fun i ↦ (xp i + xm i) / 2)) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m n,
        Λ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i))
    {w : ℕ → ℝ} {s : ℕ → ℕ → ℝ} {δ : ℝ}
    (hw : ∀ k, 0 < w k) (hwmono : ∀ k, w k ≤ w (k + 1))
    (hs0 : ∀ k j, 0 ≤ s k j)
    (hs : ∀ k j, j < k → w k ^ 2 - w j ^ 2 ≤ s k j * (w k * w j))
    (hrow : ∀ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
        (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0) ≤ 2 * δ)
    (hδ : δ < κ / 2) :
    (κ / 2 - δ) ^ 2 * ∑ k ∈ Finset.range n,
        (w k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i)) ^ 2 ≤
        ∑ k ∈ Finset.range n, (w k * Λ k) ^ 2 ∧
      ∀ k ∈ Finset.range n, layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        Real.sqrt (∑ j ∈ Finset.range n, (w j * Λ j) ^ 2) / ((κ / 2 - δ) * w k) := by
  have htail : ∀ m ∈ Finset.range n,
      κ / 2 * ∑ k ∈ Finset.range n,
          (if m ≤ k then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) ^ 2 else 0) ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n,
              (if j < m then layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) *
                (ℓ k j * layerNorm lay j (fun i ↦ xp i + xm i - 2 * x0 i)) else 0)
            else 0) +
          ∑ k ∈ Finset.range n,
            (if m ≤ k then Λ k * layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) else 0) :=
    fun m hm ↦ tail_second_difference_inequality lay hlay hF hx0 hxp hxm hrp hrm hmin0 hminp
      hminm (Finset.mem_range.mp hm).le (hsrc m hm)
  have ha : ∀ k, 0 ≤ layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i) := fun k ↦
    layerNorm_nonneg lay k _
  exact ⟨weighted_sq_le_of_tail_system
      (a := fun k ↦ layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i)) ha hℓ hw hwmono hs0
      hs hrow hδ htail,
    fun k hk ↦ le_of_weighted_tail_system
      (a := fun k ↦ layerNorm lay k (fun i ↦ xp i + xm i - 2 * x0 i)) ha hℓ hw hwmono
      hs0 hs hrow hδ htail hk⟩

end

end Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D
