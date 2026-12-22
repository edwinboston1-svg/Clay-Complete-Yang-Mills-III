/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
import Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
/-!
# The second difference of three points of minimum decays, from the joint modulus

Namespace
`Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D`.

## What it binds

`layerNorm` of root 2088
(`SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D`) and
`weighted_sq_le_of_tail_system`, `le_of_weighted_tail_system` of root 2091
(`DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D`).

## What it proves

1. `second_difference_tail_inequality`: for first variations `Φ` of an energy and `Γm`, `Γ0`,
   `Γp` of three changes, and three points `xm`, `x0`, `xp` at which the first variations of
   the three changed energies vanish along a vector `d`: if `Φ xp d - Φ (xp - d) d ≥ κ Q`,
   the change of `Φ . d` from `xp - d` to `xp - D` is at most `C`, and the second difference
   of `Φ . d` over `xp - D`, `x0`, `xm` plus the second difference of the first variations of
   the changes is at most `R`, then `κ Q ≤ C + R`.
2. `second_difference_decay_of_tails`: THE SECOND DIFFERENCE OF THREE POINTS OF MINIMUM
   DECAYS, FROM THE JOINT MODULUS. With `d = tailPart m D` (the part of `D` on the layers from
   `m` on) at every cut `m < n`, `Q` the sum of the squares of the lengths of the layers from
   `m` on, `C` the couplings across the cut and `R` the sources `∑_{k ≥ m} σ k layerNorm k D`:
   `(κ - δ) ^ 2 ∑ (w k layerNorm k D) ^ 2 ≤ ∑ (w k σ k) ^ 2` and
   `layerNorm k D ≤ sqrt (∑ (w j σ j) ^ 2) / ((κ - δ) w k)`, for weights `w` and rows `δ < κ`
   as in root 2091.

## The field it works towards

The second differences `φ x` of the backgrounds at three coarse fields: the fields `h2` of
`frobNorm_mixed22_stapledPath_le` (root 2046) and of the plaquette statement at three
backgrounds (root 2042), and through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). Root 2088 gives the system of the
second difference layer by layer, which bounds it when the rows of the couplings are below the
modulus of a layer. Here the modulus is that of the whole energy along `tailPart m D`, and the
couplings are of any size, as in root 2091 for the first differences. For `D = xp + xm - 2 x0`
the point `xp - D` is the reflection `2 x0 - xm`, and the sources are of the order of the
squares of the first differences plus the second difference of the three changes.

## Domain of the theorems

Every finite index type with a map to the numbers of its layers, all functions `Φ`, `Γm`,
`Γ0`, `Γp` of a point and a vector, all points and vectors.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D

noncomputable section

variable {ι : Type*}

/-! ## Section 1. The tail inequality of the second difference of three points -/

/-- The part of a vector on the layers from `m` on. -/
def tailPart (lay : ι → ℕ) (m : ℕ) (D : ι → ℝ) : ι → ℝ := fun i ↦ if m ≤ lay i then D i else 0

/-- **THE TAIL INEQUALITY OF THE SECOND DIFFERENCE OF THREE POINTS.** For first variations `Φ`
    of an energy and `Γm`, `Γ0`, `Γp` of three changes, three points `xm`, `x0`, `xp` at which
    the first variations of the three changed energies vanish along the part `d` of a vector
    `D` on the layers from `m` on: if `Φ` is monotone along `d` with the modulus `κ` (the
    number `Q` is the square of the length of `d`), its change from `xp - d` to `xp - D` along
    `d` is at most `C` (the couplings across the cut at `m`), and the second difference of `Φ`
    over `xp - D`, `x0`, `xm` along `d` plus the second difference of the first variations of
    the changes is at most `R`, then `κ Q ≤ C + R`. -/
theorem second_difference_tail_inequality {Φ Γm Γ0 Γp : (ι → ℝ) → (ι → ℝ) → ℝ}
    {κ Q C R : ℝ} {xm x0 xp D d : ι → ℝ}
    (hcp : Φ xp d + Γp xp d = 0) (hcm : Φ xm d + Γm xm d = 0) (hc0 : Φ x0 d + Γ0 x0 d = 0)
    (hmono : κ * Q ≤ Φ xp d - Φ (fun i ↦ xp i - d i) d)
    (hcross : |Φ (fun i ↦ xp i - d i) d - Φ (fun i ↦ xp i - D i) d| ≤ C)
    (hrest : |Φ (fun i ↦ xp i - D i) d + Φ xm d - 2 * Φ x0 d| +
      |Γp xp d + Γm xm d - 2 * Γ0 x0 d| ≤ R) :
    κ * Q ≤ C + R := by
  have a1 := neg_abs_le (Φ (fun i ↦ xp i - D i) d + Φ xm d - 2 * Φ x0 d)
  have a2 := neg_abs_le (Γp xp d + Γm xm d - 2 * Γ0 x0 d)
  have a3 := (abs_le.mp hcross).1
  linarith

/-! ## Section 2. The second difference under weights -/

variable [Fintype ι]

/-- **THE SECOND DIFFERENCE OF THREE POINTS OF MINIMUM DECAYS, FROM THE JOINT MODULUS.** For
    layers numbered below `n`: if at every cut `m < n` the hypotheses of
    `second_difference_tail_inequality` hold along `tailPart m D`, with the square of the
    length `∑_{k ≥ m} layerNorm k D ^ 2`, the couplings across the cut
    `∑_{k ≥ m} ∑_{j < m} layerNorm k D (ℓ k j layerNorm j D)` and the sources
    `∑_{k ≥ m} σ k layerNorm k D`, then with weights `w`, numbers `s k j` and `δ < κ` as in
    `le_of_weighted_tail_system`:
    `layerNorm k D ≤ sqrt (∑ (w j σ j) ^ 2) / ((κ - δ) w k)` on every layer. -/
theorem second_difference_decay_of_tails (lay : ι → ℕ) {n : ℕ}
    {Φ Γm Γ0 Γp : (ι → ℝ) → (ι → ℝ) → ℝ} {ℓ s : ℕ → ℕ → ℝ} {σ w : ℕ → ℝ} {κ δ : ℝ}
    {xm x0 xp D : ι → ℝ}
    (hℓ : ∀ k j, 0 ≤ ℓ k j)
    (hw : ∀ k, 0 < w k) (hwmono : ∀ k, w k ≤ w (k + 1))
    (hs0 : ∀ k j, 0 ≤ s k j)
    (hs : ∀ k j, j < k → w k ^ 2 - w j ^ 2 ≤ s k j * (w k * w j))
    (hrow : ∀ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if j < k then ℓ k j * s k j else 0) +
        (∑ j ∈ Finset.range n, if k < j then ℓ j k * s j k else 0) ≤ 2 * δ)
    (hδ : δ < κ)
    (hcp : ∀ m ∈ Finset.range n,
      Φ xp (tailPart lay m D) + Γp xp (tailPart lay m D) = 0)
    (hcm : ∀ m ∈ Finset.range n,
      Φ xm (tailPart lay m D) + Γm xm (tailPart lay m D) = 0)
    (hc0 : ∀ m ∈ Finset.range n,
      Φ x0 (tailPart lay m D) + Γ0 x0 (tailPart lay m D) = 0)
    (hmono : ∀ m ∈ Finset.range n,
      κ * ∑ k ∈ Finset.range n, (if m ≤ k then layerNorm lay k D ^ 2 else 0) ≤
        Φ xp (tailPart lay m D) -
          Φ (fun i ↦ xp i - tailPart lay m D i) (tailPart lay m D))
    (hcross : ∀ m ∈ Finset.range n,
      |Φ (fun i ↦ xp i - tailPart lay m D i) (tailPart lay m D) -
          Φ (fun i ↦ xp i - D i) (tailPart lay m D)| ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
          ∑ j ∈ Finset.range n,
            (if j < m then layerNorm lay k D * (ℓ k j * layerNorm lay j D) else 0)
          else 0))
    (hrest : ∀ m ∈ Finset.range n,
      |Φ (fun i ↦ xp i - D i) (tailPart lay m D) + Φ xm (tailPart lay m D) -
          2 * Φ x0 (tailPart lay m D)| +
        |Γp xp (tailPart lay m D) + Γm xm (tailPart lay m D) -
          2 * Γ0 x0 (tailPart lay m D)| ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then σ k * layerNorm lay k D else 0)) :
    (κ - δ) ^ 2 * ∑ k ∈ Finset.range n, (w k * layerNorm lay k D) ^ 2 ≤
        ∑ k ∈ Finset.range n, (w k * σ k) ^ 2 ∧
      ∀ k ∈ Finset.range n, layerNorm lay k D ≤
        Real.sqrt (∑ j ∈ Finset.range n, (w j * σ j) ^ 2) / ((κ - δ) * w k) := by
  have htail : ∀ m ∈ Finset.range n,
      κ * ∑ k ∈ Finset.range n, (if m ≤ k then layerNorm lay k D ^ 2 else 0) ≤
        ∑ k ∈ Finset.range n, (if m ≤ k then
            ∑ j ∈ Finset.range n,
              (if j < m then layerNorm lay k D * (ℓ k j * layerNorm lay j D) else 0)
            else 0) +
          ∑ k ∈ Finset.range n, (if m ≤ k then σ k * layerNorm lay k D else 0) :=
    fun m hm ↦ second_difference_tail_inequality (hcp m hm) (hcm m hm) (hc0 m hm) (hmono m hm)
      (hcross m hm) (hrest m hm)
  have ha : ∀ k, 0 ≤ layerNorm lay k D := fun k ↦ layerNorm_nonneg lay k D
  exact ⟨weighted_sq_le_of_tail_system (a := fun k ↦ layerNorm lay k D) ha hℓ hw hwmono hs0
      hs hrow hδ htail,
    fun k hk ↦ le_of_weighted_tail_system (a := fun k ↦ layerNorm lay k D) ha hℓ hw hwmono
      hs0 hs hrow hδ htail hk⟩

end

end Aperanton.SecondDifferenceOfThreePointsOfMinimumDecaysFromTheJointModulusByTailSums4D
