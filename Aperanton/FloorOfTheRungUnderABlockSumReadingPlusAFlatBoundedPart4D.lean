/-
  Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D
  The floor of the rung under a reading that is the sum over the block plus a part the flat
  form bounds: on every periodic box of four dimensions with even sides, for a field `X` of
  complex matrices on the links, a weight `a ≥ 0`, and any family `τ (y, μ)` of matrices with
  `Σ ‖τ‖² ≤ C · flat form of X`, `C > 0`:
  `min 1 (min (8a) (4/C)) ‖X‖² ≤ flat form of X + a Σ_{y, μ} ‖Σ_ε X (2y + ε, μ) + τ (y, μ)‖²`.
  The reading of the stapled block map at the identity is of this form: along its direction it
  is the sum over the sixteen sites of the block, and its transport out and back is a mean of
  differences of the field over two steps.
-/
import Aperanton.BalabanBlockPropagatorCoercivity4D

set_option linter.style.header false

/-!
# The floor of the rung under a block-sum reading plus a flat-bounded part

## What it binds
Root 1347's flat form `flatFeynmanForm`, its norm `linkL2NormSq`, its blocks of sixteen sites
(`blockSiteEquiv`), its block penalty `blockAvgPenalty γ X = (γ/16) Σ ‖Σ_ε X (2y + ε, μ)‖²` and
its two-sided bound `flat_balaban_block_coercivity_and_ceiling`.

## The statement it supplies
Root 1262 names the lower bound of the rung `H₀ + a P₀† P₀` uniform in the box. Root 469's
stapled block map reads, at the identity, on the coarse link `(y, μ)`: one eighth of the sum of
the field of the direction `μ` over the sixteen sites of the block, plus the mean over its 192
paths of the transport out at `2y` minus the transport back at `2y + 2e_μ`. This module holds
the lower bound for every reading of that form, from one number `C` that bounds the second
part by the flat form.

## What it proves
* `FB1` (`frobNormSqC_le_two_add`). For complex matrices `u`, `v`:
  `‖u‖² ≤ 2 ‖u + v‖² + 2 ‖v‖²`.
* `FB2` (`flat_blockSum_perturbed_floor`). THE FLOOR UNDER A FLAT-BOUNDED PART. With
  `Σ_{y, μ} ‖τ (y, μ)‖² ≤ C · flatFeynmanForm X`, `C > 0`, `a ≥ 0`:
  `min 1 (min (8a) (4/C)) · ‖X‖²
    ≤ flatFeynmanForm X + a Σ_{y, μ} ‖Σ_ε X (2y + ε, μ) + τ (y, μ)‖²`.
  The constant does not depend on the sides of the box.

## From which hypotheses
`FB1`: none. `FB2`: `a ≥ 0`, `C > 0`, the bound of `τ` by the flat form.

## How it meets the other roots
With `c = min 1 (min (8a) (4/C))`, root 1347's bound at `γ = 2c` reads
`2c ‖X‖² ≤ flat + (c/8) Σ ‖Σ_ε X‖²`; `FB1` turns the block sums into the readings and `τ`, the
bound of `τ` returns the flat form, and `c C ≤ 4`, `c ≤ 8a` close it. Root 1512 holds the
floor for the path block map of root 458; this module holds it for the block sum of the
stapled map with a flat-bounded part beside it.

## The domain of the theorems
Every periodic box of four dimensions with even sides, every matrix size.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D

namespace Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

/-- `FB1` (`frobNormSqC_le_two_add`). `‖u‖² ≤ 2 ‖u + v‖² + 2 ‖v‖²`. -/
theorem frobNormSqC_le_two_add {d : ℕ} (u v : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC u ≤ 2 * frobNormSqC (u + v) + 2 * frobNormSqC v := by
  unfold frobNormSqC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((u i j).re + 2 * (v i j).re), sq_nonneg ((u i j).im + 2 * (v i j).im)]

/-- `FB2` (`flat_blockSum_perturbed_floor`). THE FLOOR OF THE RUNG UNDER A READING THAT IS THE
SUM OVER THE BLOCK PLUS A PART THE FLAT FORM BOUNDS, uniform in the box. -/
theorem flat_blockSum_perturbed_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] {d : ℕ} {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (τ : Torus4D N → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hτ : ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (τ y μ) ≤ C * flatFeynmanForm X) :
    min 1 (min (8 * a) (4 / C)) * linkL2NormSq X
      ≤ flatFeynmanForm X + a * ∑ y : Torus4D N, ∑ μ : Fin 4,
          frobNormSqC ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)) + τ y μ) := by
  have hc0 : 0 ≤ min 1 (min (8 * a) (4 / C)) :=
    le_min zero_le_one (le_min (by positivity) (by positivity))
  have hc1 : min 1 (min (8 * a) (4 / C)) ≤ 1 := min_le_left _ _
  have hc2 : min 1 (min (8 * a) (4 / C)) ≤ 8 * a :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : min 1 (min (8 * a) (4 / C)) ≤ 4 / C :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcC : min 1 (min (8 * a) (4 / C)) * C ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right hc3 hC.le
    rwa [div_mul_cancel₀ _ hC.ne'] at h
  have hB := (flat_balaban_block_coercivity_and_ceiling (γ := 2 * min 1 (min (8 * a) (4 / C)))
    (by positivity) X).1
  rw [min_eq_right (by linarith : 2 * min 1 (min (8 * a) (4 / C)) ≤ 2)] at hB
  unfold blockAvgPenalty at hB
  have hP := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Torus4D N))) ↦
    Finset.sum_le_sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦
      frobNormSqC_le_two_add (∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)) (τ y μ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hP
  have hF0 : 0 ≤ flatFeynmanForm X :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _
  have hQ0 : 0 ≤ ∑ y : Torus4D N, ∑ μ : Fin 4,
      frobNormSqC ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ)) + τ y μ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _
  have e1 := mul_le_mul_of_nonneg_left hP hc0
  have e2 := mul_le_mul_of_nonneg_left hτ hc0
  have e3 := mul_le_mul_of_nonneg_right hcC hF0
  have e4 := mul_le_mul_of_nonneg_right hc2 hQ0
  nlinarith [hB, e1, e2, e3, e4]

end Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D
