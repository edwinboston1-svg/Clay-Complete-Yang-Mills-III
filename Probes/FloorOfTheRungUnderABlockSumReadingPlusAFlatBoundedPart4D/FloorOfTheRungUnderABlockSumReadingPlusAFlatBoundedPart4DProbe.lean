/-
  Known answers of root 1515, FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D.
  KA1: at `v = 0` the inequality of two matrices reads `‖u‖² ≤ 2 ‖u + 0‖² + 2 ‖0‖²`.
  KA2: with the part `τ = 0`, which the flat form bounds with every `C > 0`, the floor at
       `a = 1`, `C = 4` is `min 1 (min 8 1) = 1`: an instance of the statement on the block sum
       alone.
  KA3: the constant at `a = 1/8`, `C = 4` is `1`: `min 1 (min (8 · (1/8)) (4/4)) = 1`.
-/
import Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D

namespace Aperanton.BlockSumFloorProbe

/-- KA1. -/
theorem ka1 {d : ℕ} (u : Matrix (Fin d) (Fin d) ℂ) :
    frobNormSqC u ≤ 2 * frobNormSqC (u + 0) + 2 * frobNormSqC (0 : Matrix (Fin d) (Fin d) ℂ) :=
  frobNormSqC_le_two_add u 0

/-- KA2. -/
theorem ka2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    min 1 (min (8 * 1) (4 / 4)) * linkL2NormSq X
      ≤ flatFeynmanForm X + 1 * ∑ y : Torus4D N, ∑ μ : Fin 4,
          frobNormSqC ((∑ ε : Cube 4, X (blockSiteEquiv (y, ε), μ))
            + (fun (_ : Torus4D N) (_ : Fin 4) ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) y μ) := by
  refine flat_blockSum_perturbed_floor zero_le_one (by norm_num) X (fun _ _ ↦ 0) ?_
  have h0 : frobNormSqC (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [frobNormSqC]
  have hF0 : 0 ≤ flatFeynmanForm X :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _
  simp only [h0, Finset.sum_const_zero]
  positivity

/-- KA3. -/
theorem ka3 : min (1 : ℝ) (min (8 * (1 / 8)) (4 / 4)) = 1 := by norm_num

end Aperanton.BlockSumFloorProbe

#print axioms Aperanton.BlockSumFloorProbe.ka1
#print axioms Aperanton.BlockSumFloorProbe.ka2
#print axioms Aperanton.BlockSumFloorProbe.ka3
