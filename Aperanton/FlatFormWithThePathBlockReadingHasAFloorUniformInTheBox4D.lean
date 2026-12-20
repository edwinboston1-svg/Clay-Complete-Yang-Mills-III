/-
  Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D
  The flat form with the reading of the path block map has a floor uniform in the box: the
  block map of the Wilson block step (root 458's `pathBlockConf`) reads, on the coarse link
  `(y, μ)`, the product of the two fine links of the direction `μ` that leave the doubled site;
  at the identity its reading of a field `X` on the links is the sum `X (2y, μ) + X (2y + e_μ, μ)`.
  On every periodic box of four dimensions with even sides, for every `a ≥ 0`:
  `min (2/17) (a/8) ‖X‖² ≤ flat form of X + a Σ ‖X (2y, μ) + X (2y + e_μ, μ)‖²`,
  with a constant that does not depend on the sides.
-/
import Aperanton.BalabanBlockPropagatorCoercivity4D

set_option linter.style.header false

/-!
# The flat form with the path-block reading has a floor uniform in the box

## What it binds
Root 1347's cube inequality `2 · cubeVar ≤ cubeEnergy` (`hypercube_poincare_exact`), its
blocks of sixteen sites (`blockSiteEquiv`, `stepTorus_blockSite_false`), its flat form of a
field of complex matrices on the links (`flatFeynmanForm`) and its norm (`linkL2NormSq`); and
the reading at the identity of root 458's path block map `pathBlockConf`, the map of the
Wilson block step: the coarse link `(y, μ)` reads the two fine links `(2y, μ)` and
`(2y + e_μ, μ)`.

## The statement it supplies
Root 1262 names, among the statements the block step asks beyond its telescope, the lower
bound of the rung `H₀ + a P₀† P₀` uniform in the box. This module holds it for the flat form
`H₀` of root 1347 and for `P₀` the reading of the path block map at the identity, on the form
of a link field, as root 1347's `BBC2` holds it for the average over a block.

## What it proves
* `PR1` (`cube_pathReading_real`). For a real function `φ` on the sixteen corners of the cube
  and two different corners `ε₀`, `ε₁`:
  `Σ φ² ≤ (17/2) · cubeEnergy φ + 8 (φ ε₀ + φ ε₁)²`.
* `PR2` (`cube_pathReading_matrix`). The same for a function with values in the complex
  `d × d` matrices, with the squared Frobenius norms.
* `PR3` (`pathReadPenalty`, `flat_pathBlock_floor`). THE FLOOR OF THE RUNG OF THE PATH BLOCK
  MAP. On a periodic box with even sides `2 N μ`, for a field `X` of complex matrices on the
  links and `a ≥ 0`, with `pathReadPenalty a X = a Σ_{y, μ} ‖X (2y, μ) + X (2y + e_μ, μ)‖²`:
  `min (2/17) (a/8) · ‖X‖² ≤ flatFeynmanForm X + pathReadPenalty a X`.

## From which hypotheses
`PR1`, `PR2`: the two corners are different. `PR3`: `a ≥ 0`.

## How it meets the other roots
The mean of `φ` over the cube is half the reading minus half the two deviations at the read
corners, so `16 mean² ≤ 8 reading² + 16 cubeVar`, and `Σ φ² = cubeVar + 16 mean²`; root 1347's
cube inequality turns `cubeVar` into half the energy of the edges of the block. Root 1509
carries a floor of the fine operator to the coarse one, root 1511 keeps a floor at every level
of a tower; here the first rung of the map of the Wilson block step has its floor, at every
side.

## The domain of the theorems
Every periodic box of four dimensions with even sides, every matrix size, every `a ≥ 0`.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open Aperanton.BalabanBlockPropagatorCoercivity4D

namespace Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D

/-- `PR1` (`cube_pathReading_real`). The sum of the squares over the cube of sixteen corners
is at most `17/2` times the energy of the edges plus `8` times the squared reading at two
different corners. -/
theorem cube_pathReading_real (φ : Cube 4 → ℝ) (ε₀ ε₁ : Cube 4) (h01 : ε₀ ≠ ε₁) :
    ∑ ε : Cube 4, (φ ε) ^ 2 ≤ 17 / 2 * cubeEnergy 4 φ + 8 * (φ ε₀ + φ ε₁) ^ 2 := by
  have hsplit : ∑ ε : Cube 4, (φ ε) ^ 2
      = cubeVar 4 φ + (2 : ℝ) ^ 4 * (cubeMean 4 φ) ^ 2 := by
    have h := sum_cube_sq_sub_const 4 φ 0
    simpa using h
  have hE := hypercube_poincare_exact 4 φ
  have hpair : (φ ε₀ - cubeMean 4 φ) ^ 2 + (φ ε₁ - cubeMean 4 φ) ^ 2 ≤ cubeVar 4 φ :=
    calc (φ ε₀ - cubeMean 4 φ) ^ 2 + (φ ε₁ - cubeMean 4 φ) ^ 2
        = ∑ x ∈ ({ε₀, ε₁} : Finset (Cube 4)), (φ x - cubeMean 4 φ) ^ 2 :=
          (Finset.sum_pair (f := fun x ↦ (φ x - cubeMean 4 φ) ^ 2) h01).symm
      _ ≤ ∑ ε : Cube 4, (φ ε - cubeMean 4 φ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ sq_nonneg _
      _ = cubeVar 4 φ := rfl
  rw [hsplit]
  nlinarith [hE, hpair,
    sq_nonneg ((φ ε₀ + φ ε₁) + ((φ ε₀ - cubeMean 4 φ) + (φ ε₁ - cubeMean 4 φ))),
    sq_nonneg ((φ ε₀ - cubeMean 4 φ) - (φ ε₁ - cubeMean 4 φ))]

/-- `PR2` (`cube_pathReading_matrix`). The same for a function with values in the complex
matrices. -/
theorem cube_pathReading_matrix {d : ℕ} (Φ : Cube 4 → Matrix (Fin d) (Fin d) ℂ)
    (ε₀ ε₁ : Cube 4) (h01 : ε₀ ≠ ε₁) :
    ∑ ε : Cube 4, frobNormSqC (Φ ε)
      ≤ 17 / 2 * (∑ α : Fin 4,
          ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
            frobNormSqC (Φ (Function.update ε α true) - Φ ε))
        + 8 * frobNormSqC (Φ ε₀ + Φ ε₁) := by
  have hsum_L : ∑ ε : Cube 4, frobNormSqC (Φ ε)
      = ∑ i : Fin d, ∑ j : Fin d,
        ((∑ ε : Cube 4, (Φ ε i j).re ^ 2) + (∑ ε : Cube 4, (Φ ε i j).im ^ 2)) := by
    unfold frobNormSqC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
  have hsum_E : (∑ α : Fin 4,
      ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
        frobNormSqC (Φ (Function.update ε α true) - Φ ε))
      = ∑ i : Fin d, ∑ j : Fin d, (cubeEnergy 4 (fun ε ↦ (Φ ε i j).re)
          + cubeEnergy 4 (fun ε ↦ (Φ ε i j).im)) := by
    unfold frobNormSqC cubeEnergy
    have h1 : ∀ α : Fin 4,
        (∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
          ∑ i : Fin d, ∑ j : Fin d,
            (((Φ (Function.update ε α true) - Φ ε) i j).re ^ 2
              + ((Φ (Function.update ε α true) - Φ ε) i j).im ^ 2))
        = ∑ i : Fin d, ∑ j : Fin d,
          ((∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
              ((Φ (Function.update ε α true) i j).re - (Φ ε i j).re) ^ 2)
            + (∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
              ((Φ (Function.update ε α true) i j).im - (Φ ε i j).im) ^ 2)) := by
      intro α
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
  have hsum_P : frobNormSqC (Φ ε₀ + Φ ε₁)
      = ∑ i : Fin d, ∑ j : Fin d, (((Φ ε₀ i j).re + (Φ ε₁ i j).re) ^ 2
          + ((Φ ε₀ i j).im + (Φ ε₁ i j).im) ^ 2) := by
    unfold frobNormSqC
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  rw [hsum_L, hsum_E, hsum_P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hre := cube_pathReading_real (fun ε ↦ (Φ ε i j).re) ε₀ ε₁ h01
  have him := cube_pathReading_real (fun ε ↦ (Φ ε i j).im) ε₀ ε₁ h01
  linarith

/-- The reading of the path block map at the identity, with the weight `a`: on the coarse
link `(y, μ)` the sum of the field on the two fine links `(2y, μ)` and `(2y + e_μ, μ)`. -/
def pathReadPenalty {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (a : ℝ)
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  a * ∑ y : Torus4D N, ∑ μ : Fin 4,
    frobNormSqC (X (blockSiteEquiv (y, (fun _ ↦ false : Cube 4)), μ)
      + X (blockSiteEquiv (y, Function.update (fun _ ↦ false : Cube 4) μ true), μ))

/-- `PR3` (`flat_pathBlock_floor`). THE FLOOR OF THE RUNG OF THE PATH BLOCK MAP, UNIFORM IN
THE BOX: `min (2/17) (a/8) ‖X‖² ≤ flatFeynmanForm X + pathReadPenalty a X`. -/
theorem flat_pathBlock_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    letI : ∀ μ, NeZero (2 * N μ) :=
      fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩
    min (2 / 17) (a / 8) * linkL2NormSq X ≤ flatFeynmanForm X + pathReadPenalty a X := by
  let : ∀ μ, NeZero (2 * N μ) := fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩
  have hL2 : linkL2NormSq X = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ ε : Cube 4,
      frobNormSqC (X (blockSiteEquiv (y, ε), μ)) := by
    unfold linkL2NormSq
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv (N := N)),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  have hfeyn_ge : ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ α : Fin 4,
      ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
        frobNormSqC (X (blockSiteEquiv (y, Function.update ε α true), μ)
          - X (blockSiteEquiv (y, ε), μ)) ≤ flatFeynmanForm X := by
    unfold flatFeynmanForm
    have hre : ∀ μ α : Fin 4, ∑ x : Torus4D (fun ν ↦ 2 * N ν),
        frobNormSqC (X (stepTorus x α, μ) - X (x, μ))
        = ∑ y : Torus4D N, ∑ ε : Cube 4,
          frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ)
            - X (blockSiteEquiv (y, ε), μ)) := by
      intro μ α
      rw [← Equiv.sum_comp (blockSiteEquiv (N := N)), Fintype.sum_prod_type]
    simp_rw [hre]
    have hswap : (∑ μ : Fin 4, ∑ α : Fin 4, ∑ y : Torus4D N, ∑ ε : Cube 4,
        frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ)
          - X (blockSiteEquiv (y, ε), μ)))
        = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ε : Cube 4,
          frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ)
            - X (blockSiteEquiv (y, ε), μ)) := by
      rw [Finset.sum_comm]
      have h1 : ∀ α : Fin 4, (∑ μ : Fin 4, ∑ y : Torus4D N, ∑ ε : Cube 4,
          frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ)
            - X (blockSiteEquiv (y, ε), μ)))
          = ∑ y : Torus4D N, ∑ μ : Fin 4, ∑ ε : Cube 4,
            frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ)
              - X (blockSiteEquiv (y, ε), μ)) := fun α ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun μ _ ↦
      Finset.sum_le_sum fun α _ ↦ ?_
    have hsub : (∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
        frobNormSqC (X (blockSiteEquiv (y, Function.update ε α true), μ)
          - X (blockSiteEquiv (y, ε), μ)))
        = ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
          frobNormSqC (X (stepTorus (blockSiteEquiv (y, ε)) α, μ)
            - X (blockSiteEquiv (y, ε), μ)) := by
      refine Finset.sum_congr rfl fun ε hε ↦ ?_
      rw [stepTorus_blockSite_false y ε α (Finset.mem_filter.mp hε).2]
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ frobNormSqC_nonneg _
  have hblock : ∀ (y : Torus4D N) (μ : Fin 4),
      ∑ ε : Cube 4, frobNormSqC (X (blockSiteEquiv (y, ε), μ))
        ≤ 17 / 2 * (∑ α : Fin 4,
            ∑ ε ∈ (Finset.univ : Finset (Cube 4)).filter (fun ε ↦ ε α = false),
              frobNormSqC (X (blockSiteEquiv (y, Function.update ε α true), μ)
                - X (blockSiteEquiv (y, ε), μ)))
          + 8 * frobNormSqC (X (blockSiteEquiv (y, (fun _ ↦ false : Cube 4)), μ)
              + X (blockSiteEquiv (y, Function.update (fun _ ↦ false : Cube 4) μ true), μ)) := by
    intro y μ
    refine cube_pathReading_matrix (fun ε ↦ X (blockSiteEquiv (y, ε), μ))
      (fun _ ↦ false) (Function.update (fun _ ↦ false) μ true) ?_
    intro h
    have h2 := congrFun h μ
    simp at h2
  have hsum_blk := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Torus4D N))) ↦
    Finset.sum_le_sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) ↦ hblock y μ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_blk
  have hF0 : 0 ≤ flatFeynmanForm X :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _
  have hR0 : 0 ≤ ∑ y : Torus4D N, ∑ μ : Fin 4,
      frobNormSqC (X (blockSiteEquiv (y, (fun _ ↦ false : Cube 4)), μ)
        + X (blockSiteEquiv (y, Function.update (fun _ ↦ false : Cube 4) μ true), μ)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ frobNormSqC_nonneg _
  have hc0 : 0 ≤ min (2 / 17 : ℝ) (a / 8) := le_min (by norm_num) (by positivity)
  have hc1 : min (2 / 17 : ℝ) (a / 8) ≤ 2 / 17 := min_le_left _ _
  have hc2 : min (2 / 17 : ℝ) (a / 8) ≤ a / 8 := min_le_right _ _
  have hLle : linkL2NormSq X ≤ 17 / 2 * flatFeynmanForm X
      + 8 * ∑ y : Torus4D N, ∑ μ : Fin 4,
        frobNormSqC (X (blockSiteEquiv (y, (fun _ ↦ false : Cube 4)), μ)
          + X (blockSiteEquiv (y, Function.update (fun _ ↦ false : Cube 4) μ true), μ)) := by
    rw [hL2]
    linarith
  have e1 := mul_le_mul_of_nonneg_left hLle hc0
  have hcF := mul_le_mul_of_nonneg_right hc1 hF0
  have hcR := mul_le_mul_of_nonneg_right hc2 hR0
  unfold pathReadPenalty
  linarith

end Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D
