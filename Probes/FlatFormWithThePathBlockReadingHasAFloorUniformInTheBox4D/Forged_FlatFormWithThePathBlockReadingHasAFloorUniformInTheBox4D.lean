/-
  A forged claim against root 1512, FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below drops the reading from the bound of the
  cube: the sum of the squares at most `17/2` times the energy of the edges. At the constant
  function one the sum is 16 and the energy is zero, so the claim is false. The compile is to
  end with LEAN_RC=1 and one error, a type mismatch at the term of the claim (the statement of
  `cube_pathReading_real` carries the term `8 (φ ε₀ + φ ε₁)²`).
-/
import Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D

theorem forged_cube_without_reading (φ : Cube 4 → ℝ) (ε₀ ε₁ : Cube 4) (h01 : ε₀ ≠ ε₁) :
    ∑ ε : Cube 4, (φ ε) ^ 2 ≤ 17 / 2 * cubeEnergy 4 φ :=
  cube_pathReading_real φ ε₀ ε₁ h01
