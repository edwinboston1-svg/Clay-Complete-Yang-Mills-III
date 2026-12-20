/-
  Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
  The telescope of one block step on the direct sum of the instrument's momentum triples: the
  second-order coefficient of a block-diagonal matrix of jets is the sum of the coefficients of
  its blocks; a block-diagonal complex matrix of blocks of positive real form has a positive
  real form; so for every finite family of momentum triples, every map of jets from the direct
  sum of the instrument's fluctuations at those triples to a coarse index type, with the map
  back its conjugate transpose at zero amplitude, and every positive sharpness, the sum of the
  instrument's second-order coefficients at the triples is the rung's number plus the
  coefficient of the operator the coarse fluctuations are left with.
-/
import Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

set_option linter.style.header false

/-!
# The telescope of one block step on the direct sum of the instrument's triples

## What it binds
Root 1247's second-order coefficient `logDetJet2` and its formal logarithm `jetLog2`
(`jetLog2_det`, `jetLog2_mul`, `det_c0`, `c0Hom`), its operators `vecOp` and `ghOp`; root
1509's forms (`reForm`, `PosRe`, `reForm_nonneg_of_posRe`, `det_ne_zero_of_posRe`); root
1510's positive form of the two operators and its telescope from a positive form
(`posRe_vecOp_c0`, `posRe_ghOp_c0`, `logDetJet2_telescope_of_posRe`,
`posRe_coarse_of_posRe`); Mathlib's `Matrix.blockDiagonal`.

## The hypothesis fields it supplies
A block step of the path block map in the directions 2, 3, 4 joins the eight momentum triples
with the phases `(± E2, ± E3, ± E4)`, so its fine operator is the block-diagonal matrix of the
instrument's operators at those triples. This module supplies, on that block-diagonal
operator and on every other finite family of triples, the field `h` (a form of positive real
part at zero amplitude) of root 1510's `logDetJet2_telescope_of_posRe` and
`posRe_coarse_of_posRe`, and with it the fields `hH`, `hHa` of root 1262's
`logDetJet2_telescope`.

## What it proves
* `DS1` (`c0_prod`, `jetLog2_one`, `jetLog2_prod`). The formal logarithm of a finite product
  of jets with nonzero values at zero is the sum of the formal logarithms.
* `DS2` (`map_c0_blockDiagonal`, `det_c0_blockDiagonal_ne_zero`, `logDetJet2_blockDiagonal`).
  The second-order coefficient of a block-diagonal matrix of jets whose blocks are invertible
  at zero amplitude is the sum of the coefficients of the blocks.
* `DS3` (`blockDiagonal_mulVec_apply`, `reForm_blockDiagonal`, `posRe_blockDiagonal`). The
  real part of the form of a block-diagonal complex matrix at `w` is the sum of the forms of
  the blocks at the slices of `w`; blocks of positive real form give a positive real form.
* `DS4` (`posRe_blockDiagonal_vecOp_c0`, `posRe_blockDiagonal_ghOp_c0`,
  `sum_logDetJet2_vecOp_eq_telescope`, `sum_logDetJet2_ghOp_eq_telescope`). THE TELESCOPE ON
  THE DIRECT SUM. At every side `N ≥ 3`, for every finite family `S` of momentum triples,
  every finite coarse index type, every map `P` of jets with the map back `Pd` its conjugate
  transpose at zero amplitude and every sharpness `a > 0`, with `H` the block-diagonal matrix
  of the vector operators (or of the ghost operators) at the triples of `S`:
  `Σ_s logDetJet2 (operator at S s) = logDetJet2 (H + a Pd P)
    + logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd)`.

## From which hypotheses
`DS1`, `DS2`: a field of characteristic zero, the values at zero not zero. `DS3`: complex
matrices. `DS4`: `N ≥ 3`, `a > 0`, `Pd = P†` at zero amplitude.

## How it meets the other roots
Root 1512 holds the floor of the rung of the path block map at the identity on the flat form.
The reading of the path block map in the instrument's letters (its coefficients `1`,
`1 + jexp D E2 true (cos2 D (2X))`, `1 + C E3`, `1 + C E4` at the fine sites `2X`, `2X + 1`)
is a map of jets on the direct sum of eight triples; `DS4` holds for it as for every map.

## The domain of the theorems
`DS1` to `DS3`: every finite index types. `DS4`: every side `N ≥ 3`, every finite family of
triples, both values of the two switches of the vector operator.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

namespace Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

/-! ### The formal logarithm of a finite product -/

/-- `DS1` (`c0_prod`). The value at zero of a finite product of jets is the product of the
values at zero. -/
theorem c0_prod {o : Type*} {F : Type*} [Field F] (s : Finset o) (u : o → Jet2 F) :
    (∏ k ∈ s, u k).c0 = ∏ k ∈ s, (u k).c0 :=
  map_prod c0Hom u s

/-- `DS1` (`jetLog2_one`). The formal logarithm of one is zero. -/
theorem jetLog2_one {F : Type*} [Field F] : jetLog2 (1 : Jet2 F) = 0 := by
  have h := jetLog2_constHom (1 : F)
  rw [map_one] at h
  exact h

/-- `DS1` (`jetLog2_prod`). The formal logarithm of a finite product of jets with nonzero
values at zero is the sum of the formal logarithms. -/
theorem jetLog2_prod {o : Type*} {F : Type*} [Field F] [CharZero F] (s : Finset o)
    (u : o → Jet2 F) (hu : ∀ k ∈ s, (u k).c0 ≠ 0) :
    jetLog2 (∏ k ∈ s, u k) = ∑ k ∈ s, jetLog2 (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, jetLog2_one]
  | insert k s hk ih =>
    have hk0 : (u k).c0 ≠ 0 := hu k (Finset.mem_insert_self k s)
    have hs0 : (∏ j ∈ s, u j).c0 ≠ 0 := by
      rw [c0_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hk, Finset.sum_insert hk, jetLog2_mul hk0 hs0,
      ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)]

/-! ### A block-diagonal matrix of jets -/

/-- `DS2` (`map_c0_blockDiagonal`). The value at zero amplitude of a block-diagonal matrix of
jets is the block-diagonal matrix of the values at zero amplitude. -/
theorem map_c0_blockDiagonal {m o : Type*} [DecidableEq o] {F : Type*} [Field F]
    (M : o → Matrix m m (Jet2 F)) :
    (Matrix.blockDiagonal M).map Jet2.c0 = Matrix.blockDiagonal fun k ↦ (M k).map Jet2.c0 := by
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [Matrix.map_apply, Matrix.blockDiagonal_apply]
  split_ifs
  · rfl
  · rfl

/-- `DS2` (`det_c0_blockDiagonal_ne_zero`). A block-diagonal matrix of jets whose blocks are
invertible at zero amplitude is invertible at zero amplitude. -/
theorem det_c0_blockDiagonal_ne_zero {m o : Type*} [Fintype m] [Fintype o] [DecidableEq m]
    [DecidableEq o] {F : Type*} [Field F] (M : o → Matrix m m (Jet2 F))
    (h : ∀ k, det ((M k).map Jet2.c0) ≠ 0) :
    det ((Matrix.blockDiagonal M).map Jet2.c0) ≠ 0 := by
  rw [map_c0_blockDiagonal, Matrix.det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ h k

/-- `DS2` (`logDetJet2_blockDiagonal`). THE SECOND-ORDER COEFFICIENT OF A BLOCK-DIAGONAL MATRIX
OF JETS IS THE SUM OF THE COEFFICIENTS OF ITS BLOCKS. -/
theorem logDetJet2_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq m]
    [DecidableEq o] {F : Type*} [Field F] [CharZero F] (M : o → Matrix m m (Jet2 F))
    (h : ∀ k, det ((M k).map Jet2.c0) ≠ 0) :
    logDetJet2 (Matrix.blockDiagonal M) = ∑ k, logDetJet2 (M k) := by
  rw [← jetLog2_det _ (det_c0_blockDiagonal_ne_zero M h), Matrix.det_blockDiagonal,
    jetLog2_prod Finset.univ (fun k ↦ det (M k)) fun k _ ↦ by
      rw [det_c0]
      exact h k]
  exact Finset.sum_congr rfl fun k _ ↦ jetLog2_det (M k) (h k)

/-! ### The form of a block-diagonal complex matrix -/

/-- `DS3` (`blockDiagonal_mulVec_apply`). A block-diagonal matrix acts slice by slice. -/
theorem blockDiagonal_mulVec_apply {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (M0 : o → Matrix m m ℂ) (w : m × o → ℂ) (i : m) (k : o) :
    (Matrix.blockDiagonal M0 *ᵥ w) (i, k) = (M0 k *ᵥ fun j ↦ w (j, k)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
    Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [ite_eq_left rfl]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (Ne.symm hk'), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- `DS3` (`reForm_blockDiagonal`). The real part of the form of a block-diagonal matrix is
the sum of the forms of the blocks at the slices. -/
theorem reForm_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (M0 : o → Matrix m m ℂ) (w : m × o → ℂ) :
    reForm (Matrix.blockDiagonal M0) w = ∑ k, reForm (M0 k) fun j ↦ w (j, k) := by
  unfold reForm
  rw [dotProduct, Fintype.sum_prod_type_right, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [blockDiagonal_mulVec_apply]
  rfl

/-- `DS3` (`posRe_blockDiagonal`). A block-diagonal matrix of blocks of positive real form has
a positive real form. -/
theorem posRe_blockDiagonal {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (M0 : o → Matrix m m ℂ) (h : ∀ k, PosRe (M0 k)) : PosRe (Matrix.blockDiagonal M0) := by
  intro w hw
  rw [reForm_blockDiagonal]
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hw
  have hslice : (fun j ↦ w (j, p.2)) ≠ 0 := fun h0 ↦ hp (congrFun h0 p.1)
  exact Finset.sum_pos' (fun k _ ↦ reForm_nonneg_of_posRe (h k) _)
    ⟨p.2, Finset.mem_univ _, h p.2 _ hslice⟩

/-! ### The telescope on the direct sum of the instrument's triples -/

/-- `DS4` (`posRe_blockDiagonal_vecOp_c0`). The block-diagonal matrix of the vector operators
at a finite family of momentum triples has a form of positive real part at zero amplitude. -/
theorem posRe_blockDiagonal_vecOp_c0 (N : ℕ) (hN : 3 ≤ N) (c s : Bool) {o : Type*}
    [Fintype o] [DecidableEq o] (S : o → ℕ × ℕ × ℕ) :
    PosRe ((Matrix.blockDiagonal fun k ↦
      vecOp (complexPhases N) N c s (S k).1 (S k).2.1 (S k).2.2).map Jet2.c0) := by
  rw [map_c0_blockDiagonal]
  exact posRe_blockDiagonal _ fun k ↦ posRe_vecOp_c0 N hN c s _ _ _

/-- `DS4` (`posRe_blockDiagonal_ghOp_c0`). The same for the ghost operators. -/
theorem posRe_blockDiagonal_ghOp_c0 (N : ℕ) (hN : 3 ≤ N) {o : Type*} [Fintype o]
    [DecidableEq o] (S : o → ℕ × ℕ × ℕ) :
    PosRe ((Matrix.blockDiagonal fun k ↦
      ghOp (complexPhases N) N (S k).1 (S k).2.1 (S k).2.2).map Jet2.c0) := by
  rw [map_c0_blockDiagonal]
  exact posRe_blockDiagonal _ fun k ↦ posRe_ghOp_c0 N hN _ _ _

/-- `DS4` (`sum_logDetJet2_vecOp_eq_telescope`). THE TELESCOPE OF ONE BLOCK STEP ON THE DIRECT
SUM OF THE VECTOR OPERATORS AT A FINITE FAMILY OF MOMENTUM TRIPLES: the sum of the
second-order coefficients at the triples is the rung's number plus the coefficient of the
operator the coarse fluctuations are left with. -/
theorem sum_logDetJet2_vecOp_eq_telescope (N : ℕ) (hN : 3 ≤ N) (c s : Bool) {o : Type*}
    [Fintype o] [DecidableEq o] (S : o → ℕ × ℕ × ℕ) {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m (Idx N × o) (Jet2 ℂ)) (Pd : Matrix (Idx N × o) m (Jet2 ℂ)) {a : ℝ}
    (ha : 0 < a) (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    ∑ k, logDetJet2 (vecOp (complexPhases N) N c s (S k).1 (S k).2.1 (S k).2.2)
      = logDetJet2 ((Matrix.blockDiagonal fun k ↦
            vecOp (complexPhases N) N c s (S k).1 (S k).2.1 (S k).2.2)
          + constHom ((a : ℝ) : ℂ) • (Pd * P))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (P * ((Matrix.blockDiagonal fun k ↦
                    vecOp (complexPhases N) N c s (S k).1 (S k).2.1 (S k).2.2)
                  + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)) := by
  rw [← logDetJet2_blockDiagonal _ fun k ↦ vecOp_det_c0_ne_zero N hN c s _ _ _]
  exact logDetJet2_telescope_of_posRe _ P Pd ha hPd (posRe_blockDiagonal_vecOp_c0 N hN c s S)

/-- `DS4` (`sum_logDetJet2_ghOp_eq_telescope`). The same on the direct sum of the ghost
operators. -/
theorem sum_logDetJet2_ghOp_eq_telescope (N : ℕ) (hN : 3 ≤ N) {o : Type*} [Fintype o]
    [DecidableEq o] (S : o → ℕ × ℕ × ℕ) {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m ((Fin 1 × Fin N) × o) (Jet2 ℂ)) (Pd : Matrix ((Fin 1 × Fin N) × o) m (Jet2 ℂ))
    {a : ℝ} (ha : 0 < a) (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    ∑ k, logDetJet2 (ghOp (complexPhases N) N (S k).1 (S k).2.1 (S k).2.2)
      = logDetJet2 ((Matrix.blockDiagonal fun k ↦
            ghOp (complexPhases N) N (S k).1 (S k).2.1 (S k).2.2)
          + constHom ((a : ℝ) : ℂ) • (Pd * P))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (P * ((Matrix.blockDiagonal fun k ↦
                    ghOp (complexPhases N) N (S k).1 (S k).2.1 (S k).2.2)
                  + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)) := by
  rw [← logDetJet2_blockDiagonal _ fun k ↦ ghOp_det_c0_ne_zero N hN _ _ _]
  exact logDetJet2_telescope_of_posRe _ P Pd ha hPd (posRe_blockDiagonal_ghOp_c0 N hN S)

end Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
