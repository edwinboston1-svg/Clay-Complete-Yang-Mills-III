/-
  Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D
  The free vector operator of the one-loop instrument at zero amplitude is the sum over the
  four directions of D† D, D the covariant forward differences of the chain with the phases
  of the momentum triple. The operator that the telescope of the block step with the centred
  reading inverts, the block-diagonal free vector operator at the eight joined triples plus
  a times P† P for the centred map P, has at zero amplitude a form at least min(1, a, 6/37)
  times the squared length, for every side M ≥ 2, both families, every coarse momentum
  triple and every a ≥ 0.
-/
import Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

set_option linter.style.header false

/-!
# The floor of the fluctuation operator of the centred rung on the instrument

## What it binds
Root 1247's vector operator `vecOp` of the instrument, its plane waves `planeU` with
`planeUs_mul_planeU` and `planeUs_mul_c0_mul_planeU`, its symbol statements `vecTerms_isQuad`
and `vecTerms_feynman`; root 1510's `lamReal`, `lamOf_complex_eq` and
`planeUs_eq_conjTranspose`; root 1509's `reForm`, `nsq`, `rungOp`, `map_c0_rung`; root 1513's
`map_c0_blockDiagonal` and `reForm_blockDiagonal`; root 1514's `jetAdjoint`,
`map_c0_jetAdjoint` and `aliasTriple`; the centred map `centredP` of the instrument; the
library's `fac0`, `gradW` and `floor_centredP_c0` on the plane waves of the instrument.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step asks, in item 2 of its next
proofs, the coercivity of the changed reading in the antiperiodic setting. The library holds
it with the free operator written as the sum of the squared covariant differences
(`floor_centredP_c0`). The telescope of the block step with the centred reading
(`sum_logDetJet2_vecOp_centredBlock`) is written with root 1247's operator: its first term is
the second-order coefficient of `H + a P† P`, `H` the block-diagonal vector operator at the
eight joined triples and `P = centredP`. This module holds the floor for that matrix at zero
amplitude: `floor_rungOp_centredP`,
`min 1 (min a (6/37)) ‖w‖² ≤ Re ⟨w, (H + a P† P)₀ w⟩`, at every `M ≥ 2`, both values of the
two switches, every triple and every `a ≥ 0`. It is the statement by which the inverse of
the matrix in that first term is bounded at zero amplitude by a number that does not depend
on the side.

## The route
Root 1247 stores the vector operator as six squared curls and one squared divergence. Its
plane waves `U` carry it at zero amplitude to `N` times the diagonal of root 1510's
`lamReal` (`planeUs_mul_c0_mul_planeU` with `vecTerms_feynman`). The covariant forward
difference `D_α` of the chain has the plane waves as eigenvectors (`diffMat_mul_planeU`): an
antiperiodic wave at the next site, with the sign of the boundary, is the wave times its
phase (`chain_wave_step`). So `U† (Σ_α D_α† D_α) U` is `N` times the diagonal of the sums of
the squared moduli of the four numbers, and that sum is `lamReal` (`sum_star_diffSym`).
`U† U = N · 1` cancels `U` (`eq_of_conj_eq`): the two matrices are equal
(`vecOp_c0_eq_sum`). The statement of the same kind on the periodic box is
`flatFeynmanForm_eq` in the library's module on the curl channel of the box.

## What it defines and proves
* `PW9` (`diffMat`, `diffMat_mulVec`, `chain_wave_step`, `diffSym`, `diffMat_mul_planeU`,
  `eq_of_conj_eq`, `conj_diffMat`, `sum_star_diffSym`, `vecOp_c0_eq_sum`). THE FREE VECTOR
  OPERATOR OF THE INSTRUMENT AT ZERO AMPLITUDE IS THE SUM OVER THE FOUR DIRECTIONS OF
  `D_α† D_α`, at every side `N ≥ 3`, both values of the two switches and every triple.
* `PW9` (`reForm_conjTranspose_mul`, `reForm_vecOp_c0`, `sum_gradW_eq_reForm`). Its form is
  the sum of the squared lengths of the covariant forward differences; on a vector at the
  eight joined triples that sum is the form of the block-diagonal operator.
* `PW9` (`floor_rungOp_centredP`). THE FLOOR OF THE FLUCTUATION OPERATOR OF THE CENTRED RUNG
  ON THE INSTRUMENT AT ZERO AMPLITUDE.

## The constant at the values its hypotheses force
`min 1 (min a (6/37))` is `a` for `a ≤ 6/37 = 0.1622` and `6/37` above it, at every side.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

namespace Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

/-! ## PW9. The free vector operator of the instrument is the sum of its squared differences -/

section FreeOperator

open Aperanton
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D (reForm nsq
  rungOp map_c0_rung reForm_add reForm_smul_conjTranspose_mul)
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D (lamReal
  lamOf_complex_eq planeUs_eq_conjTranspose)
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
  (map_c0_blockDiagonal reForm_blockDiagonal)
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple jetAdjoint
  map_c0_jetAdjoint)
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

/-- `PW9` (`diffMat`). The matrix of the covariant forward difference along the direction `α`
on the chain of `N` sites at zero amplitude, the same on each of the four components. -/
noncomputable def diffMat (N : ℕ) (E2 E3 E4 : ℂ) (α : Fin 4) :
    Matrix (Fin 4 × Fin N) (Fin 4 × Fin N) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then
    (if j.2 = inx α i.2 then fac0 E2 E3 E4 α i.2 else 0) - (if j.2 = i.2 then 1 else 0) else 0

theorem diffMat_mulVec (N : ℕ) (E2 E3 E4 : ℂ) (α : Fin 4) (v : Fin 4 × Fin N → ℂ)
    (i : Fin 4 × Fin N) :
    (diffMat N E2 E3 E4 α *ᵥ v) i = fac0 E2 E3 E4 α i.2 * v (i.1, inx α i.2) - v i := by
  obtain ⟨ν, x⟩ := i
  simp only [Matrix.mulVec, dotProduct, diffMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ν]
  · simp only [↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
  · intro ν' _ h
    simp only [Ne.symm h, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ ν) h

/-- `PW9` (`chain_wave_step`). An antiperiodic plane wave of the chain at the next site, with
the sign of the boundary, is the wave at the site times its phase. -/
theorem chain_wave_step (N : ℕ) (hN : 0 < N) (q : ℕ) (x : Fin N) :
    sgn0 (0 : Fin 4) x * (complexPhases N).e ((2 * q + 1) * (nxt0 x).val)
      = (complexPhases N).e ((2 * q + 1) * x.val) * (complexPhases N).e (2 * q + 1) := by
  have L := complexPhases_law N hN
  have hx := x.isLt
  by_cases h : x.val + 1 = N
  · have h0 : (nxt0 x).val = 0 := by simp [nxt0, h]
    have h1 : (2 * q + 1) * x.val + (2 * q + 1) = (2 * q + 1) * N :=
      calc (2 * q + 1) * x.val + (2 * q + 1) = (2 * q + 1) * (x.val + 1) := by ring
        _ = (2 * q + 1) * N := congrArg (fun t ↦ (2 * q + 1) * t) h
    rw [h0, mul_zero, L.e_zero, ← L.e_add, h1, L.e_odd_mul_N]
    simp [sgn0, h]
  · have h0 : (nxt0 x).val = x.val + 1 := by
      simp only [nxt0]
      exact Nat.mod_eq_of_lt (by omega)
    have h1 : (2 * q + 1) * (x.val + 1) = (2 * q + 1) * x.val + (2 * q + 1) := by ring
    rw [h0, ← L.e_add, h1]
    simp [sgn0, h]

/-- `PW9` (`diffSym`). The number by which the difference along `α` multiplies the plane wave
`j` of the chain. -/
noncomputable def diffSym (N : ℕ) (E2 E3 E4 : ℂ) (α : Fin 4) (j : Fin 4 × Fin N) : ℂ :=
  (if α = 0 then (complexPhases N).e (2 * j.2.val + 1) else cst0 E2 E3 E4 α) - 1

/-- `PW9` (`diffMat_mul_planeU`). The plane waves of root 1247 are eigenvectors of the
differences. -/
theorem diffMat_mul_planeU (N : ℕ) (hN : 0 < N) (E2 E3 E4 : ℂ) (α : Fin 4) :
    diffMat N E2 E3 E4 α * planeU (complexPhases N) N
      = planeU (complexPhases N) N * Matrix.diagonal (diffSym N E2 E3 E4 α) := by
  ext i j
  rw [Matrix.mul_diagonal]
  change (diffMat N E2 E3 E4 α *ᵥ fun i' ↦ planeU (complexPhases N) N i' j) i = _
  rw [diffMat_mulVec]
  obtain ⟨ν, x⟩ := i
  obtain ⟨pol, q⟩ := j
  simp only [planeU, Matrix.of_apply, diffSym]
  by_cases hα : α = 0
  · subst hα
    have hw := chain_wave_step N hN q.val x
    have hf : fac0 E2 E3 E4 0 x = sgn0 0 x := by simp [fac0, cst0]
    have hi : inx (0 : Fin 4) x = nxt0 x := by simp [inx]
    rw [hf, hi]
    simp only [↓reduceIte]
    have key : ∀ u : ℂ,
        sgn0 (0 : Fin 4) x * (u * (complexPhases N).e ((2 * q.val + 1) * (nxt0 x).val))
            - u * (complexPhases N).e ((2 * q.val + 1) * x.val)
          = u * (complexPhases N).e ((2 * q.val + 1) * x.val)
            * ((complexPhases N).e (2 * q.val + 1) - 1) := by
      intro u
      linear_combination u * hw
    exact key _
  · simp only [hα, ↓reduceIte, fac0, sgn0, inx, one_mul]
    ring

/-- `PW9` (`eq_of_conj_eq`). A matrix `U` with `U† U = n · 1`, `n ≠ 0`, is cancelled from
`U† X U = U† Y U`. -/
theorem eq_of_conj_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (U X Y : Matrix ι ι ℂ) {n : ℂ}
    (hn : n ≠ 0) (hUU : Uᴴ * U = n • (1 : Matrix ι ι ℂ)) (h : Uᴴ * X * U = Uᴴ * Y * U) :
    X = Y := by
  have h1 : (n⁻¹ • Uᴴ) * U = 1 := by
    rw [Matrix.smul_mul, hUU, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hd
  have hu : IsUnit U.det := IsUnit.of_mul_eq_one _ hd
  have h2 : U * (n⁻¹ • Uᴴ) = 1 := by
    rw [← Matrix.inv_eq_left_inv h1]
    exact Matrix.mul_nonsing_inv U hu
  have h3 : (n⁻¹ • Uᴴ)ᴴ * Uᴴ = 1 := by
    have h4 := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h4
  have e : ∀ Z : Matrix ι ι ℂ, Z = (n⁻¹ • Uᴴ)ᴴ * (Uᴴ * Z * U) * (n⁻¹ • Uᴴ) := by
    intro Z
    calc Z = ((n⁻¹ • Uᴴ)ᴴ * Uᴴ) * Z * (U * (n⁻¹ • Uᴴ)) := by
          rw [h3, h2, Matrix.one_mul, Matrix.mul_one]
      _ = (n⁻¹ • Uᴴ)ᴴ * (Uᴴ * Z * U) * (n⁻¹ • Uᴴ) := by simp only [Matrix.mul_assoc]
  calc X = (n⁻¹ • Uᴴ)ᴴ * (Uᴴ * X * U) * (n⁻¹ • Uᴴ) := e X
    _ = (n⁻¹ • Uᴴ)ᴴ * (Uᴴ * Y * U) * (n⁻¹ • Uᴴ) := by rw [h]
    _ = Y := (e Y).symm

/-- `PW9` (`conj_diffMat`). The plane waves carry `D_α† D_α` to `N` times the diagonal of the
squared moduli of the numbers of `D_α`. -/
theorem conj_diffMat (N : ℕ) (hN : 0 < N) (E2 E3 E4 : ℂ) (α : Fin 4) :
    (planeU (complexPhases N) N : Matrix (Fin 4 × Fin N) (Fin 4 × Fin N) ℂ)ᴴ
        * ((diffMat N E2 E3 E4 α)ᴴ * diffMat N E2 E3 E4 α) * planeU (complexPhases N) N
      = (N : ℂ) • Matrix.diagonal fun j ↦
          star (diffSym N E2 E3 E4 α) j * diffSym N E2 E3 E4 α j := by
  have L := complexPhases_law N hN
  have hUU := L.planeUs_mul_planeU (K := 4) hN
  rw [planeUs_eq_conjTranspose] at hUU
  have hD := diffMat_mul_planeU N hN E2 E3 E4 α
  have e1 : (planeU (complexPhases N) N : Matrix (Fin 4 × Fin N) (Fin 4 × Fin N) ℂ)ᴴ
        * ((diffMat N E2 E3 E4 α)ᴴ * diffMat N E2 E3 E4 α) * planeU (complexPhases N) N
      = (diffMat N E2 E3 E4 α * planeU (complexPhases N) N)ᴴ
        * (diffMat N E2 E3 E4 α * planeU (complexPhases N) N) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : (planeU (complexPhases N) N * Matrix.diagonal (diffSym N E2 E3 E4 α))ᴴ
        * (planeU (complexPhases N) N * Matrix.diagonal (diffSym N E2 E3 E4 α))
      = (Matrix.diagonal (diffSym N E2 E3 E4 α))ᴴ
        * ((planeU (complexPhases N) N : Matrix (Fin 4 × Fin N) (Fin 4 × Fin N) ℂ)ᴴ
          * planeU (complexPhases N) N) * Matrix.diagonal (diffSym N E2 E3 E4 α) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e1, hD, e2, hUU, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]

/-- `PW9` (`sum_star_diffSym`). The squared moduli of the four numbers add up to the
denominator of the propagator of root 1510. -/
theorem sum_star_diffSym (N : ℕ) (E2 E3 E4 : ℂ) (j : Fin 4 × Fin N) :
    ∑ α : Fin 4, star (diffSym N E2 E3 E4 α) j * diffSym N E2 E3 E4 α j
      = ((lamReal N E2 E3 E4 j.2.val : ℝ) : ℂ) := by
  have hn : ∀ z : ℂ, star (z - 1) * (z - 1) = ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
    intro z
    have h1 : Complex.normSq (1 - z) = Complex.normSq (z - 1) := by
      rw [← Complex.normSq_neg, neg_sub]
    rw [h1, Complex.normSq_eq_conj_mul_self]
    rfl
  have d0 : diffSym N E2 E3 E4 0 j = (complexPhases N).e (2 * j.2.val + 1) - 1 := by
    simp [diffSym]
  have d1 : diffSym N E2 E3 E4 1 j = E2 - 1 := by simp [diffSym, cst0]
  have d2 : diffSym N E2 E3 E4 2 j = E3 - 1 := by simp [diffSym, cst0]
  have d3 : diffSym N E2 E3 E4 3 j = E4 - 1 := by simp [diffSym, cst0]
  simp only [Pi.star_apply]
  rw [Fin.sum_univ_four, d0, d1, d2, d3, hn, hn, hn, hn]
  simp only [lamReal, Complex.ofReal_add]

/-- `PW9` (`vecOp_c0_eq_sum`). THE FREE VECTOR OPERATOR OF THE INSTRUMENT AT ZERO AMPLITUDE IS
THE SUM OVER THE FOUR DIRECTIONS OF `D_α† D_α`, the covariant forward differences of the chain
with the phases of the momentum triple. -/
theorem vecOp_c0_eq_sum (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) :
    (vecOp (complexPhases N) N c s n2 n3 n4).map Jet2.c0
      = ∑ α : Fin 4,
          (diffMat N ((complexPhases N).e (2 * n2 + 1)) ((complexPhases N).e (2 * n3 + 1))
              ((complexPhases N).e (2 * n4 + 1)) α)ᴴ
            * diffMat N ((complexPhases N).e (2 * n2 + 1)) ((complexPhases N).e (2 * n3 + 1))
              ((complexPhases N).e (2 * n4 + 1)) α := by
  have hN0 : 0 < N := by omega
  have L := complexPhases_law N hN0
  have hUU := L.planeUs_mul_planeU (K := 4) hN0
  have h0 := L.planeUs_mul_c0_mul_planeU hN0 (by decide : 0 < 4)
    (fun c0 c1 ↦ vecTerms (complexPhases N) c s ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0 c1)
    (fun q ↦ ((lamReal N ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) q : ℝ) : ℂ))
    (fun q pol q' pol' ↦ vecTerms_isQuad _ c s _ _ _ q pol q' pol')
    (fun q pol pol' ↦ by
      rw [← lamOf_complex_eq]
      exact L.vecTerms_feynman c s _ _ _ q pol pol')
  rw [planeUs_eq_conjTranspose] at hUU h0
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  refine eq_of_conj_eq (planeU (complexPhases N) N) _ _ hNc hUU (h0.trans ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [conj_diffMat N hN0]
  rw [← Finset.smul_sum]
  congr 1
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact (sum_star_diffSym N _ _ _ i).symm
  · simp only [hij, ↓reduceIte, Finset.sum_const_zero]

theorem reForm_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n ℂ)
    (w : n → ℂ) : reForm (Pᴴ * P) w = nsq (P *ᵥ w) := by
  have h := reForm_smul_conjTranspose_mul P 1 w
  rw [Complex.ofReal_one, one_smul, one_mul] at h
  exact h

/-- `PW9` (`reForm_vecOp_c0`). The form of the free vector operator at zero amplitude is the
sum over the four directions of the squared lengths of the covariant forward differences. -/
theorem reForm_vecOp_c0 (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ)
    (v : Fin 4 × Fin N → ℂ) :
    reForm ((vecOp (complexPhases N) N c s n2 n3 n4).map Jet2.c0) v
      = ∑ α : Fin 4, ∑ i : Fin 4 × Fin N, Complex.normSq
          (fac0 ((complexPhases N).e (2 * n2 + 1)) ((complexPhases N).e (2 * n3 + 1))
              ((complexPhases N).e (2 * n4 + 1)) α i.2 * v (i.1, inx α i.2) - v i) := by
  rw [vecOp_c0_eq_sum N hN]
  simp only [Fin.sum_univ_four, reForm_add, reForm_conjTranspose_mul, nsq, diffMat_mulVec]

/-- `PW9` (`sum_gradW_eq_reForm`). On a vector of the fine instrument at the eight joined
triples the sum of the squared lengths of the covariant forward differences is the form of
the block-diagonal free vector operator at zero amplitude. -/
theorem sum_gradW_eq_reForm (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    ∑ α : Fin 4, ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
        Complex.normSq (gradW M n2 n3 n4 α w jk)
      = reForm ((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
          (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
          (aliasTriple M n2 n3 n4 k).2.2).map Jet2.c0) w := by
  rw [map_c0_blockDiagonal, reForm_blockDiagonal]
  calc ∑ α : Fin 4, ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
        Complex.normSq (gradW M n2 n3 n4 α w jk)
      = ∑ α : Fin 4, ∑ k : Fin 8, ∑ j : Fin 4 × Fin (2 * M),
          Complex.normSq (gradW M n2 n3 n4 α w (j, k)) :=
        Finset.sum_congr rfl fun α _ ↦ Fintype.sum_prod_type_right _
    _ = ∑ k : Fin 8, ∑ α : Fin 4, ∑ j : Fin 4 × Fin (2 * M),
          Complex.normSq (gradW M n2 n3 n4 α w (j, k)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [reForm_vecOp_c0 (2 * M) (by omega)]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        unfold gradW phE
        rfl

/-- `PW9` (`floor_rungOp_centredP`). THE FLOOR OF THE FLUCTUATION OPERATOR OF THE CENTRED RUNG
ON THE INSTRUMENT AT ZERO AMPLITUDE, UNIFORM IN THE SIDE. For every side `M ≥ 2`, both
families, every coarse momentum triple and every sharpness `a ≥ 0`, the operator that the
telescope of the block step with the centred reading inverts, the block-diagonal free vector
operator at the eight joined triples plus `a` times `P† P` for the centred map `P`, has at
zero amplitude a form at least `min 1 (min a (6/37))` times the squared length. -/
theorem floor_rungOp_centredP (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    min 1 (min a (6 / 37)) * nsq w
      ≤ reForm (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
              (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
              (aliasTriple M n2 n3 n4 k).2.2)
            + constHom ((a : ℝ) : ℂ)
              • (jetAdjoint (centredP M c n2 n3 n4) * centredP M c n2 n3 n4)).map
          Jet2.c0) w := by
  have : NeZero M := ⟨by omega⟩
  rw [map_c0_rung _ _ _ a (map_c0_jetAdjoint _)]
  unfold rungOp
  rw [reForm_add, reForm_smul_conjTranspose_mul, ← sum_gradW_eq_reForm M hM c s]
  exact floor_centredP_c0 M c n2 n3 n4 ha w

end FreeOperator

end Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D
