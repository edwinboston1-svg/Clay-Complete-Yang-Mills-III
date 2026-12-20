/-
  Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
  The free operators of the one-loop instrument have a form of positive real part: at every
  side `N ≥ 3` and every momentum triple, the vector operator and the ghost operator of root
  1247 at zero amplitude are diagonal in the plane-wave basis with the positive real number
  `|1 − e^{ik₁}|² + |1 − e^{ik₂}|² + |1 − e^{ik₃}|² + |1 − e^{ik₄}|²` on the diagonal, the matrix
  of the conjugate plane waves is the conjugate transpose of the matrix of the plane waves, so
  `Re (w† M₀ w) > 0` at every `w ≠ 0`; the telescope of one block step on these operators
  then holds for every map with the map back its conjugate transpose at zero amplitude and
  every positive sharpness, and the operator the coarse fluctuations are left with has a form
  of positive real part again.
-/
import Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

set_option linter.style.header false

/-!
# The free operators of the one-loop instrument have a form of positive real part

## What it binds
Root 1247's operators of the one-loop instrument over the complex phases, `vecOp` and `ghOp`
(matrices of 2-jets on the sites of direction 1 at a momentum triple), their plane-wave
matrices `planeU`, `planeUs`, the propagator's denominator `lamOf`, the diagonal form
`Phases.Law.planeUs_mul_c0_mul_planeU` and the Feynman-gauge identities on symbols; root
1262's telescope of one block step (`logDetJet2_telescope`); root 1509's forms (`reForm`,
`PosRe`, `rungOp`, `coarseOp`, `posRe_add_smul`, `posRe_coarseOp`, `map_c0_rung`,
`map_c0_coarse`).

## The hypothesis fields it supplies
The field `h0 : PosRe ((H 0).map Jet2.c0)` of root 1509's `posRe_tower`,
`logDetJet2_tower_of_posRe` and `inv_tower_eq_propagator_of_posRe`, for a tower whose bottom
operator is the instrument's vector operator or ghost operator (`FP4`); and the two fields
`hH`, `hHa` of root 1262's `logDetJet2_telescope` on these two operators (`FP5`).

## What it proves
* `FP1` (`posRe_of_eigenbasis`). A complex square matrix `M₀` with
  `U† M₀ U = n · diag(λ)` and `U† U = n · 1`, `n > 0` and every `λ_j > 0` real, has a form of
  positive real part: with `w = U y`, `Re (w† M₀ w) = n Σ_j λ_j |y_j|²`.
* `FP2` (`planeUs_eq_conjTranspose`). Over the complex phases the matrix of the conjugate
  plane waves is the conjugate transpose of the matrix of the plane waves.
* `FP3` (`lamReal`, `lamOf_complex_eq`, `lamReal_pos`). The propagator's denominator over the
  complex phases is the real number
  `|1 − e(2q+1)|² + |1 − E₂|² + |1 − E₃|² + |1 − E₄|²`, positive at every side `N ≥ 1`: an odd
  phase is not one.
* `FP4` (`posRe_opMat_c0`, `posRe_vecOp_c0`, `posRe_ghOp_c0`). At every side `N ≥ 3` and every
  momentum triple the vector operator, charged or neutral, with or without the magnetic-moment
  terms, and the ghost operator have a form of positive real part at zero amplitude.
* `FP5` (`logDetJet2_telescope_of_posRe`, `posRe_coarse_of_posRe`,
  `logDetJet2_vecOp_telescope`, `logDetJet2_ghOp_telescope`, `posRe_coarse_vecOp`,
  `posRe_coarse_ghOp`). THE TELESCOPE OF ONE BLOCK STEP ON THE INSTRUMENT'S OPERATORS. For
  every finite coarse index type, every map `P` of jets from the instrument's fluctuations to
  the coarse ones with the map back `Pd` its conjugate transpose at zero amplitude, and every
  sharpness `a > 0`:
  `logDetJet2 H = logDetJet2 (H + a Pd P) + logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd)`
  for `H` the vector operator or the ghost operator, and the operator the coarse fluctuations
  are left with has a form of positive real part at zero amplitude, so the step is taken again
  from it.

## From which hypotheses
`FP1`: the two matrix identities, `n > 0`, `λ_j > 0`. `FP2`, `FP3`: none beyond `N ≥ 1` for
the positivity. `FP4`: `N ≥ 3`. `FP5`: `N ≥ 3`, `a > 0`, `Pd = P†` at zero amplitude.

## How it meets the other roots
Root 1247 holds the invertibility of the two free operators at every side `N ≥ 3`
(`vecOp_det_c0_ne_zero`, `ghOp_det_c0_ne_zero`) from the diagonal form with a denominator
that is not zero; the same diagonal form with the denominator a positive real number gives
the form of positive real part, which root 1509 carries down every tower of block steps. With
`FP4` as the bottom of a tower, root 1509's `logDetJet2_tower_of_posRe` reads the instrument's
second-order coefficient at a momentum triple as the sum of the rungs' numbers plus the
coefficient at the top, for every choice of the maps of the steps.

## The domain of the theorems
`FP1`: every finite index type. `FP2`, `FP3`: every side and every number of polarisations.
`FP4`, `FP5`: every side `N ≥ 3`, both values of the two switches of the vector operator,
every momentum triple, every finite coarse index type.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

namespace Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D

/-! ### A diagonal form with positive real numbers on the diagonal -/

/-- `FP1` (`posRe_of_eigenbasis`). A matrix that `U† · U` carries to `n` times a diagonal of
positive real numbers, with `U† U = n · 1` and `n > 0`, has a form of positive real part. -/
theorem posRe_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] (M0 U : Matrix ι ι ℂ)
    {n : ℝ} (hn : 0 < n) (lam : ι → ℝ) (hlam : ∀ j, 0 < lam j)
    (hUU : Uᴴ * U = ((n : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (h0 : Uᴴ * M0 * U = ((n : ℝ) : ℂ) • Matrix.diagonal fun j ↦ ((lam j : ℝ) : ℂ)) :
    PosRe M0 := by
  have hnc : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have h1 : (((n : ℝ) : ℂ)⁻¹ • Uᴴ) * U = 1 := by
    rw [Matrix.smul_mul, hUU, smul_smul, inv_mul_cancel₀ hnc, one_smul]
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hd
  have hu : IsUnit U.det := IsUnit.of_mul_eq_one _ hd
  have h2 : U * (((n : ℝ) : ℂ)⁻¹ • Uᴴ) = 1 := by
    rw [← Matrix.inv_eq_left_inv h1]
    exact Matrix.mul_nonsing_inv U hu
  intro w hw
  obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, y = (((n : ℝ) : ℂ)⁻¹ • Uᴴ) *ᵥ w := ⟨_, rfl⟩
  have hwy : U *ᵥ y = w := by
    rw [hy, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hy0 : y ≠ 0 := by
    intro h
    apply hw
    rw [← hwy, h, Matrix.mulVec_zero]
  have e1 : star w ⬝ᵥ (M0 *ᵥ w)
      = ((n : ℝ) : ℂ) * ∑ j, star y j * (((lam j : ℝ) : ℂ) * y j) := by
    calc star w ⬝ᵥ (M0 *ᵥ w) = star (U *ᵥ y) ⬝ᵥ (M0 *ᵥ (U *ᵥ y)) := by rw [hwy]
      _ = star y ⬝ᵥ (Uᴴ *ᵥ (M0 *ᵥ (U *ᵥ y))) :=
          (star_dotProduct_conjTranspose_mulVec U y (M0 *ᵥ (U *ᵥ y))).symm
      _ = star y ⬝ᵥ ((Uᴴ * M0 * U) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = ((n : ℝ) : ℂ) * ∑ j, star y j * (((lam j : ℝ) : ℂ) * y j) := by
          rw [h0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec_diagonal]
  have e2 : (star w ⬝ᵥ (M0 *ᵥ w)).re = n * ∑ j, lam j * Complex.normSq (y j) := by
    rw [e1, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e3 : star y j * (((lam j : ℝ) : ℂ) * y j)
        = ((lam j : ℝ) : ℂ) * (star (y j) * y j) := by
      rw [Pi.star_apply]
      ring
    rw [e3, Complex.re_ofReal_mul, re_star_mul_self]
  unfold reForm
  rw [e2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  have hsum : 0 < ∑ j, lam j * Complex.normSq (y j) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hlam j).le (Complex.normSq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hlam i) (Complex.normSq_pos.mpr hi)⟩
  exact mul_pos hn hsum

/-! ### The plane waves and the propagator's denominator over the complex phases -/

/-- `FP2` (`planeUs_eq_conjTranspose`). Over the complex phases the matrix of the conjugate
plane waves is the conjugate transpose of the matrix of the plane waves. -/
theorem planeUs_eq_conjTranspose (N K : ℕ) :
    (planeUs (complexPhases N) N : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ)
      = (planeU (complexPhases N) N)ᴴ := by
  refine Matrix.ext fun j i ↦ ?_
  have h1 : (planeU (complexPhases N) N : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ)ᴴ j i
      = (complexPhases N).cj (unitPol j.1 i.1
          * (complexPhases N).e ((2 * j.2.val + 1) * i.2.val)) := rfl
  have h2 : (planeUs (complexPhases N) N : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ) j i
      = unitPol j.1 i.1
          * (complexPhases N).cj ((complexPhases N).e ((2 * j.2.val + 1) * i.2.val)) := rfl
  rw [h1, h2, map_mul, cj_unitPol]

/-- The propagator's denominator over the complex phases, as a real number. -/
noncomputable def lamReal (N : ℕ) (E2 E3 E4 : ℂ) (q : ℕ) : ℝ :=
  Complex.normSq (1 - (complexPhases N).e (2 * q + 1)) + Complex.normSq (1 - E2)
    + Complex.normSq (1 - E3) + Complex.normSq (1 - E4)

/-- `FP3` (`lamOf_complex_eq`). The propagator's denominator over the complex phases is the
real number `lamReal`. -/
theorem lamOf_complex_eq (N : ℕ) (E2 E3 E4 : ℂ) (q : ℕ) :
    lamOf (complexPhases N) E2 E3 E4 q = ((lamReal N E2 E3 E4 q : ℝ) : ℂ) := by
  have hterm : ∀ z : ℂ, (1 - z) * (1 - (starRingEnd ℂ) z)
      = ((Complex.normSq (1 - z) : ℝ) : ℂ) := fun z ↦ by
    rw [← Complex.mul_conj, map_sub, map_one]
  have hcj : (complexPhases N).cj = starRingEnd ℂ := rfl
  unfold lamOf lamReal
  rw [hcj, hterm, hterm, hterm, hterm, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]

/-- `FP3` (`lamReal_pos`). The denominator is positive: an odd phase is not one. -/
theorem lamReal_pos (N : ℕ) (hN : 0 < N) (E2 E3 E4 : ℂ) (q : ℕ) :
    0 < lamReal N E2 E3 E4 q := by
  have hpos : 0 < Complex.normSq (1 - (complexPhases N).e (2 * q + 1)) := by
    rw [Complex.normSq_pos, sub_ne_zero]
    exact fun h ↦ complex_e_odd_ne_one N hN q h.symm
  have h2 := Complex.normSq_nonneg (1 - E2)
  have h3 := Complex.normSq_nonneg (1 - E3)
  have h4 := Complex.normSq_nonneg (1 - E4)
  unfold lamReal
  linarith

/-! ### The form of the free operators -/

/-- `FP4` (`posRe_opMat_c0`). An operator of terms whose symbol at zero amplitude is a positive
real number times the pairing of the polarisations has a form of positive real part at zero
amplitude. -/
theorem posRe_opMat_c0 (N : ℕ) (hN : 0 < N) {K : ℕ} (hK : 0 < K)
    (T : ℂ → ℂ → List (Term K ℂ)) (lam : ℕ → ℝ) (hlam : ∀ q, 0 < lam q)
    (hq : ∀ q pol q' pol',
      IsQuad (complexPhases N) fun c0 c1 ↦ symK (complexPhases N) (T c0 c1) q pol q' pol')
    (hfe : ∀ q pol pol', (symK (complexPhases N) (T 0 0) q pol q pol').c0
      = ((lam q : ℝ) : ℂ) * ∑ μ, (complexPhases N).cj (pol μ) * pol' μ) :
    PosRe ((opMat (complexPhases N) N hK fun x ↦
      T (cos2 (complexPhases N) x) (cos2 (complexPhases N) (x + 1))).map Jet2.c0) := by
  have L := complexPhases_law N hN
  have h0 := L.planeUs_mul_c0_mul_planeU hN hK T (fun q ↦ ((lam q : ℝ) : ℂ)) hq hfe
  have hUU := L.planeUs_mul_planeU (K := K) hN
  have hNc : (((N : ℝ)) : ℂ) = (N : ℂ) := Complex.ofReal_natCast N
  rw [planeUs_eq_conjTranspose, ← hNc] at h0 hUU
  exact posRe_of_eigenbasis _ (planeU (complexPhases N) N) (Nat.cast_pos.mpr hN)
    (fun j : Fin K × Fin N ↦ lam j.2.val) (fun j ↦ hlam j.2.val) hUU h0

/-- `FP4` (`posRe_vecOp_c0`). At every side `N ≥ 3` and every momentum triple the vector
operator of the instrument has a form of positive real part at zero amplitude. -/
theorem posRe_vecOp_c0 (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) :
    PosRe ((vecOp (complexPhases N) N c s n2 n3 n4).map Jet2.c0) :=
  posRe_opMat_c0 N (by omega) (by decide)
    (fun c0 c1 ↦ vecTerms (complexPhases N) c s ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0 c1)
    (lamReal N ((complexPhases N).e (2 * n2 + 1)) ((complexPhases N).e (2 * n3 + 1))
      ((complexPhases N).e (2 * n4 + 1)))
    (fun q ↦ lamReal_pos N (by omega) _ _ _ q)
    (fun q pol q' pol' ↦ vecTerms_isQuad _ c s _ _ _ q pol q' pol')
    (fun q pol pol' ↦ by
      rw [← lamOf_complex_eq]
      exact (complexPhases_law N (by omega)).vecTerms_feynman c s _ _ _ q pol pol')

/-- `FP4` (`posRe_ghOp_c0`). The same for the ghost operator. -/
theorem posRe_ghOp_c0 (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ) :
    PosRe ((ghOp (complexPhases N) N n2 n3 n4).map Jet2.c0) :=
  posRe_opMat_c0 N (by omega) (by decide)
    (fun c0 _ ↦ ghTerms (complexPhases N) ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0)
    (lamReal N ((complexPhases N).e (2 * n2 + 1)) ((complexPhases N).e (2 * n3 + 1))
      ((complexPhases N).e (2 * n4 + 1)))
    (fun q ↦ lamReal_pos N (by omega) _ _ _ q)
    (fun q pol q' pol' ↦ ghTerms_isQuad _ _ _ _ q pol q' pol')
    (fun q pol pol' ↦ by
      rw [← lamOf_complex_eq]
      exact ghTerms_feynman _ _ _ _ q pol pol')

/-! ### The telescope of one block step on the instrument's operators -/

/-- `FP5` (`logDetJet2_telescope_of_posRe`). The telescope of one block step from a fine
operator of positive real form at zero amplitude, a map with the map back its conjugate
transpose at zero amplitude, and a positive sharpness. -/
theorem logDetJet2_telescope_of_posRe {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n (Jet2 ℂ)) (P : Matrix m n (Jet2 ℂ))
    (Pd : Matrix n m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) (h : PosRe (H.map Jet2.c0)) :
    logDetJet2 H = logDetJet2 (H + constHom ((a : ℝ) : ℂ) • (Pd * P))
      + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
          - constHom (((a : ℝ) : ℂ) ^ 2)
            • (P * (H + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)) := by
  have hHa : det ((H + constHom ((a : ℝ) : ℂ) • (Pd * P)).map Jet2.c0) ≠ 0 := by
    rw [map_c0_rung H P Pd a hPd]
    exact det_ne_zero_of_posRe (posRe_add_smul _ _ ha.le h)
  exact logDetJet2_telescope H P Pd (Complex.ofReal_ne_zero.mpr ha.ne')
    (det_ne_zero_of_posRe h) hHa

/-- `FP5` (`posRe_coarse_of_posRe`). The operator the coarse fluctuations are left with has a
form of positive real part at zero amplitude. -/
theorem posRe_coarse_of_posRe {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n (Jet2 ℂ)) (P : Matrix m n (Jet2 ℂ))
    (Pd : Matrix n m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) (h : PosRe (H.map Jet2.c0)) :
    PosRe ((constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (P * (H + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)).map Jet2.c0) := by
  have hHa : det ((H + constHom ((a : ℝ) : ℂ) • (Pd * P)).map Jet2.c0) ≠ 0 := by
    rw [map_c0_rung H P Pd a hPd]
    exact det_ne_zero_of_posRe (posRe_add_smul _ _ ha.le h)
  rw [map_c0_coarse H P Pd a hPd hHa]
  exact posRe_coarseOp _ _ ha h

/-- `FP5` (`logDetJet2_vecOp_telescope`). THE TELESCOPE OF ONE BLOCK STEP ON THE VECTOR
OPERATOR OF THE INSTRUMENT, for every map with the map back its conjugate transpose at zero
amplitude and every positive sharpness. -/
theorem logDetJet2_vecOp_telescope (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ)
    {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m (Idx N) (Jet2 ℂ))
    (Pd : Matrix (Idx N) m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    logDetJet2 (vecOp (complexPhases N) N c s n2 n3 n4)
      = logDetJet2 (vecOp (complexPhases N) N c s n2 n3 n4
          + constHom ((a : ℝ) : ℂ) • (Pd * P))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (P * (vecOp (complexPhases N) N c s n2 n3 n4
                  + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)) :=
  logDetJet2_telescope_of_posRe _ P Pd ha hPd (posRe_vecOp_c0 N hN c s n2 n3 n4)

/-- `FP5` (`logDetJet2_ghOp_telescope`). The same on the ghost operator. -/
theorem logDetJet2_ghOp_telescope (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ)
    {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m (Fin 1 × Fin N) (Jet2 ℂ))
    (Pd : Matrix (Fin 1 × Fin N) m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    logDetJet2 (ghOp (complexPhases N) N n2 n3 n4)
      = logDetJet2 (ghOp (complexPhases N) N n2 n3 n4 + constHom ((a : ℝ) : ℂ) • (Pd * P))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (P * (ghOp (complexPhases N) N n2 n3 n4
                  + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)) :=
  logDetJet2_telescope_of_posRe _ P Pd ha hPd (posRe_ghOp_c0 N hN n2 n3 n4)

/-- `FP5` (`posRe_coarse_vecOp`). After one block step on the vector operator the coarse
fluctuations are left with an operator of positive real form at zero amplitude. -/
theorem posRe_coarse_vecOp (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ)
    {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m (Idx N) (Jet2 ℂ))
    (Pd : Matrix (Idx N) m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    PosRe ((constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (P * (vecOp (complexPhases N) N c s n2 n3 n4
              + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)).map Jet2.c0) :=
  posRe_coarse_of_posRe _ P Pd ha hPd (posRe_vecOp_c0 N hN c s n2 n3 n4)

/-- `FP5` (`posRe_coarse_ghOp`). The same after one block step on the ghost operator. -/
theorem posRe_coarse_ghOp (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ)
    {m : Type*} [Fintype m] [DecidableEq m] (P : Matrix m (Fin 1 × Fin N) (Jet2 ℂ))
    (Pd : Matrix (Fin 1 × Fin N) m (Jet2 ℂ)) {a : ℝ} (ha : 0 < a)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    PosRe ((constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (P * (ghOp (complexPhases N) N n2 n3 n4
              + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)).map Jet2.c0) :=
  posRe_coarse_of_posRe _ P Pd ha hPd (posRe_ghOp_c0 N hN n2 n3 n4)

end Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
