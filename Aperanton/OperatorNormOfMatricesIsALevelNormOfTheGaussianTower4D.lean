/-
  Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
  The operator norm of matrices between the Euclidean spaces of two levels is a level norm of
  root 1518; in it the unit matrices and the constant jets have the bounds one and the modulus
  of the constant, the convergence at the top of root 1564 takes no bound of the units, and
  the centred map of the instrument, normalised by 1/√8, has at zero amplitude the product of
  its norm and of the norm of its adjoint at most 17/36.
-/
import Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
import Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

set_option linter.style.header false

/-!
# The operator norm of matrices is a level norm of the Gaussian tower

## What it binds
Mathlib's operator norm of matrices (`Matrix.Norms.L2Operator`: `Matrix.l2_opNorm_mul`,
`Matrix.l2_opNorm_mulVec`, `Matrix.l2_opNorm_diagonal`, `Matrix.l2_opNorm_conjTranspose`,
`Matrix.l2_opNorm_def`); root 1518's `LevelNorm` and weighted bound `jn`; root 1564's
`tendsto_logDetJet2_top_of_free_bounds`, `freeProp`, `map_c1_one`, `map_c2_one`; root 1262's
`map_c0_one` and `map_c0_constHom_smul`; root 1560's `centredP`; root 1561's
`sum_normSq_centredP_c0_le`.

## The statement it supplies
Root 1518's convergence at the top, and roots 1563 and 1564 after it, are stated for a
`LevelNorm`: a family of bounds of the matrices between the levels, subadditive,
submultiplicative, and at least the modulus of every entry at the top. Their fields `hQ0`,
`hQd0` (root 1518) and `hr` (roots 1563, 1564) ask the product of the bounds of the two maps
of a level to be below one. The contraction of the centred map (root 1561) is a statement on
squared lengths. This module holds the level norm in which that statement is the bound of the
map: `opLevelNorm`, the operator norm. With it the fields `h1` and `hb1` of root 1564's
`tendsto_logDetJet2_top_of_free_bounds` hold with `ι = 1` and `βb = b₀⁻¹`
(`tendsto_logDetJet2_top_of_free_bounds_opNorm`), and the centred map normalised by `1/√8`
has `‖Q₀‖ ‖Q₀*‖ ≤ 17/36` (`opNorm_normalised_centredP_mul_adjoint_le`).

## What it defines and proves
* `ON1` (`norm_entry_le_opNorm`, `opNorm_one_le`, `opNorm_le_of_sum_normSq_le`). The modulus of
  an entry is at most the operator norm; the unit matrix has the norm at most one; a matrix
  that multiplies the squared length of every vector by at most `C²` has the norm at most `C`.
* `ON2` (`opLevelNorm`, `opLevelNorm_apply`, `jn_opNorm_one_le`, `jn_opNorm_const_smul_one_le`).
  THE OPERATOR NORM AS A LEVEL NORM, with the weighted bounds of the unit and of a constant
  jet times the unit.
* `ON3` (`tendsto_logDetJet2_top_of_free_bounds_opNorm`). THE CONVERGENCE AT THE TOP IN THE
  OPERATOR NORM from the bounds of `1 − K G`, `1 − G K`, `K (c Q Qd − 1)`,
  `K (G Q − c Q G') K'` and of the map back, with the sharpnesses at least `b₀ > 0`.
* `ON4` (`opNorm_centredP_c0_le`, `opNorm_normalised_centredP_mul_adjoint_le`). THE
  CONTRACTION `17/36` OF THE CENTRED MAP IN THE OPERATOR NORM.

## From which hypotheses
`ON1`: `C ≥ 0` in the third. `ON2`: none. `ON3`: those of root 1564's statement without the
bounds of the units and of `b⁻¹`, and `b k ≥ b₀ > 0`. `ON4`: `M ≥ 1`.

## The constants at the values their hypotheses force
`√(8 · 17/36) = 1.944`; `17/36 = 0.472`. With the growth `g = 2` of the measured defect
(root 1564's head), `r g < 1` asks `r < 1/2`: the weighted bounds of the two maps of a level
may exceed their zero-amplitude parts by the factor `36/34 = 1.059` in the product.
-/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

namespace Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D

/-! ## ON1. Three facts on the operator norm of a matrix -/

/-- `ON1` (`norm_entry_le_opNorm`). The modulus of an entry of a matrix is at most its
operator norm. -/
theorem norm_entry_le_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (a : m) (c : n) : ‖A a c‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single c (1 : ℂ))
  have h1 : ‖EuclideanSpace.single c (1 : ℂ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans (le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ a)) h
  simp

/-- `ON1` (`opNorm_one_le`). The operator norm of the unit matrix is at most one. -/
theorem opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-- `ON1` (`opNorm_le_of_sum_normSq_le`). A matrix that multiplies the squared length of every
vector by at most `C²` has the operator norm at most `C`. -/
theorem opNorm_le_of_sum_normSq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : n → ℂ, ∑ i, Complex.normSq (∑ j, A i j * w j)
      ≤ C ^ 2 * ∑ j, Complex.normSq (w j)) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hx := h (WithLp.ofLp x)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hC,
    ← Real.sqrt_mul (sq_nonneg C)]
  apply Real.sqrt_le_sqrt
  simpa [Complex.normSq_eq_norm_sq, Matrix.mulVec, dotProduct] using hx

/-! ## ON2. The operator norm as a level norm -/

section Level

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- `ON2` (`opLevelNorm`). THE OPERATOR NORM AS A LEVEL NORM of root 1518: the bound of a
matrix from the level `j` to the level `i` is its operator norm between the Euclidean spaces
of the two levels. -/
noncomputable def opLevelNorm : LevelNorm κ where
  ν _ _ A := ‖A‖
  nonneg _ _ A := norm_nonneg A
  add_le _ _ A B := norm_add_le A B
  mul_le _ _ _ A B := Matrix.l2_opNorm_mul A B
  entry_le A a c := norm_entry_le_opNorm A a c

theorem opLevelNorm_apply (i j : ℕ) (A : Matrix (κ i) (κ j) ℂ) :
    (opLevelNorm κ).ν i j A = ‖A‖ := rfl

/-- `ON2` (`jn_opNorm_one_le`). The weighted bound of the unit matrix of jets is at most
one. -/
theorem jn_opNorm_one_le (t : ℝ) (i : ℕ) :
    jn (opLevelNorm κ) t i i (1 : Matrix (κ i) (κ i) (Jet2 ℂ)) ≤ 1 := by
  unfold jn
  rw [map_c0_one, map_c1_one, map_c2_one]
  change ‖(1 : Matrix (κ i) (κ i) ℂ)‖ + t * ‖(0 : Matrix (κ i) (κ i) ℂ)‖
    + t ^ 2 * ‖(0 : Matrix (κ i) (κ i) ℂ)‖ ≤ 1
  rw [norm_zero, mul_zero, mul_zero, add_zero, add_zero]
  exact opNorm_one_le

/-- `ON2` (`jn_opNorm_const_smul_one_le`). The weighted bound of a constant jet times the unit
matrix is at most the modulus of the constant. -/
theorem jn_opNorm_const_smul_one_le (t : ℝ) (i : ℕ) (c : ℂ) :
    jn (opLevelNorm κ) t i i (constHom c • (1 : Matrix (κ i) (κ i) (Jet2 ℂ))) ≤ ‖c‖ := by
  have h0 : (constHom c • (1 : Matrix (κ i) (κ i) (Jet2 ℂ))).map Jet2.c0
      = c • (1 : Matrix (κ i) (κ i) ℂ) := by
    rw [map_c0_constHom_smul, map_c0_one]
  have h1 : (constHom c • (1 : Matrix (κ i) (κ i) (Jet2 ℂ))).map Jet2.c1 = 0 := by
    ext a d
    by_cases h : a = d <;> simp [Matrix.smul_apply, h]
  have h2 : (constHom c • (1 : Matrix (κ i) (κ i) (Jet2 ℂ))).map Jet2.c2 = 0 := by
    ext a d
    by_cases h : a = d <;> simp [Matrix.smul_apply, h]
  unfold jn
  rw [h0, h1, h2]
  change ‖c • (1 : Matrix (κ i) (κ i) ℂ)‖ + t * ‖(0 : Matrix (κ i) (κ i) ℂ)‖
    + t ^ 2 * ‖(0 : Matrix (κ i) (κ i) ℂ)‖ ≤ ‖c‖
  rw [norm_zero, mul_zero, mul_zero, add_zero, add_zero, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg c) opNorm_one_le

/-! ## ON3. The convergence at the top with the operator norm -/

variable (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
  (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
  (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))

/-- `ON3` (`tendsto_logDetJet2_top_of_free_bounds_opNorm`). THE SECOND-ORDER COEFFICIENT AT THE
TOP CONVERGES, IN THE OPERATOR NORM, with the sharpnesses bounded below by `b₀ > 0`: the
bounds of the two units and of `b⁻¹` of root 1564's statement hold with `1` and `b₀⁻¹`. -/
theorem tendsto_logDetJet2_top_of_free_bounds_opNorm {t : ℝ} (ht : 0 < t)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (c : Jet2 ℂ) {r g b₀ θ θ' α φ q : ℝ}
    (hg : 1 ≤ g) (hrg : r * g < 1) (hb₀ : 0 < b₀) (hb : ∀ k, b₀ ≤ b k)
    (hr : ∀ k, jn (opLevelNorm κ) t k (k + 1) (Q k) * jn (opLevelNorm κ) t (k + 1) k (Qd k)
      ≤ r)
    (hθ : ∀ J, jn (opLevelNorm κ) t J J (1 - freeProp (G J) * G J) ≤ θ)
    (hθ' : ∀ J, jn (opLevelNorm κ) t J J (1 - G J * freeProp (G J)) ≤ θ')
    (hα : ∀ J, jn (opLevelNorm κ) t J J (freeProp (G J) * (c • (Q J * Qd J) - 1))
      ≤ α * g ^ J)
    (hφ : ∀ J, jn (opLevelNorm κ) t J (J + 1)
      (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1)))
        ≤ φ * g ^ J)
    (hq : ∀ J, jn (opLevelNorm κ) t (J + 1) J (Qd J) ≤ q) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) := by
  have hbp : ∀ k, 0 < b k := fun k ↦ hb₀.trans_le (hb k)
  refine tendsto_logDetJet2_top_of_free_bounds κ Q Qd b G (opLevelNorm κ) ht hbp hQd hG c hg
    hrg hr (βb := b₀⁻¹) (ι := 1) (fun J ↦ ?_) (fun J ↦ jn_opNorm_one_le κ t J) hθ hθ' hα hφ hq
  refine (jn_opNorm_const_smul_one_le κ t J _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hbp J).le]
  exact inv_anti₀ hb₀ (hb J)

end Level

/-! ## ON4. The centred map of the instrument at zero amplitude in the operator norm -/

/-- `ON4` (`opNorm_centredP_c0_le`). The centred map of the instrument at zero amplitude has
the operator norm at most `√(8 · 17/36)`. -/
theorem opNorm_centredP_c0_le (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ) :
    ‖(centredP M c n2 n3 n4).map Jet2.c0‖ ≤ Real.sqrt (8 * (17 / 36)) := by
  refine opNorm_le_of_sum_normSq_le _ (Real.sqrt_nonneg _) fun w ↦ ?_
  rw [Real.sq_sqrt (by norm_num)]
  exact sum_normSq_centredP_c0_le M c n2 n3 n4 w

/-- `ON4` (`opNorm_normalised_centredP_mul_adjoint_le`). THE CONTRACTION `17/36` IN THE
OPERATOR NORM: with the map normalised by `1/√8`, the product of the operator norms of the map
at zero amplitude and of its adjoint is at most `17/36`. -/
theorem opNorm_normalised_centredP_mul_adjoint_le (M : ℕ) [NeZero M] (c : Bool)
    (n2 n3 n4 : ℕ) :
    ‖((Real.sqrt 8 : ℝ) : ℂ)⁻¹ • (centredP M c n2 n3 n4).map Jet2.c0‖
        * ‖(((Real.sqrt 8 : ℝ) : ℂ)⁻¹ • (centredP M c n2 n3 n4).map Jet2.c0)ᴴ‖
      ≤ 17 / 36 := by
  have h := opNorm_centredP_c0_le M c n2 n3 n4
  have h8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hn : ‖(((Real.sqrt 8 : ℝ) : ℂ)⁻¹)‖ = (Real.sqrt 8)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h8.le]
  rw [Matrix.l2_opNorm_conjTranspose, norm_smul, hn]
  have hsq : ‖(centredP M c n2 n3 n4).map Jet2.c0‖ ^ 2 ≤ 8 * (17 / 36) := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have h88 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have e : (Real.sqrt 8)⁻¹ * ‖(centredP M c n2 n3 n4).map Jet2.c0‖
        * ((Real.sqrt 8)⁻¹ * ‖(centredP M c n2 n3 n4).map Jet2.c0‖)
      = ‖(centredP M c n2 n3 n4).map Jet2.c0‖ ^ 2 * (Real.sqrt 8 ^ 2)⁻¹ := by
    ring
  rw [e, h88]
  linarith

end Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
