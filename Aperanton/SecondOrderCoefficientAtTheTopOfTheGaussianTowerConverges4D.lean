/-
  Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
  The first and second orders of the amplitude at the top of the Gaussian tower of block
  steps. A weight `t` on the order of the amplitude makes one bound of a matrix of jets,
  `ν(M₀) + t ν(M₁) + t² ν(M₂)`, submultiplicative; in it the increment of the top propagator
  of root 1517 is at most `r^J B`; the three coefficient matrices of the top propagator
  converge; the limit of the zero-amplitude part has the floor `1/b₀`; and the second-order
  coefficient `logDetJet2` of the operator at the top converges as the bottom level is taken
  finer.
-/
import Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

set_option linter.style.header false

/-!
# The second-order coefficient at the top of the Gaussian tower converges

## What it binds
Root 1247's `logDetJet2 M = Tr(M₀⁻¹ M₂) − (1/2) Tr((M₀⁻¹ M₁)²)` and its jets (`Jet2.mul_c1`,
`Jet2.mul_c2`, `Jet2.sum_c1`, `Jet2.sum_c2`, `jetLog2_det`, `jetLog2_mul`); root 1509's forms
(`reForm`, `nsq`, `PosRe`, `det_ne_zero_of_posRe`, `map_c0_inv`); root 1517's tower counted
from the top (`topC`, `topCd`, `push`, `descend`, `stepDefect`, `inv_descend`,
`inv_descend_succ_sub`, `reForm_conj`).

## The statement it supplies
Root 1262 names, among the statements the block step asks beyond its telescope, the
convergence of the coarse Schur complements at the top of the tower. Root 1517 holds the
increment of the top propagator as an identity of jets and the convergence of the forms at
zero amplitude. This module holds the convergence at the first and second orders of the
amplitude, and with it the convergence of `logDetJet2` of the operator at the top: the term
`logDetJet2 (H J)` of root 1262's `logDetJet2_tower`, read along towers whose bottom level is
taken finer.

## What it proves
* `SO1` (`map_c1_mul`, `map_c2_mul`). The first and second orders of the amplitude of a
  product of matrices of jets.
* `SO2` (`LevelNorm`, `jn`, `jn_nonneg`, `jn_mul_le`, `norm_entry_le`). A `LevelNorm` is a
  family of bounds `ν` of the complex matrices between the levels: nonnegative, subadditive,
  submultiplicative, and at the top level at least the norm of every entry. The weighted
  bound `jn t M = ν(M₀) + t ν(M₁) + t² ν(M₂)` is submultiplicative for `t ≥ 0`, and at the top
  level it bounds every entry of `M₀`, of `M₁` over `t` and of `M₂` over `t²`.
* `SO3` (`jn_sandwich_le`, `topInv`, `jn_topInv_succ_sub_le`). `jn (C_J D Cd_J)` is at most
  the product of the weighted bounds of the maps times `jn D`; with
  `jn (Q_k) · jn (Qd_k) ≤ r` and `jn (stepDefect J) ≤ B`, the increment of the top propagator
  is at most `r^J B` in the weighted bound.
* `SO4` (`reForm_ofReal_smul_one`, `reForm_inv`, `reForm_step_c0`, `floor_push_c0`,
  `floor_topInv`, `tendsto_reForm`). THE FLOOR OF THE TOP PROPAGATOR AT ZERO AMPLITUDE: from
  the first step on, `‖w‖² / b₀ ≤ Re (w† Γ₀ w)`; the form is continuous in the matrix.
* `SO5` (`logDetJet2_inv`, `tendsto_logDetJet2_of_components`,
  `exists_tendsto_of_norm_succ_sub_le`). `logDetJet2 M⁻¹ = −logDetJet2 M`; if the three
  coefficient matrices of a sequence of matrices of jets converge and the limit of the first
  is invertible, `logDetJet2` converges to `Tr(L₀⁻¹ L₂) − (1/2) Tr((L₀⁻¹ L₁)²)`.
* `SO6` (`tendsto_logDetJet2_top`). THE SECOND-ORDER COEFFICIENT AT THE TOP CONVERGES: with
  `t > 0`, `r < 1`, the bounds of `SO3`, sharpnesses `b_k > 0`, the map back the conjugate
  transpose of the map at zero amplitude and operators `G k` of positive real form at zero
  amplitude, `logDetJet2 (descend J (G J))` converges as `J` grows.
* `SO7` (`exists_weight`, `tendsto_logDetJet2_top_of_bounds`). THE SAME FROM BOUNDS ORDER BY
  ORDER: if `ν(Q_k at zero amplitude) ≤ ρ₁`, `ν(Qd_k at zero amplitude) ≤ ρ₂` with
  `ρ₁ ρ₂ < 1`, the first and second orders of the maps are bounded by one number, and the
  three orders of the one-step defect are bounded by one number, then a weight `t > 0`
  exists and `logDetJet2` of the operator at the top converges.

## From which hypotheses
`SO1`, `SO2`: none beyond `t ≥ 0`, `t > 0` where named. `SO3` to `SO7`: as named in each.

## How it meets the other roots
For the mean over the block the zero-amplitude inputs are on file (root 1516's
`sum_blockMean_le`, root 1444's `blockStep_latticeCov_sub_bounds`). The bounds of the first
and second orders of the maps and of the defect are the inputs this module names for a map
that carries the background.

## The domain of the theorems
Matrices of 2-jets over the complex numbers, on finite index types, every `LevelNorm`.
-/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

namespace Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

/-! ## SO1. The orders of the amplitude of a product -/

/-- `SO1` (`map_c1_mul`). The first order of the amplitude of a product. -/
theorem map_c1_mul {l m n : Type*} [Fintype m] {R : Type*} [CommRing R]
    (A : Matrix l m (Jet2 R)) (B : Matrix m n (Jet2 R)) :
    (A * B).map Jet2.c1 = A.map Jet2.c0 * B.map Jet2.c1 + A.map Jet2.c1 * B.map Jet2.c0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Jet2.sum_c1, Jet2.mul_c1,
    Finset.sum_add_distrib]

/-- `SO1` (`map_c2_mul`). The second order of the amplitude of a product. -/
theorem map_c2_mul {l m n : Type*} [Fintype m] {R : Type*} [CommRing R]
    (A : Matrix l m (Jet2 R)) (B : Matrix m n (Jet2 R)) :
    (A * B).map Jet2.c2
      = A.map Jet2.c0 * B.map Jet2.c2 + A.map Jet2.c1 * B.map Jet2.c1
        + A.map Jet2.c2 * B.map Jet2.c0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Jet2.sum_c2, Jet2.mul_c2,
    Finset.sum_add_distrib]

/-! ## SO2. Bounds between the levels and the weighted bound of a matrix of jets -/

/-- `SO2` (`LevelNorm`). A family of bounds of the complex matrices between the levels of a
tower: nonnegative, subadditive, submultiplicative, and at the top level at least the norm of
every entry. -/
structure LevelNorm (κ : ℕ → Type*) [∀ k, Fintype (κ k)] where
  /-- the bound of a matrix from the level `j` to the level `i` -/
  ν : ∀ i j : ℕ, Matrix (κ i) (κ j) ℂ → ℝ
  /-- the bound is nonnegative -/
  nonneg : ∀ (i j : ℕ) (A : Matrix (κ i) (κ j) ℂ), 0 ≤ ν i j A
  /-- the bound is subadditive -/
  add_le : ∀ (i j : ℕ) (A B : Matrix (κ i) (κ j) ℂ), ν i j (A + B) ≤ ν i j A + ν i j B
  /-- the bound is submultiplicative -/
  mul_le : ∀ (i j l : ℕ) (A : Matrix (κ i) (κ j) ℂ) (B : Matrix (κ j) (κ l) ℂ),
    ν i l (A * B) ≤ ν i j A * ν j l B
  /-- at the top level the bound is at least the norm of every entry -/
  entry_le : ∀ (A : Matrix (κ 0) (κ 0) ℂ) (a c : κ 0), ‖A a c‖ ≤ ν 0 0 A

section Weighted

variable {κ : ℕ → Type*} [∀ k, Fintype (κ k)]

/-- `SO2` (`jn`). The weighted bound of a matrix of jets:
`ν(M₀) + t ν(M₁) + t² ν(M₂)`. -/
def jn (N : LevelNorm κ) (t : ℝ) (i j : ℕ) (M : Matrix (κ i) (κ j) (Jet2 ℂ)) : ℝ :=
  N.ν i j (M.map Jet2.c0) + t * N.ν i j (M.map Jet2.c1) + t ^ 2 * N.ν i j (M.map Jet2.c2)

theorem jn_nonneg (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) {i j : ℕ}
    (M : Matrix (κ i) (κ j) (Jet2 ℂ)) : 0 ≤ jn N t i j M := by
  unfold jn
  have h0 := N.nonneg i j (M.map Jet2.c0)
  have h1 := mul_nonneg ht (N.nonneg i j (M.map Jet2.c1))
  have h2 := mul_nonneg (sq_nonneg t) (N.nonneg i j (M.map Jet2.c2))
  linarith

/-- `SO2` (`jn_mul_le`). The weighted bound is submultiplicative. -/
theorem jn_mul_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) {i j l : ℕ}
    (A : Matrix (κ i) (κ j) (Jet2 ℂ)) (B : Matrix (κ j) (κ l) (Jet2 ℂ)) :
    jn N t i l (A * B) ≤ jn N t i j A * jn N t j l B := by
  unfold jn
  rw [map_c0_mul, map_c1_mul, map_c2_mul]
  have a1 := N.nonneg i j (A.map Jet2.c1)
  have a2 := N.nonneg i j (A.map Jet2.c2)
  have b1 := N.nonneg j l (B.map Jet2.c1)
  have b2 := N.nonneg j l (B.map Jet2.c2)
  have h0 := N.mul_le i j l (A.map Jet2.c0) (B.map Jet2.c0)
  have h1 : N.ν i l (A.map Jet2.c0 * B.map Jet2.c1 + A.map Jet2.c1 * B.map Jet2.c0)
      ≤ N.ν i j (A.map Jet2.c0) * N.ν j l (B.map Jet2.c1)
        + N.ν i j (A.map Jet2.c1) * N.ν j l (B.map Jet2.c0) :=
    (N.add_le i l _ _).trans (add_le_add (N.mul_le i j l _ _) (N.mul_le i j l _ _))
  have h2 : N.ν i l (A.map Jet2.c0 * B.map Jet2.c2 + A.map Jet2.c1 * B.map Jet2.c1
        + A.map Jet2.c2 * B.map Jet2.c0)
      ≤ N.ν i j (A.map Jet2.c0) * N.ν j l (B.map Jet2.c2)
        + N.ν i j (A.map Jet2.c1) * N.ν j l (B.map Jet2.c1)
        + N.ν i j (A.map Jet2.c2) * N.ν j l (B.map Jet2.c0) :=
    (N.add_le i l _ _).trans (add_le_add ((N.add_le i l _ _).trans
      (add_le_add (N.mul_le i j l _ _) (N.mul_le i j l _ _))) (N.mul_le i j l _ _))
  have e1 := mul_le_mul_of_nonneg_left h1 ht
  have e2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  have r1 : 0 ≤ t ^ 3 * (N.ν i j (A.map Jet2.c1) * N.ν j l (B.map Jet2.c2)
      + N.ν i j (A.map Jet2.c2) * N.ν j l (B.map Jet2.c1)) :=
    mul_nonneg (pow_nonneg ht 3) (add_nonneg (mul_nonneg a1 b2) (mul_nonneg a2 b1))
  have r2 : 0 ≤ t ^ 4 * (N.ν i j (A.map Jet2.c2) * N.ν j l (B.map Jet2.c2)) :=
    mul_nonneg (pow_nonneg ht 4) (mul_nonneg a2 b2)
  nlinarith [h0, e1, e2, r1, r2]

/-- `SO2` (`norm_entry_le`). At the top level the weighted bound bounds every entry of the
zero-amplitude part, of the first order over `t` and of the second order over `t²`. -/
theorem norm_entry_le (N : LevelNorm κ) {t : ℝ} (ht : 0 < t)
    (E : Matrix (κ 0) (κ 0) (Jet2 ℂ)) (a c : κ 0) :
    ‖(E a c).c0‖ ≤ jn N t 0 0 E ∧ ‖(E a c).c1‖ ≤ jn N t 0 0 E / t
      ∧ ‖(E a c).c2‖ ≤ jn N t 0 0 E / t ^ 2 := by
  have h0 := N.entry_le (E.map Jet2.c0) a c
  have h1 := N.entry_le (E.map Jet2.c1) a c
  have h2 := N.entry_le (E.map Jet2.c2) a c
  simp only [Matrix.map_apply] at h0 h1 h2
  have n0 := N.nonneg 0 0 (E.map Jet2.c0)
  have n1 := mul_nonneg ht.le (N.nonneg 0 0 (E.map Jet2.c1))
  have n2 := mul_nonneg (sq_nonneg t) (N.nonneg 0 0 (E.map Jet2.c2))
  unfold jn
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ ht]
    have e := mul_le_mul_of_nonneg_right h1 ht.le
    linarith
  · rw [le_div_iff₀ (pow_pos ht 2)]
    have e := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
    linarith

end Weighted

/-! ## SO3. The increment of the top propagator in the weighted bound -/

section Tower

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
variable (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
  (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
  (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))

/-- `SO3` (`jn_sandwich_le`). The weighted bound of `C_J D Cd_J` is at most the product of
the weighted bounds of the maps times the weighted bound of `D`. -/
theorem jn_sandwich_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) (J : ℕ) :
    ∀ D : Matrix (κ J) (κ J) (Jet2 ℂ),
      jn N t 0 0 (topC κ Q J * D * topCd κ Qd J)
        ≤ (∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k))
          * jn N t J J D := by
  induction J with
  | zero =>
    intro D
    rw [topC_zero, topCd_zero, Matrix.one_mul, Matrix.mul_one, Finset.prod_range_zero,
      one_mul]
  | succ J ih =>
    intro D
    have e : topC κ Q (J + 1) * D * topCd κ Qd (J + 1)
        = topC κ Q J * (Q J * D * Qd J) * topCd κ Qd J := by
      rw [topC_succ, topCd_succ]
      simp only [Matrix.mul_assoc]
    rw [e, Finset.prod_range_succ]
    have h2 : jn N t J J (Q J * D * Qd J)
        ≤ jn N t J (J + 1) (Q J) * jn N t (J + 1) (J + 1) D * jn N t (J + 1) J (Qd J) :=
      (jn_mul_le N ht _ _).trans
        (mul_le_mul_of_nonneg_right (jn_mul_le N ht _ _) (jn_nonneg N ht _))
    have hP : 0 ≤ ∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) :=
      Finset.prod_nonneg fun k _ ↦ mul_nonneg (jn_nonneg N ht _) (jn_nonneg N ht _)
    calc jn N t 0 0 (topC κ Q J * (Q J * D * Qd J) * topCd κ Qd J)
        ≤ (∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k))
            * jn N t J J (Q J * D * Qd J) := ih _
      _ ≤ (∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k))
            * (jn N t J (J + 1) (Q J) * jn N t (J + 1) (J + 1) D
              * jn N t (J + 1) J (Qd J)) := mul_le_mul_of_nonneg_left h2 hP
      _ = (∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k))
            * (jn N t J (J + 1) (Q J) * jn N t (J + 1) J (Qd J))
            * jn N t (J + 1) (J + 1) D := by ring

/-- `SO3` (`topInv`). The propagator at the top of the tower started at the level `J`. -/
noncomputable def topInv (J : ℕ) : Matrix (κ 0) (κ 0) (Jet2 ℂ) :=
  (descend κ Q Qd b J (G J))⁻¹

/-- `SO3` (`jn_topInv_succ_sub_le`). The increment of the top propagator is at most `r^J B`
in the weighted bound. -/
theorem jn_topInv_succ_sub_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {r B : ℝ}
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hB : ∀ J, jn N t J J (stepDefect κ Q Qd b G J) ≤ B) (J : ℕ) :
    jn N t 0 0 (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) ≤ r ^ J * B := by
  unfold topInv
  rw [inv_descend_succ_sub κ Q Qd b hb hQd G hG J]
  refine (jn_sandwich_le κ Q Qd N ht J _).trans ?_
  have hr0 : 0 ≤ r :=
    (mul_nonneg (jn_nonneg N ht _) (jn_nonneg N ht _)).trans (hr 0)
  have hP : ∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k)
      ≤ r ^ J := by
    calc ∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k)
        ≤ ∏ _k ∈ Finset.range J, r :=
          Finset.prod_le_prod₀
            (fun k _ ↦ mul_nonneg (jn_nonneg N ht _) (jn_nonneg N ht _)) (fun k _ ↦ hr k)
      _ = r ^ J := by rw [Finset.prod_const, Finset.card_range]
  exact mul_le_mul hP (hB J) (jn_nonneg N ht _) (pow_nonneg hr0 J)

/-! ## SO4. The floor of the top propagator at zero amplitude -/

/-- `SO4` (`reForm_ofReal_smul_one`). The form of a real multiple of the identity. -/
theorem reForm_ofReal_smul_one {n : Type*} [Fintype n] [DecidableEq n] (x : ℝ)
    (w : n → ℂ) : reForm (((x : ℝ) : ℂ) • (1 : Matrix n n ℂ)) w = x * nsq w := by
  unfold reForm
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, re_star_dotProduct_self]

/-- `SO4` (`reForm_inv`). The form of the inverse at `w` is the form of the matrix at
`M⁻¹ w`. -/
theorem reForm_inv {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : M.det ≠ 0) (w : n → ℂ) : reForm M⁻¹ w = reForm M (M⁻¹ *ᵥ w) := by
  unfold reForm
  have hw : M *ᵥ (M⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  rw [hw]
  exact re_star_dotProduct_comm w (M⁻¹ *ᵥ w)

/-- `SO4` (`reForm_step_c0`). The form at zero amplitude of one step of the propagator. -/
theorem reForm_step_c0 (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ) (k : ℕ)
    (Γ : Matrix (κ (k + 1)) (κ (k + 1)) (Jet2 ℂ)) (w : κ k → ℂ) :
    reForm ((constHom (((b k : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ k) (κ k) (Jet2 ℂ))
        + Q k * Γ * Qd k).map Jet2.c0) w
      = (b k)⁻¹ * nsq w + reForm (Γ.map Jet2.c0) (((Q k).map Jet2.c0)ᴴ *ᵥ w) := by
  rw [map_c0_add, map_c0_constHom_smul, map_c0_one, map_c0_mul, map_c0_mul, hQd k,
    reForm_add, reForm_conj, ← Complex.ofReal_inv, reForm_ofReal_smul_one]

/-- `SO4` (`floor_push_c0`). From the first step on, the propagator pushed to the top has
the floor `1/b₀` at zero amplitude, for a propagator of nonnegative form. -/
theorem floor_push_c0 (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ) (n : ℕ) :
    ∀ Γ : Matrix (κ (n + 1)) (κ (n + 1)) (Jet2 ℂ),
      (∀ v, 0 ≤ reForm (Γ.map Jet2.c0) v) →
      ∀ w : κ 0 → ℂ, (b 0)⁻¹ * nsq w
        ≤ reForm ((push κ Q Qd (fun j ↦ constHom (((b j : ℝ) : ℂ))⁻¹) (n + 1) Γ).map
            Jet2.c0) w := by
  induction n with
  | zero =>
    intro Γ hΓ w
    rw [push_succ, push_zero, reForm_step_c0 κ Q Qd b hQd 0 Γ w]
    linarith [hΓ (((Q 0).map Jet2.c0)ᴴ *ᵥ w)]
  | succ n ih =>
    intro Γ hΓ w
    rw [push_succ]
    refine ih _ (fun v ↦ ?_) w
    rw [reForm_step_c0 κ Q Qd b hQd (n + 1) Γ v]
    have h1 := mul_nonneg (inv_nonneg.mpr (hb (n + 1)).le) (nsq_nonneg v)
    linarith [hΓ (((Q (n + 1)).map Jet2.c0)ᴴ *ᵥ v)]

/-- `SO4` (`floor_topInv`). THE FLOOR OF THE TOP PROPAGATOR AT ZERO AMPLITUDE, from the
first step on. -/
theorem floor_topInv (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (n : ℕ) (w : κ 0 → ℂ) :
    (b 0)⁻¹ * nsq w ≤ reForm ((topInv κ Q Qd b G (n + 1)).map Jet2.c0) w := by
  unfold topInv
  rw [(inv_descend κ Q Qd b hb hQd (n + 1) (G (n + 1)) (hG (n + 1))).2]
  refine floor_push_c0 κ Q Qd b hb hQd n _ (fun v ↦ ?_) w
  rw [map_c0_inv _ (det_ne_zero_of_posRe (hG (n + 1))),
    reForm_inv (det_ne_zero_of_posRe (hG (n + 1)))]
  exact reForm_nonneg_of_posRe (hG (n + 1)) _

end Tower

/-- `SO4` (`tendsto_reForm`). The form is continuous in the matrix. -/
theorem tendsto_reForm {n : Type*} [Fintype n] {M : ℕ → Matrix n n ℂ} {L : Matrix n n ℂ}
    (h : Tendsto M atTop (𝓝 L)) (w : n → ℂ) :
    Tendsto (fun J ↦ reForm (M J) w) atTop (𝓝 (reForm L w)) := by
  have hc : Continuous fun A : Matrix n n ℂ ↦ reForm A w := by
    change Continuous fun A : Matrix n n ℂ ↦ (∑ i, star w i * ∑ j, A i j * w j).re
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        (continuous_id.matrix_elem i j).mul continuous_const))
  exact (hc.tendsto L).comp h

/-! ## SO5. The second-order coefficient of a limit -/

/-- `SO5` (`logDetJet2_inv`). The second-order coefficient of the inverse is the negative of
the second-order coefficient. -/
theorem logDetJet2_inv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (Jet2 ℂ))
    (h : det (M.map Jet2.c0) ≠ 0) : logDetJet2 M⁻¹ = -logDetJet2 M := by
  have hu : IsUnit M.det := isUnit_det_of_c0 M h
  have hinv0 : det ((M⁻¹).map Jet2.c0) ≠ 0 := by
    rw [map_c0_inv M h]
    intro hz
    have h1 := congrArg Matrix.det
      (Matrix.nonsing_inv_mul (M.map Jet2.c0) (isUnit_iff_ne_zero.mpr h))
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmul : det M⁻¹ * det M = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul M hu, Matrix.det_one]
  have hc0 : (det M).c0 ≠ 0 := by
    rw [det_c0]
    exact h
  have hc0' : (det M⁻¹).c0 ≠ 0 := by
    rw [det_c0]
    exact hinv0
  have hlog := jetLog2_mul hc0' hc0
  have h1 : jetLog2 (1 : Jet2 ℂ) = 0 := by simp [jetLog2]
  rw [hmul, h1, jetLog2_det _ hinv0, jetLog2_det _ h] at hlog
  linear_combination -hlog

/-- `SO5` (`tendsto_logDetJet2_of_components`). If the three coefficient matrices converge
and the limit of the first is invertible, the second-order coefficient converges. -/
theorem tendsto_logDetJet2_of_components {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℕ → Matrix n n (Jet2 ℂ)} {L0 L1 L2 : Matrix n n ℂ}
    (h0 : Tendsto (fun J ↦ (M J).map Jet2.c0) atTop (𝓝 L0))
    (h1 : Tendsto (fun J ↦ (M J).map Jet2.c1) atTop (𝓝 L1))
    (h2 : Tendsto (fun J ↦ (M J).map Jet2.c2) atTop (𝓝 L2)) (hdet : L0.det ≠ 0) :
    Tendsto (fun J ↦ logDetJet2 (M J)) atTop
      (𝓝 (trace (L0⁻¹ * L2) - (1 / 2) * trace (L0⁻¹ * L1 * (L0⁻¹ * L1)))) := by
  have e : ∀ A : Matrix n n ℂ, A⁻¹ = (A.det)⁻¹ • A.adjugate := fun A ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv : Tendsto (fun J ↦ ((M J).map Jet2.c0)⁻¹) atTop (𝓝 L0⁻¹) := by
    simp only [e]
    exact ((((continuous_id.matrix_det).tendsto L0).comp h0).inv₀ hdet).smul
      (((continuous_id.matrix_adjugate).tendsto L0).comp h0)
  have htr : ∀ {A : ℕ → Matrix n n ℂ} {a : Matrix n n ℂ}, Tendsto A atTop (𝓝 a) →
      Tendsto (fun J ↦ trace (A J)) atTop (𝓝 (trace a)) :=
    fun hA ↦ ((continuous_id.matrix_trace).tendsto _).comp hA
  unfold logDetJet2
  exact (htr (hinv.mul h2)).sub ((htr ((hinv.mul h1).mul (hinv.mul h1))).const_mul _)

/-- `SO5` (`exists_tendsto_of_norm_succ_sub_le`). A complex sequence whose increments are at
most `K r^J` with `r < 1` converges. -/
theorem exists_tendsto_of_norm_succ_sub_le {x : ℕ → ℂ} {K r : ℝ} (hr1 : r < 1)
    (h : ∀ J, ‖x (J + 1) - x J‖ ≤ K * r ^ J) : ∃ L : ℂ, Tendsto x atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r K hr1 fun n ↦ by
    rw [dist_comm, dist_eq_norm]
    exact h n)

/-! ## SO6. The second-order coefficient at the top converges -/

section Main

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
variable (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
  (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
  (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))

/-- `SO6` (`tendsto_logDetJet2_top`). THE SECOND-ORDER COEFFICIENT OF THE OPERATOR AT THE TOP
OF THE TOWER CONVERGES as the bottom level is taken finer. -/
theorem tendsto_logDetJet2_top (N : LevelNorm κ) {t : ℝ} (ht : 0 < t) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {r B : ℝ} (hr1 : r < 1)
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hB : ∀ J, jn N t J J (stepDefect κ Q Qd b G J) ≤ B) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) := by
  have hinc := fun J ↦ jn_topInv_succ_sub_le κ Q Qd b G N ht.le hb hQd hG hr hB J
  have e0 : ∀ a c, ∃ L : ℂ,
      Tendsto (fun J ↦ (topInv κ Q Qd b G J a c).c0) atTop (𝓝 L) := fun a c ↦
    exists_tendsto_of_norm_succ_sub_le (K := B) hr1 fun J ↦ by
      have h := (norm_entry_le N ht
        (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) a c).1
      rw [Matrix.sub_apply, Jet2.sub_c0] at h
      exact (h.trans (hinc J)).trans_eq (mul_comm _ _)
  have e1 : ∀ a c, ∃ L : ℂ,
      Tendsto (fun J ↦ (topInv κ Q Qd b G J a c).c1) atTop (𝓝 L) := fun a c ↦
    exists_tendsto_of_norm_succ_sub_le (K := B / t) hr1 fun J ↦ by
      have h := (norm_entry_le N ht
        (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) a c).2.1
      rw [Matrix.sub_apply, Jet2.sub_c1] at h
      exact (h.trans (div_le_div_of_nonneg_right (hinc J) ht.le)).trans_eq (by ring)
  have e2 : ∀ a c, ∃ L : ℂ,
      Tendsto (fun J ↦ (topInv κ Q Qd b G J a c).c2) atTop (𝓝 L) := fun a c ↦
    exists_tendsto_of_norm_succ_sub_le (K := B / t ^ 2) hr1 fun J ↦ by
      have h := (norm_entry_le N ht
        (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) a c).2.2
      rw [Matrix.sub_apply, Jet2.sub_c2] at h
      exact (h.trans (div_le_div_of_nonneg_right (hinc J) (pow_pos ht 2).le)).trans_eq
        (by ring)
  choose L0 hL0 using e0
  choose L1 hL1 using e1
  choose L2 hL2 using e2
  have hM0 : Tendsto (fun J ↦ (topInv κ Q Qd b G J).map Jet2.c0) atTop
      (𝓝 (Matrix.of L0)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ hL0 a c
  have hM1 : Tendsto (fun J ↦ (topInv κ Q Qd b G J).map Jet2.c1) atTop
      (𝓝 (Matrix.of L1)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ hL1 a c
  have hM2 : Tendsto (fun J ↦ (topInv κ Q Qd b G J).map Jet2.c2) atTop
      (𝓝 (Matrix.of L2)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ hL2 a c
  have hfloor : ∀ w : κ 0 → ℂ, (b 0)⁻¹ * nsq w ≤ reForm (Matrix.of L0) w := fun w ↦
    ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_reForm hM0 w))
      fun n ↦ floor_topInv κ Q Qd b G hb hQd hG n w
  have hpos : PosRe (Matrix.of L0) := fun w hw ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr (hb 0)) (nsq_pos hw)) (hfloor w)
  have hlim := tendsto_logDetJet2_of_components hM0 hM1 hM2 (det_ne_zero_of_posRe hpos)
  have hfun : (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J)))
      = fun J ↦ -logDetJet2 (topInv κ Q Qd b G J) := funext fun J ↦ by
    unfold topInv
    rw [logDetJet2_inv _
      (det_ne_zero_of_posRe (inv_descend κ Q Qd b hb hQd J (G J) (hG J)).1), neg_neg]
  rw [hfun]
  exact ⟨_, hlim.neg⟩

/-! ## SO7. The same from bounds order by order -/

/-- `SO7` (`exists_weight`). If `ρ₁ ρ₂ < 1`, a weight `t ∈ (0, 1]` keeps
`(ρ₁ + t α + t² α)(ρ₂ + t α + t² α)` below one. -/
theorem exists_weight {ρ₁ ρ₂ α : ℝ} (h : ρ₁ * ρ₂ < 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1
      ∧ (ρ₁ + t * α + t ^ 2 * α) * (ρ₂ + t * α + t ^ 2 * α) < 1 := by
  have hc : Continuous fun t : ℝ ↦
      (ρ₁ + t * α + t ^ 2 * α) * (ρ₂ + t * α + t ^ 2 * α) := by fun_prop
  have h0 : (ρ₁ + (0 : ℝ) * α + (0 : ℝ) ^ 2 * α) * (ρ₂ + (0 : ℝ) * α + (0 : ℝ) ^ 2 * α) < 1 := by
    simpa using h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (ρ₁ + t * α + t ^ 2 * α) * (ρ₂ + t * α + t ^ 2 * α) < 1 :=
    hc.continuousAt.eventually (Iio_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hpos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  refine ⟨min (ε / 2) 1, hpos, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- `SO7` (`tendsto_logDetJet2_top_of_bounds`). THE SECOND-ORDER COEFFICIENT AT THE TOP
CONVERGES when the zero-amplitude parts of the maps contract and the higher orders of the
maps and the three orders of the one-step defect are bounded. -/
theorem tendsto_logDetJet2_top_of_bounds (N : LevelNorm κ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {ρ₁ ρ₂ α β : ℝ} (hρ : ρ₁ * ρ₂ < 1)
    (hQ0 : ∀ k, N.ν k (k + 1) ((Q k).map Jet2.c0) ≤ ρ₁)
    (hQd0 : ∀ k, N.ν (k + 1) k ((Qd k).map Jet2.c0) ≤ ρ₂)
    (hQ1 : ∀ k, N.ν k (k + 1) ((Q k).map Jet2.c1) ≤ α)
    (hQ2 : ∀ k, N.ν k (k + 1) ((Q k).map Jet2.c2) ≤ α)
    (hQd1 : ∀ k, N.ν (k + 1) k ((Qd k).map Jet2.c1) ≤ α)
    (hQd2 : ∀ k, N.ν (k + 1) k ((Qd k).map Jet2.c2) ≤ α)
    (hD0 : ∀ J, N.ν J J ((stepDefect κ Q Qd b G J).map Jet2.c0) ≤ β)
    (hD1 : ∀ J, N.ν J J ((stepDefect κ Q Qd b G J).map Jet2.c1) ≤ β)
    (hD2 : ∀ J, N.ν J J ((stepDefect κ Q Qd b G J).map Jet2.c2) ≤ β) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) := by
  obtain ⟨t, ht0, -, hlt⟩ := exists_weight (α := α) hρ
  refine tendsto_logDetJet2_top κ Q Qd b G N ht0 hb hQd hG hlt (fun k ↦ ?_)
    (B := β + t * β + t ^ 2 * β) (fun J ↦ ?_)
  · have h1 : jn N t k (k + 1) (Q k) ≤ ρ₁ + t * α + t ^ 2 * α := by
      unfold jn
      have e1 := mul_le_mul_of_nonneg_left (hQ1 k) ht0.le
      have e2 := mul_le_mul_of_nonneg_left (hQ2 k) (sq_nonneg t)
      linarith [hQ0 k]
    have h2 : jn N t (k + 1) k (Qd k) ≤ ρ₂ + t * α + t ^ 2 * α := by
      unfold jn
      have e1 := mul_le_mul_of_nonneg_left (hQd1 k) ht0.le
      have e2 := mul_le_mul_of_nonneg_left (hQd2 k) (sq_nonneg t)
      linarith [hQd0 k]
    exact mul_le_mul h1 h2 (jn_nonneg N ht0.le _) ((jn_nonneg N ht0.le _).trans h1)
  · unfold jn
    have e1 := mul_le_mul_of_nonneg_left (hD1 J) ht0.le
    have e2 := mul_le_mul_of_nonneg_left (hD2 J) (sq_nonneg t)
    linarith [hD0 J]

end Main

end Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
