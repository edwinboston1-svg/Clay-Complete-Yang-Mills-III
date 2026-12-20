/-
  Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
  The one-step defect of root 1517 with its cancellations taken between the propagators at
  zero amplitude of the two levels: the inverse of an operator of jets is its free propagator
  times a finite series, so the defect is an explicit combination of five matrices of jets,
  and its weighted bound follows from theirs; with it, the convergence of the second-order
  coefficient at the top of the Gaussian tower from bounds of those five at every level, two
  of them allowed to grow with the level.
-/
import Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

set_option linter.style.header false

/-!
# The one-step defect from the intertwining defect between the free propagators

## What it binds
Root 1517's tower and `stepDefect`; root 1518's `LevelNorm`, the weighted bound `jn`,
`jn_mul_le`, `jn_nonneg`, `map_c1_mul`, `map_c2_mul`; root 1509's `PosRe`,
`det_ne_zero_of_posRe`, `map_c0_mul`, `map_c0_sub`, `map_c0_add`; root 1262's `map_c0_one`;
the library's `stepDefect_eq` and `tendsto_logDetJet2_top_growing` (the convergence at the
top under a bound `B g^J` of the defect).

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step asks, in item 3 of its next
proofs: prove the cancellation inside the difference before taking norms. The field of
`tendsto_logDetJet2_top_growing` is `hB`, a bound `B g^J` of the weighted bound of the
one-step defect `D_J = b_J⁻¹ + Q G_{J+1}⁻¹ Qd − G_J⁻¹`. Each of the two large terms of `D_J`
is of the size of a propagator, the square of the side at zero amplitude.

`jn_stepDefect_le` holds that field from five bounds. With `K`, `K'` the propagators at zero
amplitude of the levels `J`, `J + 1`, as matrices of constant jets (`freeProp`):
`θ` bounds `1 − K G_J`, `θ'` bounds `1 − G_{J+1} K'`, `α` bounds `K (c Q Qd − 1)`,
`φ` bounds `K (G_J Q − c Q G_{J+1}) K'`, `q` bounds the map back, and
`jn(D_J) ≤ βb + (ι + θ + θ²) α + (ι + θ + θ²) φ (ι' + θ' + θ'²) q`.
The differences `c Q Qd − 1` and `G_J Q − c Q G_{J+1}` stand between the propagators before
any bound is taken. `tendsto_logDetJet2_top_of_free_bounds` is the convergence at the top
with `α` and `φ` allowed to grow as `g^J`, `r g < 1`.

The five were measured in floating point on root 1247's instrument with the centred block map,
`c = 4`, the maps normalised by `1/√8`, the fine side at half the amplitude of the coarse side,
for one block step from the side `2M` to the side `M` (`hand_20261210b/centered_1219/defect`:
`struct_bed.cjs`, `assembly_bed.cjs`). Charged family, lowest momentum triple, sides 3, 4, 6, 8,
12, 16, 24, 32, operator norms of the orders in the amplitude of the coarse side: the first and
second orders of `1 − K G` divided by `M` and `M²` are between 1.91 and 2.09 and 1.82 falling to
1.03; those of `1 − G' K'` are 2.02 to 2.09 and 1.10 falling to 1.02; the zero order of
`K (4 Q Qd − 1)` is 0.096 rising to 0.135, its first and second orders divided by `M²` and `M³`
fall from 0.081 and 0.107 to 0.0072 and 0.0063; the three orders of `K (G Q − 4 Q G') K'`
divided by `M`, `M²`, `M³` are 0.115 rising to 0.141, 0.199 to 0.195, and 0.27 falling to 0.046;
the three orders of the map back are at most 0.65, 2.33 and 5.62. At the triples `(1,0,0)` and
`(2,0,0)` of the charged family and at the lowest triple of the neutral family, sides 4, 8, 16,
the quotients of the first four are at most their values at the lowest triple of the charged
family at the same side, and the three orders of the map back are at most 0.67, 2.27 and 5.92.

In the tower the level `J` has the side `M₀ 2^J` and its jets, in the amplitude of the top,
carry `2^(−J)` and `4^(−J)`; with the weight `t` at the top the weight on the level's own
first order is `τ/M`, `τ = t M₀`. Then `θ`, `θ'` and `q` are bounded in the level and `α`,
`φ` are at most a constant times the side: `g = 2`.

## What it defines and proves
* `DI1` (`map_c1_add`, `map_c2_add`, `map_c1_one`, `map_c2_one`, `map_c0_smul`,
  `mul_mul_eq_zero_of_c0`). The product of three matrices of jets that vanish at zero
  amplitude is zero.
* `DI2` (`freeProp`, `map_c0_freeProp`, `map_c1_freeProp`, `map_c2_freeProp`,
  `map_c0_one_sub_freeProp_mul`, `map_c0_one_sub_mul_freeProp`,
  `map_c1_one_sub_freeProp_mul`, `map_c2_one_sub_freeProp_mul`,
  `inv_eq_neumann_mul_freeProp`, `inv_eq_freeProp_mul_neumann`, `map_c0_sandwich`). THE
  INVERSE THROUGH THE FREE PROPAGATOR: with `S = 1 − K G`, `G⁻¹ = (1 + S + S²) K`; with
  `S = 1 − G K`, `G⁻¹ = K (1 + S + S²)`; the orders of `1 − K G` are `0`, `−G₀⁻¹ G₁`,
  `−G₀⁻¹ G₂`; at zero amplitude `K (G Q − c Q G') K'` is `Q₀ G'₀⁻¹ − c₀ G₀⁻¹ Q₀`.
* `DI3` (`jn_add_le`, `jn_assembly_le`). The weighted bound is subadditive; the weighted
  bound of `B₀ + U A + U F U' Y`.
* `DI4` (`stepDefect_eq_free`). THE DEFECT THROUGH THE FREE PROPAGATORS, an identity of
  matrices of jets.
* `DI5` (`jn_neumann_le`, `jn_stepDefect_le`). THE WEIGHTED BOUND OF THE DEFECT FROM THE
  FIVE BOUNDS.
* `DI6` (`tendsto_logDetJet2_top_of_free_bounds`). THE SECOND-ORDER COEFFICIENT AT THE TOP
  CONVERGES from the five bounds at every level.

## From which hypotheses
`DI1`: none. `DI2`: a nonzero determinant at zero amplitude where an inverse is named.
`DI4`: a form of positive real part at zero amplitude of every `G k`. `DI5`, `DI6`: the
bounds named in each; `DI6` also `b_k > 0`, the map back the conjugate transpose of the map
at zero amplitude, `g ≥ 1`, `r g < 1`.

## The constants at the values their hypotheses force With the measured values at the side 32
and `τ = 1/10`: `θ = 0.218`, `θ' = 0.217`, `ι + θ + θ² = 1.265`, and the right side of
`jn_stepDefect_le` without `βb`, divided by the side, is 0.168, against 0.0139 for the weighted
bound of the defect without `b⁻¹`; at the sides 4, 8, 16 the two read 0.195, 0.188, 0.176
against 0.0378, 0.0291, 0.0198. With `τ = 1` the right side divided by the side is 50.1 at the
side 32 (`θ = 3.10`). With the contraction `17/36` of the centred map at zero amplitude and
`g = 2`, `r g < 1` asks the weight `t` to keep `(√(17/36) + t q₁ + t² q₂)² · 2 < 1`; at
`q₁ = 2.33`, `q₂ = 5.92` it holds at every `t ≤ 0.008`. -/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

namespace Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D

/-! ## DI1. Matrices of jets with no zero order -/

theorem map_c1_add {l m : Type*} (A B : Matrix l m (Jet2 ℂ)) :
    (A + B).map Jet2.c1 = A.map Jet2.c1 + B.map Jet2.c1 := by
  ext i j
  simp

theorem map_c2_add {l m : Type*} (A B : Matrix l m (Jet2 ℂ)) :
    (A + B).map Jet2.c2 = A.map Jet2.c2 + B.map Jet2.c2 := by
  ext i j
  simp

theorem map_c1_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n (Jet2 ℂ)).map Jet2.c1 = 0 := by
  ext i j
  simp [Matrix.one_apply, apply_ite Jet2.c1]

theorem map_c2_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n (Jet2 ℂ)).map Jet2.c2 = 0 := by
  ext i j
  simp [Matrix.one_apply, apply_ite Jet2.c2]

theorem map_c0_smul {m n : Type*} (c : Jet2 ℂ) (A : Matrix m n (Jet2 ℂ)) :
    (c • A).map Jet2.c0 = c.c0 • A.map Jet2.c0 := by
  ext i j
  simp [Matrix.smul_apply]

/-- `DI1` (`mul_mul_eq_zero_of_c0`). The product of three matrices of jets that vanish at zero
amplitude is zero. -/
theorem mul_mul_eq_zero_of_c0 {l m n o : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m (Jet2 ℂ)) (B : Matrix m n (Jet2 ℂ)) (C : Matrix n o (Jet2 ℂ))
    (hA : A.map Jet2.c0 = 0) (hB : B.map Jet2.c0 = 0) (hC : C.map Jet2.c0 = 0) :
    A * B * C = 0 := by
  have h0 : (A * B * C).map Jet2.c0 = 0 := by
    simp only [map_c0_mul, hA, hB, hC, Matrix.mul_zero]
  have h1 : (A * B * C).map Jet2.c1 = 0 := by
    simp only [map_c0_mul, map_c1_mul, hA, hB, hC, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have h2 : (A * B * C).map Jet2.c2 = 0 := by
    simp only [map_c0_mul, map_c1_mul, map_c2_mul, hA, hB, hC, Matrix.mul_zero,
      Matrix.zero_mul, add_zero]
  refine Matrix.ext fun i j ↦ Jet2.ext ?_ ?_ ?_
  · simpa using congrFun (congrFun h0 i) j
  · simpa using congrFun (congrFun h1 i) j
  · simpa using congrFun (congrFun h2 i) j

/-! ## DI2. The inverse of an operator of jets through its propagator at zero amplitude -/

/-- `DI2` (`freeProp`). The propagator at zero amplitude, as a matrix of constant jets. -/
noncomputable def freeProp {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n (Jet2 ℂ)) :
    Matrix n n (Jet2 ℂ) :=
  ((G.map Jet2.c0)⁻¹).map constHom

theorem map_c0_freeProp {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n (Jet2 ℂ)) :
    (freeProp G).map Jet2.c0 = (G.map Jet2.c0)⁻¹ := by
  ext i j
  simp [freeProp]

theorem map_c1_freeProp {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n (Jet2 ℂ)) :
    (freeProp G).map Jet2.c1 = 0 := by
  ext i j
  simp [freeProp]

theorem map_c2_freeProp {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n (Jet2 ℂ)) :
    (freeProp G).map Jet2.c2 = 0 := by
  ext i j
  simp [freeProp]

/-- `DI2` (`map_c0_one_sub_freeProp_mul`). `1 − K G` vanishes at zero amplitude. -/
theorem map_c0_one_sub_freeProp_mul {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n (Jet2 ℂ)) (h : det (G.map Jet2.c0) ≠ 0) :
    (1 - freeProp G * G).map Jet2.c0 = 0 := by
  rw [map_c0_sub, map_c0_one, map_c0_mul, map_c0_freeProp,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), sub_self]

/-- `DI2` (`map_c0_one_sub_mul_freeProp`). `1 − G K` vanishes at zero amplitude. -/
theorem map_c0_one_sub_mul_freeProp {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n (Jet2 ℂ)) (h : det (G.map Jet2.c0) ≠ 0) :
    (1 - G * freeProp G).map Jet2.c0 = 0 := by
  rw [map_c0_sub, map_c0_one, map_c0_mul, map_c0_freeProp,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), sub_self]

/-- `DI2` (`map_c1_one_sub_freeProp_mul`). The first order of `1 − K G` is `−G₀⁻¹ G₁`. -/
theorem map_c1_one_sub_freeProp_mul {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n (Jet2 ℂ)) :
    (1 - freeProp G * G).map Jet2.c1 = -((G.map Jet2.c0)⁻¹ * G.map Jet2.c1) := by
  rw [Matrix.map_sub Jet2.c1 Jet2.sub_c1, map_c1_one, map_c1_mul, map_c0_freeProp,
    map_c1_freeProp, Matrix.zero_mul, add_zero, zero_sub]

/-- `DI2` (`map_c2_one_sub_freeProp_mul`). The second order of `1 − K G` is `−G₀⁻¹ G₂`. -/
theorem map_c2_one_sub_freeProp_mul {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n (Jet2 ℂ)) :
    (1 - freeProp G * G).map Jet2.c2 = -((G.map Jet2.c0)⁻¹ * G.map Jet2.c2) := by
  rw [Matrix.map_sub Jet2.c2 Jet2.sub_c2, map_c2_one, map_c2_mul, map_c0_freeProp,
    map_c1_freeProp, map_c2_freeProp, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero,
    zero_sub]

/-- `DI2` (`inv_eq_neumann_mul_freeProp`). With `S = 1 − K G`: `G⁻¹ = (1 + S + S²) K`. -/
theorem inv_eq_neumann_mul_freeProp {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n (Jet2 ℂ)) (h : det (G.map Jet2.c0) ≠ 0) :
    G⁻¹ = (1 + (1 - freeProp G * G) + (1 - freeProp G * G) * (1 - freeProp G * G))
      * freeProp G := by
  have hc := map_c0_one_sub_freeProp_mul G h
  generalize hS : 1 - freeProp G * G = S at hc ⊢
  have hKG : freeProp G * G = 1 - S := by
    rw [← hS]
    abel
  have h3 : S * S * S = 0 := mul_mul_eq_zero_of_c0 S S S hc hc hc
  refine Matrix.inv_eq_left_inv ?_
  calc (1 + S + S * S) * freeProp G * G = (1 + S + S * S) * (1 - S) := by
        rw [Matrix.mul_assoc, hKG]
    _ = 1 - S * S * S := by noncomm_ring
    _ = 1 := by rw [h3, sub_zero]

/-- `DI2` (`inv_eq_freeProp_mul_neumann`). With `S = 1 − G K`: `G⁻¹ = K (1 + S + S²)`. -/
theorem inv_eq_freeProp_mul_neumann {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n (Jet2 ℂ)) (h : det (G.map Jet2.c0) ≠ 0) :
    G⁻¹ = freeProp G
      * (1 + (1 - G * freeProp G) + (1 - G * freeProp G) * (1 - G * freeProp G)) := by
  have hc := map_c0_one_sub_mul_freeProp G h
  generalize hS : 1 - G * freeProp G = S at hc ⊢
  have hGK : G * freeProp G = 1 - S := by
    rw [← hS]
    abel
  have h3 : S * S * S = 0 := mul_mul_eq_zero_of_c0 S S S hc hc hc
  refine Matrix.inv_eq_right_inv ?_
  calc G * (freeProp G * (1 + S + S * S)) = (1 - S) * (1 + S + S * S) := by
        rw [← Matrix.mul_assoc, hGK]
    _ = 1 - S * S * S := by noncomm_ring
    _ = 1 := by rw [h3, sub_zero]

/-- `DI2` (`map_c0_sandwich`). THE INTERTWINING DEFECT BETWEEN THE FREE PROPAGATORS AT ZERO
AMPLITUDE: `(K (G Q − c Q G') K')₀ = Q₀ G'₀⁻¹ − c₀ G₀⁻¹ Q₀`, the difference of the two orders
in which the map and a free propagator are applied. -/
theorem map_c0_sandwich {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (G : Matrix m m (Jet2 ℂ)) (G' : Matrix n n (Jet2 ℂ)) (Q : Matrix m n (Jet2 ℂ))
    (c : Jet2 ℂ) (h : det (G.map Jet2.c0) ≠ 0) (h' : det (G'.map Jet2.c0) ≠ 0) :
    (freeProp G * (G * Q - c • (Q * G')) * freeProp G').map Jet2.c0
      = Q.map Jet2.c0 * (G'.map Jet2.c0)⁻¹
        - c.c0 • ((G.map Jet2.c0)⁻¹ * Q.map Jet2.c0) := by
  have hu := isUnit_iff_ne_zero.mpr h
  have hu' := isUnit_iff_ne_zero.mpr h'
  have e1 : (G.map Jet2.c0)⁻¹ * (G.map Jet2.c0 * Q.map Jet2.c0) = Q.map Jet2.c0 :=
    Matrix.nonsing_inv_mul_cancel_left _ _ hu
  have e2 : (G.map Jet2.c0)⁻¹ * (Q.map Jet2.c0 * G'.map Jet2.c0) * (G'.map Jet2.c0)⁻¹
      = (G.map Jet2.c0)⁻¹ * Q.map Jet2.c0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu']
  rw [map_c0_mul, map_c0_mul, map_c0_freeProp, map_c0_freeProp, map_c0_sub, map_c0_mul,
    map_c0_smul, map_c0_mul, Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.mul_smul,
    Matrix.smul_mul, e2]

/-! ## DI3. Weighted bounds of sums and of a sandwich -/

section Weighted

variable {κ : ℕ → Type*} [∀ k, Fintype (κ k)]

/-- `DI3` (`jn_add_le`). The weighted bound of a matrix of jets is subadditive. -/
theorem jn_add_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) {i j : ℕ}
    (A B : Matrix (κ i) (κ j) (Jet2 ℂ)) :
    jn N t i j (A + B) ≤ jn N t i j A + jn N t i j B := by
  unfold jn
  rw [map_c0_add, map_c1_add, map_c2_add]
  have h0 := N.add_le i j (A.map Jet2.c0) (B.map Jet2.c0)
  have h1 := mul_le_mul_of_nonneg_left (N.add_le i j (A.map Jet2.c1) (B.map Jet2.c1)) ht
  have h2 := mul_le_mul_of_nonneg_left (N.add_le i j (A.map Jet2.c2) (B.map Jet2.c2))
    (sq_nonneg t)
  linarith

/-- `DI3` (`jn_assembly_le`). The weighted bound of `B₀ + U A + U F U' Y`. -/
theorem jn_assembly_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) {J : ℕ}
    (B0 U A : Matrix (κ J) (κ J) (Jet2 ℂ)) (F : Matrix (κ J) (κ (J + 1)) (Jet2 ℂ))
    (U' : Matrix (κ (J + 1)) (κ (J + 1)) (Jet2 ℂ)) (Y : Matrix (κ (J + 1)) (κ J) (Jet2 ℂ))
    {βb u u' α φ q : ℝ} (hB0 : jn N t J J B0 ≤ βb) (hU : jn N t J J U ≤ u)
    (hA : jn N t J J A ≤ α) (hF : jn N t J (J + 1) F ≤ φ)
    (hU' : jn N t (J + 1) (J + 1) U' ≤ u') (hY : jn N t (J + 1) J Y ≤ q) :
    jn N t J J (B0 + U * A + U * F * U' * Y) ≤ βb + u * α + u * φ * u' * q := by
  have n1 := jn_nonneg N ht U
  have hX1 : jn N t J J (U * A) ≤ u * α :=
    (jn_mul_le N ht U A).trans (mul_le_mul hU hA (jn_nonneg N ht A) (n1.trans hU))
  have hUF : jn N t J (J + 1) (U * F) ≤ u * φ :=
    (jn_mul_le N ht U F).trans (mul_le_mul hU hF (jn_nonneg N ht F) (n1.trans hU))
  have hUFU : jn N t J (J + 1) (U * F * U') ≤ u * φ * u' :=
    (jn_mul_le N ht (U * F) U').trans
      (mul_le_mul hUF hU' (jn_nonneg N ht U') ((jn_nonneg N ht (U * F)).trans hUF))
  have hX2 : jn N t J J (U * F * U' * Y) ≤ u * φ * u' * q :=
    (jn_mul_le N ht (U * F * U') Y).trans
      (mul_le_mul hUFU hY (jn_nonneg N ht Y) ((jn_nonneg N ht (U * F * U')).trans hUFU))
  have s1 := jn_add_le N ht (B0 + U * A) (U * F * U' * Y)
  have s2 := jn_add_le N ht B0 (U * A)
  linarith

end Weighted

section Tower

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
variable (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
  (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
  (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))

/-! ## DI4. The defect through the free propagators -/

/-- `DI4` (`stepDefect_eq_free`). THE ONE-STEP DEFECT OF ROOT 1517 THROUGH THE FREE PROPAGATORS
ON BOTH SIDES. With `K`, `K'` the propagators at zero amplitude of the levels `J`, `J + 1`,
`S = 1 − K G_J`, `S' = 1 − G_{J+1} K'`, and every jet `c`:
`D_J = b_J⁻¹ + (1 + S + S²) K (c Q Qd − 1)
        + (1 + S + S²) (K (G_J Q − c Q G_{J+1}) K') (1 + S' + S'²) Qd`. -/
theorem stepDefect_eq_free (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) (c : Jet2 ℂ) :
    stepDefect κ Q Qd b G J
      = constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))
        + (1 + (1 - freeProp (G J) * G J)
            + (1 - freeProp (G J) * G J) * (1 - freeProp (G J) * G J))
          * (freeProp (G J) * (c • (Q J * Qd J) - 1))
        + (1 + (1 - freeProp (G J) * G J)
            + (1 - freeProp (G J) * G J) * (1 - freeProp (G J) * G J))
          * (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1)))
          * (1 + (1 - G (J + 1) * freeProp (G (J + 1)))
            + (1 - G (J + 1) * freeProp (G (J + 1))) * (1 - G (J + 1) * freeProp (G (J + 1))))
          * Qd J := by
  have h := stepDefect_eq κ Q Qd b G hG J c
  have hU := inv_eq_neumann_mul_freeProp (G J) (det_ne_zero_of_posRe (hG J))
  have hU' := inv_eq_freeProp_mul_neumann (G (J + 1)) (det_ne_zero_of_posRe (hG (J + 1)))
  rw [h, hU, hU']
  generalize (1 + (1 - freeProp (G J) * G J)
    + (1 - freeProp (G J) * G J) * (1 - freeProp (G J) * G J)) = U
  generalize (1 + (1 - G (J + 1) * freeProp (G (J + 1)))
    + (1 - G (J + 1) * freeProp (G (J + 1))) * (1 - G (J + 1) * freeProp (G (J + 1)))) = U'
  generalize freeProp (G J) = K
  generalize freeProp (G (J + 1)) = K'
  have e1 : U * K * (1 - c • (Q J * Qd J)) = -(U * (K * (c • (Q J * Qd J) - 1))) := by
    rw [Matrix.mul_assoc, ← neg_sub (c • (Q J * Qd J)) 1, Matrix.mul_neg, Matrix.mul_neg]
  have e2 : U * K * (c • (Q J * G (J + 1)) - G J * Q J) * (K' * U') * Qd J
      = -(U * (K * (G J * Q J - c • (Q J * G (J + 1))) * K') * U' * Qd J) := by
    rw [← neg_sub (G J * Q J) (c • (Q J * G (J + 1)))]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  rw [e1, e2]
  abel

/-! ## DI5. The weighted bound of the defect -/

/-- `DI5` (`jn_neumann_le`). The weighted bound of `1 + S + S²`. -/
theorem jn_neumann_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t) {i : ℕ}
    (S : Matrix (κ i) (κ i) (Jet2 ℂ)) {ι θ : ℝ}
    (h1 : jn N t i i (1 : Matrix (κ i) (κ i) (Jet2 ℂ)) ≤ ι) (hθ : jn N t i i S ≤ θ) :
    jn N t i i (1 + S + S * S) ≤ ι + θ + θ ^ 2 := by
  have hS0 := jn_nonneg N ht S
  have h2 : jn N t i i (S * S) ≤ θ ^ 2 := by
    refine (jn_mul_le N ht S S).trans ?_
    rw [sq]
    exact mul_le_mul hθ hθ hS0 (hS0.trans hθ)
  have ha := jn_add_le N ht (1 + S) (S * S)
  have hb := jn_add_le N ht (1 : Matrix (κ i) (κ i) (Jet2 ℂ)) S
  linarith

/-- `DI5` (`jn_stepDefect_le`). THE WEIGHTED BOUND OF THE ONE-STEP DEFECT FROM FIVE BOUNDS
THROUGH THE FREE PROPAGATORS: of `1 − K G_J` (`θ`), of `1 − G_{J+1} K'` (`θ'`), of
`K (c Q Qd − 1)` (`α`), of `K (G_J Q − c Q G_{J+1}) K'` (`φ`) and of the map back (`q`). -/
theorem jn_stepDefect_le (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) (c : Jet2 ℂ) {βb ι ι' θ θ' α φ q : ℝ}
    (hb1 : jn N t J J
      (constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))) ≤ βb)
    (h1 : jn N t J J (1 : Matrix (κ J) (κ J) (Jet2 ℂ)) ≤ ι)
    (h1' : jn N t (J + 1) (J + 1) (1 : Matrix (κ (J + 1)) (κ (J + 1)) (Jet2 ℂ)) ≤ ι')
    (hθ : jn N t J J (1 - freeProp (G J) * G J) ≤ θ)
    (hθ' : jn N t (J + 1) (J + 1) (1 - G (J + 1) * freeProp (G (J + 1))) ≤ θ')
    (hα : jn N t J J (freeProp (G J) * (c • (Q J * Qd J) - 1)) ≤ α)
    (hφ : jn N t J (J + 1)
      (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1))) ≤ φ)
    (hq : jn N t (J + 1) J (Qd J) ≤ q) :
    jn N t J J (stepDefect κ Q Qd b G J)
      ≤ βb + (ι + θ + θ ^ 2) * α + (ι + θ + θ ^ 2) * φ * (ι' + θ' + θ' ^ 2) * q := by
  rw [stepDefect_eq_free κ Q Qd b G hG J c]
  exact jn_assembly_le N ht _ _ _ _ _ _ hb1 (jn_neumann_le κ N ht _ h1 hθ) hα hφ
    (jn_neumann_le κ N ht _ h1' hθ') hq

/-! ## DI6. The second-order coefficient at the top converges -/

/-- `DI6` (`tendsto_logDetJet2_top_of_free_bounds`). THE SECOND-ORDER COEFFICIENT AT THE TOP
CONVERGES when the product of the weighted bounds of the two maps of every level is at most
`r`, the weighted bounds of `1 − K G` and `1 − G K` and of the maps back are bounded, the
weighted bounds of `K (c Q Qd − 1)` and of `K (G_J Q − c Q G_{J+1}) K'` at the level `J` are
at most `α g^J` and `φ g^J`, `g ≥ 1` and `r g < 1`. -/
theorem tendsto_logDetJet2_top_of_free_bounds (N : LevelNorm κ) {t : ℝ} (ht : 0 < t)
    (hb : ∀ k, 0 < b k) (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (c : Jet2 ℂ) {r g βb ι θ θ' α φ q : ℝ}
    (hg : 1 ≤ g) (hrg : r * g < 1)
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hb1 : ∀ J, jn N t J J
      (constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))) ≤ βb)
    (h1 : ∀ J, jn N t J J (1 : Matrix (κ J) (κ J) (Jet2 ℂ)) ≤ ι)
    (hθ : ∀ J, jn N t J J (1 - freeProp (G J) * G J) ≤ θ)
    (hθ' : ∀ J, jn N t J J (1 - G J * freeProp (G J)) ≤ θ')
    (hα : ∀ J, jn N t J J (freeProp (G J) * (c • (Q J * Qd J) - 1)) ≤ α * g ^ J)
    (hφ : ∀ J, jn N t J (J + 1)
      (freeProp (G J) * (G J * Q J - c • (Q J * G (J + 1))) * freeProp (G (J + 1)))
        ≤ φ * g ^ J)
    (hq : ∀ J, jn N t (J + 1) J (Qd J) ≤ q) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) := by
  refine tendsto_logDetJet2_top_growing κ Q Qd b G N ht hb hQd hG hrg hr
    (B := βb + (ι + θ + θ ^ 2) * α + (ι + θ + θ ^ 2) * φ * (ι + θ' + θ' ^ 2) * q)
    (fun J ↦ ?_)
  have h := jn_stepDefect_le κ Q Qd b G N ht.le hG J c (hb1 J) (h1 J) (h1 (J + 1)) (hθ J)
    (hθ' (J + 1)) (hα J) (hφ J) (hq J)
  have hgJ : 1 ≤ g ^ J := one_le_pow₀ hg
  have hβ : 0 ≤ βb := (jn_nonneg N ht.le _).trans (hb1 J)
  have hm := mul_le_mul_of_nonneg_left hgJ hβ
  have e : (βb + (ι + θ + θ ^ 2) * α + (ι + θ + θ ^ 2) * φ * (ι + θ' + θ' ^ 2) * q) * g ^ J
      = βb * g ^ J + (ι + θ + θ ^ 2) * (α * g ^ J)
        + (ι + θ + θ ^ 2) * (φ * g ^ J) * (ι + θ' + θ' ^ 2) * q := by ring
  rw [e]
  linarith

end Tower

end Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
