/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D

/-!
# The commutator of two moves of a Wilson field is paid in the energy norm

Namespace `Aperanton.TheCommutatorOfTwoMovesOfAWilsonFieldIsPaidInTheEnergyNorm4D`.

## What it binds

A field `U` of unitary `d × d` matrices on the links of a torus of four dimensions with any sides. A
move is a field `X` of skew-Hermitian matrices on the links; it carries `U` to `U exp(X)`.
`plaqBaseTransportedLinks U X p` are the values of the move at the four links of the plaquette `p`,
carried to its base point with their signs, `plaqCovCurlExact U X p` is their sum, the covariant
curl, and `plaqCommutatorBilin U X Z p` the sum of the commutators of the values of `X` with the
later values of `Z` round the plaquette (root 1332). The action is the sum over the plaquettes of
`d` minus the real part of the trace, half of the square of the distance of the plaquette from the
unit.

## What it holds

1. THE SECOND ORDER ALONG TWO MOVES (`secondOrder`, `hasDerivAt_secondOrder`,
   `secondOrder_combination`): `secondOrder U X X` is the second derivative of the action along `U
   exp(t X)` at `t = 0`, and along `s X + t Z` it is `s² secondOrder U X X + 2 s t secondOrder U X Z
   + t² secondOrder U Z Z`. So `secondOrder U X Z` is the mixed second derivative along the two
   moves.
2. THE PART WITH TWO CURLS (`inner_sub_half`, `abs_sum_curl_le`): at every plaquette it is the
   pairing of the curl of `X` with the curl of `Z` times the Hermitian part of the plaquette; its
   sum is at most the product of the square norms of the two curls.
3. THE COMMUTATOR TERM (`abs_para_le`, `abs_sum_para_le`): at a plaquette it is at most the distance
   of the plaquette from the unit times the sizes of the two moves at the four links; its sum is at
   most

       20 ‖F‖₂ ‖X‖₄ ‖Z‖₄ ,

   `‖F‖₂` the square norm of the distances of the plaquettes from the unit and `‖X‖₄` the norm of
   the fourth powers of a move over the links.
4. THE SUM (`abs_secondOrder_le`): `|secondOrder U X Z| ≤ ‖D X‖₂ ‖D Z‖₂ + 20 ‖F‖₂ ‖X‖₄ ‖Z‖₄`, at
   every field `U` and on every torus.

## From which hypotheses, and what supplies each

None on `U`, on the torus or on the moves, but for the derivative, where the move is skew-Hermitian.

## The names that this module holds

`half_smul_eq`; `inner_sub_half`; `frobNorm_mul_cosPart_le`; `frobNorm_sinPart_le`;
`frobNorm_comm_le`; `frobNorm_transported`; `around`; `around_nonneg`;
`frobNorm_commutatorBilin_le`; `abs_para_le`; `abs_curl_add_cos_le`; `secondOrder`;
`hasDerivAt_secondOrder`; `commutatorBilin_add`; `secondOrder_combination`; `fourth`;
`fourth_nonneg`; `sum_around_le`; `sum_around_pow_le`; `abs_sum_para_le`; `abs_sum_curl_le`;
`abs_secondOrder_le`.

## The domain of the statement

Every torus of four dimensions, every `d`, every field of unitary matrices, in particular every
field of SU(2) and of SU(3).

## The proof

The formula of the second derivative at one plaquette is that of root 1332. The two parts of it that
read the curls are put together: the adjoint of `P - 1` times `P - 1` is twice the unit less twice
the Hermitian part of the plaquette `P`. In the commutator term the skew-Hermitian part of a
plaquette is at most its distance from the unit, and the transport to the base point keeps the size
of a move. The sum over the plaquettes is bounded with the exponents 2, 4, 4, and a link lies in at
most six plaquettes.

## The constants at the values the hypotheses force

`20` stands for the fourth root of `384²`. AGAINST THE QUANTITY IT STANDS BESIDE: let the moves be
the lifts of two changes of a coarse field at a side `L`: of the size `1 / L` on `L⁴` links, their
curls of the size `1 / L²`. The first term is then of the order one. Read with the largest values,
the commutator term is `L⁴ · s · L⁻²`, `s` the largest plaquette. In the norms of this module it is
`‖F‖₂` times a number, and `‖F‖₂²` is twice the action of the field in the cell, which does not grow
with `L`. No power of the side stands in the bound.

## The row

The recursion for the closeness of two classical fields asks the second derivative of a density
along two lifts (step 1 (ii) of section 11.11 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`).
This module gives it for the finest density, Wilson's action, with the commutator of the two lifts.
-/

set_option autoImplicit false

namespace Aperanton.TheCommutatorOfTwoMovesOfAWilsonFieldIsPaidInTheEnergyNorm4D

noncomputable section

open scoped BigOperators Matrix
open Matrix Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticWholeField
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)

/-! ## Section 1. One plaquette -/

section One

variable {d : ℕ}

theorem half_smul_eq (A : Matrix (Fin d) (Fin d) ℂ) :
    ((1 / 2 : ℝ) : ℂ) • A = (1 / 2 : ℝ) • A := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- The two parts of the second order of a plaquette that read the curls are one pairing: the
    first against the second times the Hermitian part of the plaquette. -/
theorem inner_sub_half (P : Matrix.unitaryGroup (Fin d) ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A B + -(1 / 2 : ℝ) * frobInner (A * (P.1 - 1)ᴴ) (B * (P.1 - 1)ᴴ) =
      frobInner A (B * unitaryCosPart P.1) := by
  have hP : P.1ᴴ * P.1 = 1 := unitary_conjTranspose_mul_self P
  have h2 : unitaryCosPart P.1 + unitaryCosPart P.1 = P.1 + P.1ᴴ := by
    have h : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    unfold unitaryCosPart
    rw [← add_smul, h, one_smul]
  have h1 : (P.1 - 1)ᴴ * (P.1 - 1) = (1 : Matrix (Fin d) (Fin d) ℂ) + 1 -
      (unitaryCosPart P.1 + unitaryCosPart P.1) := by
    rw [h2, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  have h3 : frobInner (A * (P.1 - 1)ᴴ) (B * (P.1 - 1)ᴴ) =
      frobInner A (B * ((P.1 - 1)ᴴ * (P.1 - 1))) := by
    unfold frobInner
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h3, h1, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
    frobInner_sub_right, frobInner_add_right, frobInner_add_right]
  ring

theorem frobNorm_mul_cosPart_le (P : Matrix.unitaryGroup (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) : frobNorm (B * unitaryCosPart P.1) ≤ frobNorm B := by
  have h1 : frobNorm (B * P.1) = frobNorm B := frobNorm_unitary_mul_right B P
  have h2 : frobNorm (B * P.1ᴴ) = frobNorm B := frobNorm_unitary_mul_right B P⁻¹
  have h3 := frobNorm_add_le (B * P.1) (B * P.1ᴴ)
  unfold unitaryCosPart
  rw [half_smul_eq, Matrix.mul_smul, Matrix.mul_add, frobNorm_smul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- The skew-Hermitian part of a matrix is at most its distance from the unit. -/
theorem frobNorm_sinPart_le (P : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (unitarySinPart P) ≤ frobNorm (P - 1) := by
  have e : unitarySinPart P = (1 / 2 : ℝ) • ((P - 1) - (P - 1)ᴴ) := by
    unfold unitarySinPart
    rw [conjTranspose_sub, conjTranspose_one, sub_sub_sub_cancel_right, half_smul_eq]
  have h := frobNorm_sub_le (P - 1) (P - 1)ᴴ
  rw [frobNorm_conjTranspose] at h
  rw [e, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

theorem frobNorm_comm_le (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B - B * A) ≤ 2 * (frobNorm A * frobNorm B) := by
  have h1 := frobNorm_sub_le (A * B) (B * A)
  have h2 := frobNorm_mul_le A B
  have h3 := frobNorm_mul_le B A
  rw [mul_comm (frobNorm B)] at h3
  linarith

variable {N : Fin 4 → ℕ} (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N)
  (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ)

/-- A generator transported to the base point of a plaquette has the size it has at its link. -/
theorem frobNorm_transported (k : Fin 4) :
    frobNorm (plaqBaseTransportedLinks U X p k) = frobNorm (X (plaqLink p k)) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, h⟩⟩ := p
  fin_cases k
  · change frobNorm ((U (x, μ)).1 * X (x, μ) * (U (x, μ)).1ᴴ) = frobNorm (X (plaqLink _ 0))
    rw [frobNorm_conj_unitary_left, plaqLink_zero]
  · change frobNorm ((U (x, μ) * U (shiftSite4D x μ, ν)).1 * X (shiftSite4D x μ, ν) *
      (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ) = frobNorm (X (plaqLink _ 1))
    rw [frobNorm_conj_unitary_left, plaqLink_one]
  · change frobNorm (-((U (x, μ) * U (shiftSite4D x μ, ν)).1 * X (shiftSite4D x ν, μ) *
      (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ)) = frobNorm (X (plaqLink _ 2))
    rw [frobNorm_neg, frobNorm_conj_unitary_left, plaqLink_two]
  · change frobNorm (-((U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 *
      X (x, ν) * (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1ᴴ)) =
        frobNorm (X (plaqLink _ 3))
    rw [frobNorm_neg, frobNorm_conj_unitary_left, plaqLink_three]

/-- The sum of the sizes of a move at the four links of a plaquette. -/
def around (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) : ℝ :=
  ∑ a, frobNorm (X (plaqLink p a))

theorem around_nonneg : 0 ≤ around X p := sum_nonneg fun _ _ ↦ frobNorm_nonneg _

theorem frobNorm_commutatorBilin_le :
    frobNorm (plaqCommutatorBilin U X Z p) + frobNorm (plaqCommutatorBilin U Z X p) ≤
      2 * (around X p * around Z p) := by
  have h (A B : Link4D N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin 4) :
      frobNorm (plaqBaseTransportedLinks U A p i * plaqBaseTransportedLinks U B p j -
        plaqBaseTransportedLinks U B p j * plaqBaseTransportedLinks U A p i) ≤
          2 * (frobNorm (A (plaqLink p i)) * frobNorm (B (plaqLink p j))) := by
    have := frobNorm_comm_le (plaqBaseTransportedLinks U A p i) (plaqBaseTransportedLinks U B p j)
    rwa [frobNorm_transported, frobNorm_transported] at this
  have hs (A B : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
      frobNorm (plaqCommutatorBilin U A B p) ≤
        2 * (frobNorm (A (plaqLink p 0)) * frobNorm (B (plaqLink p 1))) +
        2 * (frobNorm (A (plaqLink p 0)) * frobNorm (B (plaqLink p 2))) +
        2 * (frobNorm (A (plaqLink p 0)) * frobNorm (B (plaqLink p 3))) +
        2 * (frobNorm (A (plaqLink p 1)) * frobNorm (B (plaqLink p 2))) +
        2 * (frobNorm (A (plaqLink p 1)) * frobNorm (B (plaqLink p 3))) +
        2 * (frobNorm (A (plaqLink p 2)) * frobNorm (B (plaqLink p 3))) := by
    unfold plaqCommutatorBilin
    dsimp only
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ (h A B 2 3))
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ (h A B 1 3))
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ (h A B 1 2))
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ (h A B 0 3))
    exact (frobNorm_add_le _ _).trans (add_le_add (h A B 0 1) (h A B 0 2))
  have h1 := hs X Z
  have h2 := hs Z X
  have q (a : Fin 4) : 0 ≤ frobNorm (X (plaqLink p a)) * frobNorm (Z (plaqLink p a)) :=
    mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  have q0 := q 0
  have q1 := q 1
  have q2 := q 2
  have q3 := q 3
  unfold around
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  linarith

/-- **THE COMMUTATOR TERM AT ONE PLAQUETTE** is at most the distance of the plaquette from the
    unit times the sizes of the two moves at its four links. No curl of a move stands in it. -/
theorem abs_para_le : |wilsonPlaqBilinPara U p X Z| ≤
    frobNorm ((plaquetteHolonomy4D U p).1 - 1) * (around X p * around Z p) := by
  set S := unitarySinPart (plaquetteHolonomy4D U p).1 with hS
  have h1 := abs_frobInner_le_frobNorm_mul (plaqCommutatorBilin U X Z p) S
  have h2 := abs_frobInner_le_frobNorm_mul (plaqCommutatorBilin U Z X p) S
  have h3 := frobNorm_commutatorBilin_le U p X Z
  have h4 : frobNorm S ≤ frobNorm ((plaquetteHolonomy4D U p).1 - 1) := frobNorm_sinPart_le _
  have h5 := mul_le_mul_of_nonneg_right h3 (frobNorm_nonneg S)
  have h6 := mul_le_mul_of_nonneg_right h4
    (mul_nonneg (around_nonneg p X) (around_nonneg p Z))
  have e : wilsonPlaqBilinPara U p X Z = 1 / 2 * (frobInner (plaqCommutatorBilin U X Z p) S +
    frobInner (plaqCommutatorBilin U Z X p) S) := rfl
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h7 := abs_add_le (frobInner (plaqCommutatorBilin U X Z p) S)
    (frobInner (plaqCommutatorBilin U Z X p) S)
  linarith

/-- The part that reads the curls, at one plaquette: at most the product of the two curls. -/
theorem abs_curl_add_cos_le :
    |wilsonPlaqBilinCurl U p X Z + wilsonPlaqBilinCos U p X Z| ≤
      frobNorm (plaqCovCurlExact U X p) * frobNorm (plaqCovCurlExact U Z p) := by
  have e : wilsonPlaqBilinCurl U p X Z + wilsonPlaqBilinCos U p X Z =
      frobInner (plaqCovCurlExact U X p)
        (plaqCovCurlExact U Z p * unitaryCosPart (plaquetteHolonomy4D U p).1) :=
    inner_sub_half (plaquetteHolonomy4D U p) _ _
  rw [e]
  exact (abs_frobInner_le_frobNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (frobNorm_mul_cosPart_le _ _) (frobNorm_nonneg _))

end One

/-! ## Section 2. The second order of the Wilson action along two moves -/

section All

variable {d : ℕ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The second order of the Wilson action at the field `U` along two moves `X`, `Z`: the curls of
    the two moves against each other through the plaquettes, and the pairing of every plaquette
    with the commutators of the two moves at its links. -/
def secondOrder (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ p, (wilsonPlaqBilinCurl U p X Z + wilsonPlaqBilinCos U p X Z + wilsonPlaqBilinPara U p X Z)

variable (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
  (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ)

/-- **`secondOrder U X X` IS THE SECOND DERIVATIVE** of the Wilson action, the sum of the numbers
    `d - Re tr` of the plaquettes, along `U exp(t X)` at `t = 0`. -/
theorem hasDerivAt_secondOrder (hX : ∀ e, (X e)ᴴ = -X e) :
    (∀ t, HasDerivAt (fun t ↦ ∑ p, wilsonPlaqDeficitCurve U X hX p t)
      (∑ p, wilsonPlaqDeficitDeriv1Curve U X p t) t) ∧
    HasDerivAt (fun t ↦ ∑ p, wilsonPlaqDeficitDeriv1Curve U X p t) (secondOrder U X X) 0 := by
  have h := fun p ↦ wilsonPlaqDeficit_hasDerivAt_first_and_second_exact U X hX p
  refine ⟨fun t ↦ HasDerivAt.fun_sum fun p _ ↦ (h p).1 t, ?_⟩
  have e : secondOrder U X X =
      ∑ p, (wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p + wilsonPlaqQuadPara U X p) := by
    refine sum_congr rfl fun p _ ↦ ?_
    unfold wilsonPlaqBilinCurl wilsonPlaqBilinCos wilsonPlaqBilinPara wilsonPlaqQuadCurl
      wilsonPlaqQuadCos wilsonPlaqQuadPara plaqCommutatorSumExact
    rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq]
    ring
  rw [e]
  exact HasDerivAt.fun_sum fun p _ ↦ (h p).2.2.1

omit [∀ (μ : Fin 4), NeZero (N μ)] in
theorem commutatorBilin_add (A B C : Link4D N → Matrix (Fin d) (Fin d) ℂ) (s t : ℝ)
    (p : Plaquette4D N) :
    plaqCommutatorBilin U (fun e ↦ s • A e + t • B e) C p =
        s • plaqCommutatorBilin U A C p + t • plaqCommutatorBilin U B C p ∧
      plaqCommutatorBilin U C (fun e ↦ s • A e + t • B e) p =
        s • plaqCommutatorBilin U C A p + t • plaqCommutatorBilin U C B p := by
  have h (k : Fin 4) : plaqBaseTransportedLinks U (fun e ↦ s • A e + t • B e) p k =
      s • plaqBaseTransportedLinks U A p k + t • plaqBaseTransportedLinks U B p k := by
    rw [plaqBaseTransportedLinks_add U (fun e ↦ s • A e) (fun e ↦ t • B e),
      plaqBaseTransportedLinks_smul, plaqBaseTransportedLinks_smul]
  constructor <;>
  · unfold plaqCommutatorBilin
    dsimp only
    simp only [h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub]
    abel

/-- **THE SECOND ORDER ALONG `s X + t Z`** is `s²` times that of `X`, `t²` times that of `Z` and
    `2 s t` times `secondOrder U X Z`: this number is the mixed second derivative of the action
    along the two moves. -/
theorem secondOrder_combination (s t : ℝ) :
    secondOrder U (fun e ↦ s • X e + t • Z e) (fun e ↦ s • X e + t • Z e) =
      s ^ 2 * secondOrder U X X + 2 * (s * t) * secondOrder U X Z +
        t ^ 2 * secondOrder U Z Z := by
  have hC (p : Plaquette4D N) : plaqCovCurlExact U (fun e ↦ s • X e + t • Z e) p =
      s • plaqCovCurlExact U X p + t • plaqCovCurlExact U Z p := by
    rw [plaqCovCurlExact_add U (fun e ↦ s • X e) (fun e ↦ t • Z e), plaqCovCurlExact_smul,
      plaqCovCurlExact_smul]
  unfold secondOrder
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold wilsonPlaqBilinCurl wilsonPlaqBilinCos wilsonPlaqBilinPara
  rw [hC, (commutatorBilin_add U X Z (fun e ↦ s • X e + t • Z e) s t p).1,
    (commutatorBilin_add U X Z X s t p).2, (commutatorBilin_add U X Z Z s t p).2]
  simp only [Matrix.add_mul, Matrix.smul_mul, frobInner_add_left, frobInner_add_right,
    frobInner_smul_left, frobInner_smul_right]
  rw [frobInner_symm (plaqCovCurlExact U Z p) (plaqCovCurlExact U X p),
    frobInner_symm (plaqCovCurlExact U Z p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)
      (plaqCovCurlExact U X p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)]
  ring

/-! ## Section 3. The two parts in the norms of the two moves -/

/-- The sum of the fourth powers of the sizes of a move at the links. -/
def fourth (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ e, frobNorm (X e) ^ 4

theorem fourth_nonneg : 0 ≤ fourth X :=
  sum_nonneg fun e _ ↦ pow_nonneg (frobNorm_nonneg (X e)) 4

/-- Every link lies in at most six plaquettes. -/
theorem sum_around_le (g : Link4D N → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ q : Plaquette4D N × Fin 4, g (plaqLink q.1 q.2) ≤ 6 * ∑ e, g e := by
  rw [← sum_fiberwise univ (fun q : Plaquette4D N × Fin 4 ↦ plaqLink q.1 q.2), mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  have hc : ((univ.filter fun q : Plaquette4D N × Fin 4 ↦ plaqLink q.1 q.2 = e).card : ℝ) ≤ 6 := by
    exact_mod_cast card_plaqLink_fibre_le e
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (hg e))
  exact (sum_congr rfl fun q hq ↦ congrArg g (mem_filter.mp hq).2).trans
    (by rw [sum_const, nsmul_eq_mul])

theorem sum_around_pow_le : ∑ p, around X p ^ 4 ≤ 384 * fourth X := by
  have h (p : Plaquette4D N) : around X p ^ 4 ≤ 64 * ∑ a, frobNorm (X (plaqLink p a)) ^ 4 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a ↦ frobNorm (X (plaqLink p a)))
    have h2 := sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun a ↦ frobNorm (X (plaqLink p a)) ^ 2)
    rw [card_univ, Fintype.card_fin] at h1 h2
    push_cast at h1 h2
    have h3 : 0 ≤ ∑ a, frobNorm (X (plaqLink p a)) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have h4 := pow_le_pow_left₀ (sq_nonneg (around X p)) h1 2
    have h5 : ∑ a, (frobNorm (X (plaqLink p a)) ^ 2) ^ 2 =
        ∑ a, frobNorm (X (plaqLink p a)) ^ 4 := sum_congr rfl fun a _ ↦ by ring
    rw [h5] at h2
    calc around X p ^ 4 = (around X p ^ 2) ^ 2 := by ring
      _ ≤ (4 * ∑ a, frobNorm (X (plaqLink p a)) ^ 2) ^ 2 := h4
      _ = 16 * (∑ a, frobNorm (X (plaqLink p a)) ^ 2) ^ 2 := by ring
      _ ≤ 16 * (4 * ∑ a, frobNorm (X (plaqLink p a)) ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  calc ∑ p, around X p ^ 4 ≤ ∑ p, 64 * ∑ a, frobNorm (X (plaqLink p a)) ^ 4 :=
        sum_le_sum fun p _ ↦ h p
    _ = 64 * ∑ q : Plaquette4D N × Fin 4, frobNorm (X (plaqLink q.1 q.2)) ^ 4 := by
        rw [← mul_sum, Fintype.sum_prod_type (fun q : Plaquette4D N × Fin 4 ↦
          frobNorm (X (plaqLink q.1 q.2)) ^ 4)]
    _ ≤ 64 * (6 * ∑ e, frobNorm (X e) ^ 4) := mul_le_mul_of_nonneg_left
        (sum_around_le (fun e ↦ frobNorm (X e) ^ 4) fun e ↦ pow_nonneg (frobNorm_nonneg _) 4)
        (by norm_num)
    _ = 384 * fourth X := by
        unfold fourth
        ring

/-- **THE COMMUTATOR OF TWO MOVES IS PAID IN THE ENERGY NORM.** For every field `U` of unitary
    matrices on every torus and every two moves: the pairing of the plaquettes with the
    commutators of the two moves is at most `20` times the square norm of the plaquettes times the
    fourth power norms of the moves. The number of links is not in the bound. -/
theorem abs_sum_para_le : |∑ p, wilsonPlaqBilinPara U p X Z| ≤
    20 * √(∑ p, frobNorm ((plaquetteHolonomy4D U p).1 - 1) ^ 2) *
      (√(√(fourth X)) * √(√(fourth Z))) := by
  set f : Plaquette4D N → ℝ := fun p ↦ frobNorm ((plaquetteHolonomy4D U p).1 - 1) with hf
  have hf0 (p : Plaquette4D N) : 0 ≤ f p := frobNorm_nonneg _
  have hF : 0 ≤ ∑ p, f p ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  set T : ℝ := ∑ p, f p * (around X p * around Z p) with hT
  have h1 : |∑ p, wilsonPlaqBilinPara U p X Z| ≤ T :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ abs_para_le U p X Z)
  have hT0 : 0 ≤ T := sum_nonneg fun p _ ↦
    mul_nonneg (hf0 p) (mul_nonneg (around_nonneg p X) (around_nonneg p Z))
  have h2 : T ^ 2 ≤ (∑ p, f p ^ 2) * ∑ p, (around X p * around Z p) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq univ f fun p ↦ around X p * around Z p
  have h3 : (∑ p, (around X p * around Z p) ^ 2) ^ 2 ≤ (384 * fourth X) * (384 * fourth Z) := by
    have h4 := sum_mul_sq_le_sq_mul_sq univ (fun p ↦ around X p ^ 2) fun p ↦ around Z p ^ 2
    calc (∑ p, (around X p * around Z p) ^ 2) ^ 2 =
          (∑ p, around X p ^ 2 * around Z p ^ 2) ^ 2 := by
          congr 1
          exact sum_congr rfl fun p _ ↦ by ring
      _ ≤ (∑ p, (around X p ^ 2) ^ 2) * ∑ p, (around Z p ^ 2) ^ 2 := h4
      _ = (∑ p, around X p ^ 4) * ∑ p, around Z p ^ 4 := by
          congr 1 <;> exact sum_congr rfl fun p _ ↦ by ring
      _ ≤ _ := mul_le_mul (sum_around_pow_le X) (sum_around_pow_le Z)
          (sum_nonneg fun p _ ↦ pow_nonneg (around_nonneg p Z) 4)
          (mul_nonneg (by norm_num) (fourth_nonneg X))
  have hq : 0 ≤ ∑ p, (around X p * around Z p) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have e (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ) : √(√(fourth Y)) ^ 4 = fourth Y := by
    calc √(√(fourth Y)) ^ 4 = (√(√(fourth Y)) ^ 2) ^ 2 := by ring
      _ = fourth Y := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (fourth_nonneg Y)]
  refine h1.trans ?_
  have h5 : T ^ 4 ≤ (20 * √(∑ p, f p ^ 2) * (√(√(fourth X)) * √(√(fourth Z)))) ^ 4 := by
    calc T ^ 4 = (T ^ 2) ^ 2 := by ring
      _ ≤ ((∑ p, f p ^ 2) * ∑ p, (around X p * around Z p) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg T) h2 2
      _ = (∑ p, f p ^ 2) ^ 2 * (∑ p, (around X p * around Z p) ^ 2) ^ 2 := by ring
      _ ≤ (∑ p, f p ^ 2) ^ 2 * ((384 * fourth X) * (384 * fourth Z)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 147456 * ((∑ p, f p ^ 2) ^ 2 * (fourth X * fourth Z)) := by ring
      _ ≤ 160000 * ((∑ p, f p ^ 2) ^ 2 * (fourth X * fourth Z)) :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg (sq_nonneg _) (mul_nonneg (fourth_nonneg X) (fourth_nonneg Z)))
      _ = 160000 * ((√(∑ p, f p ^ 2) ^ 2) ^ 2 * (√(√(fourth X)) ^ 4 * √(√(fourth Z)) ^ 4)) := by
          rw [e, e, Real.sq_sqrt hF]
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h5

/-- The part of the second order that reads the curls: at most the product of the square norms of
    the two covariant curls. -/
theorem abs_sum_curl_le : |∑ p, (wilsonPlaqBilinCurl U p X Z + wilsonPlaqBilinCos U p X Z)| ≤
    √(∑ p, frobNorm (plaqCovCurlExact U X p) ^ 2) *
      √(∑ p, frobNorm (plaqCovCurlExact U Z p) ^ 2) := by
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun p _ ↦ abs_curl_add_cos_le U p X Z).trans ?_)
  exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _

/-- **THE SECOND ORDER OF THE WILSON ACTION ALONG TWO MOVES IN THEIR ENERGY NORMS**: at every field
    `U` of unitary matrices, on every torus. The first term is the one with two curls. The second
    one is the pairing of the plaquettes with the commutators of the two moves; it holds no curl of
    a move and no power of the number of links. -/
theorem abs_secondOrder_le : |secondOrder U X Z| ≤
    √(∑ p, frobNorm (plaqCovCurlExact U X p) ^ 2) *
        √(∑ p, frobNorm (plaqCovCurlExact U Z p) ^ 2) +
      20 * √(∑ p, frobNorm ((plaquetteHolonomy4D U p).1 - 1) ^ 2) *
        (√(√(fourth X)) * √(√(fourth Z))) := by
  unfold secondOrder
  rw [sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_curl_le U X Z) (abs_sum_para_le U X Z))

end All

end

end Aperanton.TheCommutatorOfTwoMovesOfAWilsonFieldIsPaidInTheEnergyNorm4D
