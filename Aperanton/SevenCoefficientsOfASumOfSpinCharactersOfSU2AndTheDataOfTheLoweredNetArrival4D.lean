/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DerivativesOfTheSpinCharactersOfSU2AndTheConeOfTheirSumsWithCoefficientsNotNegative4D

/-!
# The seven coefficients of a sum of the spin characters of SU(2), and the data of the lowered
net arrival as functions of them

Namespace `Aperanton.SevenCoefficientsOfTheLoweredRule4D`.

A member of a family of bonds is a sum `a₀ + a₁ X + a₂ S₂ + … + a₆ S₆` of the polynomials of
the spins `0` to `3` with coefficients that are not negative. The step of the lowered net
arrival (`linkLow_le_open`, `linkLow_le_closed` of the module
`NetArrivalOfABondOfSU2LoweredByTheBondWithXAtItsLink4D`) asks of the member `Q` at the link of
the step: constants `s`, `μ`, `t`, `ρ`, `d₀`, a member `Q' − ρ` that goes on and a member `B`
of the branch, with statements of membership in the cone and three inequalities. Here all of
them are functions of the seven coefficients, and the statements hold for every vector that is
not negative and every `0 ≤ θ ≤ 1`.

* `Vec`, `Vec.Nonneg`, `Vec.Le`, `polyV`, `snn_polyV`: the vector and its polynomial, in the
  cone when the vector is not negative.
* `subV`, `smulV`, `constV`, `xmV`, `polyV_subV`, `polyV_smulV`, `polyV_constV`, `polyV_xmV`,
  `snn_polyV_sub`, `snn_smul_polyV_sub`, `Vec.Le.of_le_smulV`, `le_smulV_constV`: differences,
  multiples, constants and multiples of `X` on the coefficients; a vector that is larger
  coefficient by coefficient has the larger polynomial in the order of the cone.
* `dV`, `derivative_polyV`; `xV`, `X_mul_polyV`: the derivative, and the product with `X` of a
  vector with no term of the spin three, on the coefficients.
* THE DATA. `tV a = a₁ + a₃ + a₅` (the constant of `Q'`); `d0V a = 6 a₃ + 16 a₅` (the constant
  of `X Q''`); `muV θ a = min (θ a₁) (2 a₃ + 12 a₅)`; `rhoV θ a`: the largest `ρ` the step
  admits, `min ((d₀ − θ t)/4) ((1 − θ) t)` if `θ t ≤ d₀`, else the negative number
  `(d₀ − θ t)/(4 − θ)`; `nxV θ a`: the coefficients of `Q' − ρ`; `bkV θ a`: the member of the
  branch, `(4 a₄ + 10 a₆) + (2 a₃ + 12 a₅ − μ) X + (6 a₄ + 24 a₆ − a₂)⁺ S₂ + (12 a₅ − 2 a₃)⁺ S₃
  + (20 a₆ − 3 a₄)⁺ S₄`.
* THE STATEMENTS OF THE STEP, for a vector that is not negative: `snn_sub_const`
  (`Q − a₀`), `snn_low` (`θ (Q − a₀) − μ X`), `snn_up` (`Q − a₀ − μ X`), `snn_der` (`Q' − t`),
  `polyV_nxV` (the polynomial of `nxV` is `Q' − ρ`), `rhoV_le` (`ρ ≤ (1 − θ) t`),
  `four_rhoV_add_le` (`4 ρ + θ t ≤ d₀`), `four_sub_rhoV_add_le` (`(4 − θ) ρ + θ t ≤ d₀`),
  `four_rhoV_le` (`4 ρ ≤ d₀`), `snn_d0` (`X Q'' − (Q' − t) − d₀`), `snn_bkV`
  (`B − (Q'' − (X Q' − (Q − a₀)) − μ X)`).
* `tV_nonneg`, `d0V_nonneg`, `muV_nonneg`, `nonneg_nxV`, `nonneg_bkV`: the data and the two
  vectors of the step of a vector that is not negative are not negative.
* `flatV`, `polyV_of_flatV`, `muV_of_flatV`, `polyV_nxV_of_flatV`, `polyV_bkV_of_flatV`,
  `nxV_constV`, `bkV_constV`, `flatV_nxV_of_flatV`, `flatV_bkV_of_flatV`: a vector with
  `a₁ = … = a₆ = 0` is a constant, and both vectors of its step are flat with the polynomial
  `0`.
* `rhoV_of_le`, `rhoV_of_lt`, `nxV_eq`, `bkV_eq_constV`: the value of `ρ` in each of its two
  cases, the seven coefficients of the vector that goes on, and the member of the branch as the
  constant `4 a₄ + 10 a₆` under four inequalities.
* `topV`, `topV_nxV_lt`, `topV_bkV_lt`: THE RANK, one more than the index of the top
  coefficient that is not zero (`0` for the vector zero). Both vectors of the step of a vector
  that is not flat have a smaller rank: a sum over the steps and the branches of a family of
  vectors ends.

The members of the first rung: for the unit vector of `S₃`, `nxV` is `3 S₂ + θ` and `bkV` is
`2 X`; for `S₄`: `4 S₃ + 2 X` and `6 S₂ + 4`; for `S₅`: `5 S₄ + 3 S₂ + θ` and `12 S₃ + 12 X`.
For the weight cut at the spin three, `(1, c₁, …, c₆)`: `bkV` is the constant `4 c₄ + 10 c₆`
when `2 c₃ + 12 c₅ ≤ θ c₁`, `6 c₄ + 24 c₆ ≤ c₂`, `6 c₅ ≤ c₃` and `20 c₆ ≤ 3 c₄`.

The field it works towards: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the links other than the
source carry the weight cut at the spin three.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.SevenCoefficientsOfTheLoweredRule4D

open Aperanton Aperanton.ConeOfTheSpinCharacters4D

noncomputable section

/-! ## Section 1. The vector, its polynomial, and the operations on the coefficients -/

/-- Seven real coefficients: of the polynomials of the spins `0`, `1/2`, `1`, …, `3`. -/
@[ext]
structure Vec where
  /-- The coefficient of the constant. -/
  a0 : ℝ
  /-- The coefficient of `X`. -/
  a1 : ℝ
  /-- The coefficient of the polynomial of the spin one. -/
  a2 : ℝ
  /-- The coefficient of the polynomial of the spin three halves. -/
  a3 : ℝ
  /-- The coefficient of the polynomial of the spin two. -/
  a4 : ℝ
  /-- The coefficient of the polynomial of the spin five halves. -/
  a5 : ℝ
  /-- The coefficient of the polynomial of the spin three. -/
  a6 : ℝ

/-- All seven coefficients are not negative. -/
def Vec.Nonneg (a : Vec) : Prop :=
  0 ≤ a.a0 ∧ 0 ≤ a.a1 ∧ 0 ≤ a.a2 ∧ 0 ≤ a.a3 ∧ 0 ≤ a.a4 ∧ 0 ≤ a.a5 ∧ 0 ≤ a.a6

/-- Coefficient by coefficient at most. -/
def Vec.Le (a b : Vec) : Prop :=
  a.a0 ≤ b.a0 ∧ a.a1 ≤ b.a1 ∧ a.a2 ≤ b.a2 ∧ a.a3 ≤ b.a3 ∧ a.a4 ≤ b.a4 ∧ a.a5 ≤ b.a5 ∧
    a.a6 ≤ b.a6

/-- The polynomial of a vector: the sum of the polynomials of the spins with its
coefficients. -/
def polyV (a : Vec) : ℝ[X] :=
  C a.a0 + C a.a1 * X + C a.a2 * sP 2 + C a.a3 * sP 3 + C a.a4 * sP 4 + C a.a5 * sP 5 +
    C a.a6 * sP 6

theorem snn_polyV {a : Vec} (ha : a.Nonneg) : SNN (polyV a) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ha
  exact ((((((SNN.const_mem h0).add' (SNN.X_mem.smul h1)).add' (SNN.single h2 2)).add'
    (SNN.single h3 3)).add' (SNN.single h4 4)).add' (SNN.single h5 5)).add' (SNN.single h6 6)

/-- The difference of two vectors. -/
def subV (a b : Vec) : Vec :=
  ⟨a.a0 - b.a0, a.a1 - b.a1, a.a2 - b.a2, a.a3 - b.a3, a.a4 - b.a4, a.a5 - b.a5, a.a6 - b.a6⟩

/-- The multiple of a vector. -/
def smulV (r : ℝ) (a : Vec) : Vec :=
  ⟨r * a.a0, r * a.a1, r * a.a2, r * a.a3, r * a.a4, r * a.a5, r * a.a6⟩

/-- The vector of a constant. -/
def constV (r : ℝ) : Vec := ⟨r, 0, 0, 0, 0, 0, 0⟩

/-- The vector of a multiple of `X`. -/
def xmV (m : ℝ) : Vec := ⟨0, m, 0, 0, 0, 0, 0⟩

theorem polyV_subV (a b : Vec) : polyV a - polyV b = polyV (subV a b) := by
  simp only [polyV, subV, map_sub]
  ring

theorem polyV_smulV (r : ℝ) (a : Vec) : C r * polyV a = polyV (smulV r a) := by
  simp only [polyV, smulV, map_mul]
  ring

theorem polyV_constV (r : ℝ) : polyV (constV r) = C r := by
  simp only [polyV, constV, map_zero, zero_mul, add_zero]

theorem polyV_xmV (m : ℝ) : polyV (xmV m) = C m * X := by
  simp only [polyV, xmV, map_zero, zero_mul, add_zero, zero_add]

theorem nonneg_constV {r : ℝ} (hr : 0 ≤ r) : (constV r).Nonneg :=
  ⟨hr, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _⟩

/-- A vector that is larger coefficient by coefficient has the larger polynomial in the order
of the cone. -/
theorem snn_polyV_sub {a b : Vec} (h : a.Le b) : SNN (polyV b - polyV a) := by
  rw [polyV_subV]
  apply snn_polyV
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Vec.Nonneg, subV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A vector under `r` times another has its polynomial under `r` times the other's in the
order of the cone. -/
theorem snn_smul_polyV_sub {a b : Vec} {r : ℝ} (h : b.Le (smulV r a)) :
    SNN (C r * polyV a - polyV b) := by
  rw [polyV_smulV]
  exact snn_polyV_sub h

/-- A vector under `r` times a vector that is not negative is under `m` times it for
`r ≤ m`. -/
theorem Vec.Le.of_le_smulV {a w : Vec} {r m : ℝ} (h : a.Le (smulV r w)) (hw : w.Nonneg)
    (hrm : r ≤ m) : a.Le (smulV m w) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := hw
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right hrm w0),
    h1.trans (mul_le_mul_of_nonneg_right hrm w1), h2.trans (mul_le_mul_of_nonneg_right hrm w2),
    h3.trans (mul_le_mul_of_nonneg_right hrm w3), h4.trans (mul_le_mul_of_nonneg_right hrm w4),
    h5.trans (mul_le_mul_of_nonneg_right hrm w5), h6.trans (mul_le_mul_of_nonneg_right hrm w6)⟩

/-- A constant under `m` times the constant of a vector that is not negative is under `m`
times the vector. -/
theorem le_smulV_constV {w : Vec} {c m : ℝ} (hw : w.Nonneg) (hm : 0 ≤ m) (hc : c ≤ m * w.a0) :
    (constV c).Le (smulV m w) := by
  obtain ⟨-, w1, w2, w3, w4, w5, w6⟩ := hw
  exact ⟨hc, mul_nonneg hm w1, mul_nonneg hm w2, mul_nonneg hm w3, mul_nonneg hm w4,
    mul_nonneg hm w5, mul_nonneg hm w6⟩

/-! ## Section 2. The derivative and the product with `X` on the coefficients -/

theorem dS_two : dS 2 = 2 * X := by
  have h : dS 2 = C (((0 : ℕ) : ℝ) + 2) * sP 1 + dS 0 := dS_add_two 0
  have e : (((0 : ℕ) : ℝ) + 2) = 2 := by norm_num
  rw [h, e, dS_zero, add_zero, sP_one, Polynomial.C_ofNat]

theorem dS_three : dS 3 = 3 * sP 2 + 1 := by
  have h : dS 3 = C (((1 : ℕ) : ℝ) + 2) * sP 2 + dS 1 := dS_add_two 1
  have e : (((1 : ℕ) : ℝ) + 2) = 3 := by norm_num
  rw [h, e, dS_one, Polynomial.C_ofNat]

theorem dS_four : dS 4 = 4 * sP 3 + 2 * X := by
  have h : dS 4 = C (((2 : ℕ) : ℝ) + 2) * sP 3 + dS 2 := dS_add_two 2
  have e : (((2 : ℕ) : ℝ) + 2) = 4 := by norm_num
  rw [h, e, dS_two, Polynomial.C_ofNat]

theorem dS_five : dS 5 = 5 * sP 4 + (3 * sP 2 + 1) := by
  have h : dS 5 = C (((3 : ℕ) : ℝ) + 2) * sP 4 + dS 3 := dS_add_two 3
  have e : (((3 : ℕ) : ℝ) + 2) = 5 := by norm_num
  rw [h, e, dS_three, Polynomial.C_ofNat]

theorem dS_six : dS 6 = 6 * sP 5 + (4 * sP 3 + 2 * X) := by
  have h : dS 6 = C (((4 : ℕ) : ℝ) + 2) * sP 5 + dS 4 := dS_add_two 4
  have e : (((4 : ℕ) : ℝ) + 2) = 6 := by norm_num
  rw [h, e, dS_four, Polynomial.C_ofNat]

/-- The coefficients of the derivative. -/
def dV (a : Vec) : Vec :=
  ⟨a.a1 + a.a3 + a.a5, 2 * (a.a2 + a.a4 + a.a6), 3 * (a.a3 + a.a5), 4 * (a.a4 + a.a6),
    5 * a.a5, 6 * a.a6, 0⟩

theorem derivative_polyV (a : Vec) : derivative (polyV a) = polyV (dV a) := by
  simp only [polyV, derivative_add, derivative_C, derivative_C_mul, derivative_X,
    derivative_sP, dS_two, dS_three, dS_four, dS_five, dS_six]
  simp only [dV, map_add, map_mul, map_zero, Polynomial.C_ofNat]
  ring

/-- The coefficients of the product with `X`, the term of the spin seven halves left out. -/
def xV (a : Vec) : Vec :=
  ⟨a.a1, a.a0 + a.a2, a.a1 + a.a3, a.a2 + a.a4, a.a3 + a.a5, a.a4 + a.a6, a.a5⟩

theorem X_mul_polyV {a : Vec} (h6 : a.a6 = 0) : X * polyV a = polyV (xV a) := by
  have h1 : X * X = sP 2 + (1 : ℝ[X]) := by
    have h : X * sP 1 = sP 2 + sP 0 := X_mul_sP_succ 0
    rwa [sP_one, sP_zero] at h
  have h2 : X * sP 2 = sP 3 + X := by
    have h : X * sP 2 = sP 3 + sP 1 := X_mul_sP_succ 1
    rwa [sP_one] at h
  have h3 : X * sP 3 = sP 4 + sP 2 := X_mul_sP_succ 2
  have h4 : X * sP 4 = sP 5 + sP 3 := X_mul_sP_succ 3
  have h5 : X * sP 5 = sP 6 + sP 4 := X_mul_sP_succ 4
  simp only [polyV, xV, h6, map_add, map_zero, zero_mul, add_zero]
  linear_combination C a.a1 * h1 + C a.a2 * h2 + C a.a3 * h3 + C a.a4 * h4 + C a.a5 * h5

/-! ## Section 3. The data of the step -/

/-- The constant of the derivative. -/
def tV (a : Vec) : ℝ := a.a1 + a.a3 + a.a5

/-- The constant `d₀` of the step: the constant of `X Q''`. -/
def d0V (a : Vec) : ℝ := 6 * a.a3 + 16 * a.a5

/-- The coefficient `μ` of the lowering. -/
def muV (θ : ℝ) (a : Vec) : ℝ := min (θ * a.a1) (2 * a.a3 + 12 * a.a5)

/-- The constant `ρ` taken off the derivative: the largest the step admits. -/
def rhoV (θ : ℝ) (a : Vec) : ℝ :=
  if θ * tV a ≤ d0V a then min ((d0V a - θ * tV a) / 4) ((1 - θ) * tV a)
  else (d0V a - θ * tV a) / (4 - θ)

/-- The vector of the member that goes on: `Q' − ρ`. -/
def nxV (θ : ℝ) (a : Vec) : Vec := subV (dV a) (constV (rhoV θ a))

/-- The vector of the member of the branch. -/
def bkV (θ : ℝ) (a : Vec) : Vec :=
  ⟨4 * a.a4 + 10 * a.a6, 2 * a.a3 + 12 * a.a5 - muV θ a,
    max (6 * a.a4 + 24 * a.a6 - a.a2) 0, max (12 * a.a5 - 2 * a.a3) 0,
    max (20 * a.a6 - 3 * a.a4) 0, 0, 0⟩

theorem tV_nonneg {a : Vec} (ha : a.Nonneg) : 0 ≤ tV a := by
  obtain ⟨-, h1, -, h3, -, h5, -⟩ := ha
  unfold tV
  linarith

theorem d0V_nonneg {a : Vec} (ha : a.Nonneg) : 0 ≤ d0V a := by
  obtain ⟨-, -, -, h3, -, h5, -⟩ := ha
  unfold d0V
  linarith

theorem muV_nonneg {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (ha : a.Nonneg) : 0 ≤ muV θ a := by
  obtain ⟨-, h1, -, h3, -, h5, -⟩ := ha
  unfold muV
  exact le_min (mul_nonneg hθ0 h1) (by linarith)

theorem muV_le_mul (θ : ℝ) (a : Vec) : muV θ a ≤ θ * a.a1 := by
  unfold muV
  exact min_le_left _ _

theorem muV_le (θ : ℝ) (a : Vec) : muV θ a ≤ 2 * a.a3 + 12 * a.a5 := by
  unfold muV
  exact min_le_right _ _

theorem muV_le_a1 {θ : ℝ} {a : Vec} (hθ1 : θ ≤ 1) (ha : a.Nonneg) : muV θ a ≤ a.a1 := by
  have h := muV_le_mul θ a
  have h1 := mul_le_mul_of_nonneg_right hθ1 ha.2.1
  linarith

/-- `ρ ≤ (1 − θ) t`. -/
theorem rhoV_le {θ : ℝ} {a : Vec} (hθ1 : θ ≤ 1) (ha : a.Nonneg) :
    rhoV θ a ≤ (1 - θ) * tV a := by
  have ht := tV_nonneg ha
  unfold rhoV
  split_ifs with h
  · exact min_le_right _ _
  · have hx : d0V a - θ * tV a ≤ 0 := by linarith [not_le.mp h]
    have hD : 0 ≤ 4 - θ := by linarith
    have h1 : (d0V a - θ * tV a) / (4 - θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hD
    have h2 : 0 ≤ (1 - θ) * tV a := mul_nonneg (by linarith) ht
    linarith

theorem rhoV_le_tV {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : a.Nonneg) :
    rhoV θ a ≤ tV a := by
  have h := rhoV_le hθ1 ha
  have h2 := mul_nonneg hθ0 (tV_nonneg ha)
  linarith

/-- `4 ρ + θ t ≤ d₀`. -/
theorem four_rhoV_add_le {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    4 * rhoV θ a + θ * tV a ≤ d0V a := by
  unfold rhoV
  split_ifs with h
  · have h1 := min_le_left ((d0V a - θ * tV a) / 4) ((1 - θ) * tV a)
    linarith
  · have hx : d0V a - θ * tV a ≤ 0 := by linarith [not_le.mp h]
    have hD : 0 < 4 - θ := by linarith
    have key : (d0V a - θ * tV a) / (4 - θ) * (4 - θ) = d0V a - θ * tV a :=
      div_mul_cancel₀ _ hD.ne'
    have hρ : (d0V a - θ * tV a) / (4 - θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hD.le
    nlinarith [mul_nonneg hθ0 (neg_nonneg.mpr hρ)]

/-- `(4 − θ) ρ + θ t ≤ d₀`. -/
theorem four_sub_rhoV_add_le {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : a.Nonneg) :
    (4 - θ) * rhoV θ a + θ * tV a ≤ d0V a := by
  have ht := tV_nonneg ha
  unfold rhoV
  split_ifs with h
  · have h1 := min_le_left ((d0V a - θ * tV a) / 4) ((1 - θ) * tV a)
    have h2 : 0 ≤ min ((d0V a - θ * tV a) / 4) ((1 - θ) * tV a) :=
      le_min (by linarith) (mul_nonneg (by linarith) ht)
    nlinarith [mul_nonneg hθ0 h2]
  · have hD : 0 < 4 - θ := by linarith
    have key : (d0V a - θ * tV a) / (4 - θ) * (4 - θ) = d0V a - θ * tV a :=
      div_mul_cancel₀ _ hD.ne'
    linarith

/-- `4 ρ ≤ d₀`: the inequality of the step that closes. -/
theorem four_rhoV_le {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : a.Nonneg) :
    4 * rhoV θ a ≤ d0V a := by
  have h := four_rhoV_add_le (a := a) hθ0 hθ1
  have h2 := mul_nonneg hθ0 (tV_nonneg ha)
  linarith

/-! ## Section 4. The statements of the step in the cone -/

/-- `Q − a₀` is in the cone. -/
theorem snn_sub_const {a : Vec} (ha : a.Nonneg) : SNN (polyV a - C a.a0) := by
  rw [← polyV_constV a.a0, polyV_subV]
  apply snn_polyV
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, subV, constV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `θ (Q − a₀) − μ X` is in the cone. -/
theorem snn_low {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (ha : a.Nonneg) :
    SNN (C θ * (polyV a - C a.a0) - C (muV θ a) * X) := by
  rw [← polyV_constV a.a0, ← polyV_xmV (muV θ a)]
  simp only [polyV_subV, polyV_smulV]
  apply snn_polyV
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  have hm := muV_le_mul θ a
  have p2 := mul_nonneg hθ0 h2
  have p3 := mul_nonneg hθ0 h3
  have p4 := mul_nonneg hθ0 h4
  have p5 := mul_nonneg hθ0 h5
  have p6 := mul_nonneg hθ0 h6
  simp only [Vec.Nonneg, subV, smulV, constV, xmV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `Q − a₀ − μ X` is in the cone. -/
theorem snn_up {θ : ℝ} {a : Vec} (hθ1 : θ ≤ 1) (ha : a.Nonneg) :
    SNN (polyV a - C a.a0 - C (muV θ a) * X) := by
  rw [← polyV_constV a.a0, ← polyV_xmV (muV θ a)]
  simp only [polyV_subV]
  apply snn_polyV
  have hm := muV_le_a1 hθ1 ha
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, subV, constV, xmV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `Q' − t` is in the cone. -/
theorem snn_der {a : Vec} (ha : a.Nonneg) : SNN (derivative (polyV a) - C (tV a)) := by
  rw [derivative_polyV, ← polyV_constV (tV a), polyV_subV]
  apply snn_polyV
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, subV, dV, constV, tV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The polynomial of the vector that goes on is `Q' − ρ`. -/
theorem polyV_nxV (θ : ℝ) (a : Vec) :
    polyV (nxV θ a) = derivative (polyV a) - C (rhoV θ a) := by
  unfold nxV
  rw [derivative_polyV, ← polyV_constV (rhoV θ a), polyV_subV]

/-- `X Q'' − (Q' − t) − d₀` is in the cone. -/
theorem snn_d0 {a : Vec} (ha : a.Nonneg) :
    SNN (X * derivative (derivative (polyV a)) - (derivative (polyV a) - C (tV a)) -
      C (d0V a)) := by
  rw [derivative_polyV, derivative_polyV, X_mul_polyV (a := dV (dV a)) rfl,
    ← polyV_constV (tV a), ← polyV_constV (d0V a)]
  simp only [polyV_subV]
  apply snn_polyV
  obtain ⟨-, -, -, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, subV, xV, dV, constV, tV, d0V]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The member of the branch is above `Q'' − (X Q' − (Q − a₀)) − μ X` in the order of the
cone. -/
theorem snn_bkV (θ : ℝ) {a : Vec} (ha : a.Nonneg) :
    SNN (polyV (bkV θ a) - (derivative (derivative (polyV a)) -
      (X * derivative (polyV a) - (polyV a - C a.a0)) - C (muV θ a) * X)) := by
  rw [derivative_polyV, derivative_polyV, X_mul_polyV (a := dV a) rfl, ← polyV_constV a.a0,
    ← polyV_xmV (muV θ a)]
  simp only [polyV_subV]
  apply snn_polyV
  obtain ⟨-, -, -, -, -, h5, h6⟩ := ha
  have m2 := le_max_left (6 * a.a4 + 24 * a.a6 - a.a2) 0
  have m3 := le_max_left (12 * a.a5 - 2 * a.a3) 0
  have m4 := le_max_left (20 * a.a6 - 3 * a.a4) 0
  simp only [Vec.Nonneg, subV, bkV, xV, dV, constV, xmV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem nonneg_nxV {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : a.Nonneg) :
    (nxV θ a).Nonneg := by
  have hρ := rhoV_le_tV hθ0 hθ1 ha
  unfold tV at hρ
  obtain ⟨-, -, h2, h3, h4, h5, h6⟩ := ha
  simp only [Vec.Nonneg, nxV, subV, dV, constV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem nonneg_bkV (θ : ℝ) {a : Vec} (ha : a.Nonneg) : (bkV θ a).Nonneg := by
  obtain ⟨-, -, -, -, h4, -, h6⟩ := ha
  have hm := muV_le θ a
  have m2 := le_max_right (6 * a.a4 + 24 * a.a6 - a.a2) 0
  have m3 := le_max_right (12 * a.a5 - 2 * a.a3) 0
  have m4 := le_max_right (20 * a.a6 - 3 * a.a4) 0
  simp only [Vec.Nonneg, bkV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Section 5. The flat vectors -/

/-- A vector with no term but the constant. -/
def flatV (a : Vec) : Prop :=
  a.a1 = 0 ∧ a.a2 = 0 ∧ a.a3 = 0 ∧ a.a4 = 0 ∧ a.a5 = 0 ∧ a.a6 = 0

theorem flatV_constV (r : ℝ) : flatV (constV r) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem polyV_of_flatV {a : Vec} (h : flatV a) : polyV a = C a.a0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [polyV, h1, h2, h3, h4, h5, h6, map_zero, zero_mul, add_zero]

theorem tV_of_flatV {a : Vec} (h : flatV a) : tV a = 0 := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  unfold tV
  rw [h1, h3, h5]
  norm_num

theorem d0V_of_flatV {a : Vec} (h : flatV a) : d0V a = 0 := by
  obtain ⟨-, -, h3, -, h5, -⟩ := h
  unfold d0V
  rw [h3, h5]
  norm_num

theorem muV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : muV θ a = 0 := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  unfold muV
  rw [h1, h3, h5]
  norm_num

theorem rhoV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : rhoV θ a = 0 := by
  unfold rhoV
  rw [tV_of_flatV h, d0V_of_flatV h, ite_eq_left (by norm_num)]
  norm_num

theorem polyV_nxV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : polyV (nxV θ a) = 0 := by
  rw [polyV_nxV, polyV_of_flatV h, rhoV_of_flatV θ h, derivative_C, map_zero, sub_zero]

theorem bkV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : bkV θ a = constV 0 := by
  have hm := muV_of_flatV θ h
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h
  unfold bkV constV
  rw [hm, h2, h3, h4, h5, h6]
  norm_num

theorem polyV_bkV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : polyV (bkV θ a) = 0 := by
  rw [bkV_of_flatV θ h, polyV_constV, map_zero]

/-- The value of `ρ` when `θ t ≤ d₀` and the first member of the minimum is the smaller. -/
theorem rhoV_of_le {θ : ℝ} {a : Vec} (h1 : θ * tV a ≤ d0V a)
    (h2 : (d0V a - θ * tV a) / 4 ≤ (1 - θ) * tV a) :
    rhoV θ a = (d0V a - θ * tV a) / 4 := by
  unfold rhoV
  rw [ite_eq_left h1, min_eq_left h2]

/-- The value of `ρ` when `d₀ < θ t`: a negative number. -/
theorem rhoV_of_lt {θ : ℝ} {a : Vec} (h : d0V a < θ * tV a) :
    rhoV θ a = (d0V a - θ * tV a) / (4 - θ) := by
  unfold rhoV
  rw [ite_eq_right (not_le.mpr h)]

/-- The coefficients of the vector that goes on. -/
theorem nxV_eq (θ : ℝ) (a : Vec) :
    nxV θ a = ⟨tV a - rhoV θ a, 2 * (a.a2 + a.a4 + a.a6), 3 * (a.a3 + a.a5),
      4 * (a.a4 + a.a6), 5 * a.a5, 6 * a.a6, 0⟩ := by
  unfold nxV subV dV constV tV
  simp only [sub_zero]

theorem nxV_constV (θ c : ℝ) : nxV θ (constV c) = constV 0 := by
  rw [nxV_eq, rhoV_of_flatV θ (flatV_constV c), tV_of_flatV (flatV_constV c)]
  unfold constV
  norm_num

theorem bkV_constV (θ c : ℝ) : bkV θ (constV c) = constV 0 :=
  bkV_of_flatV θ (flatV_constV c)

/-- The member of the branch is the constant `4 a₄ + 10 a₆` under four inequalities. -/
theorem bkV_eq_constV {θ : ℝ} {a : Vec} (h1 : 2 * a.a3 + 12 * a.a5 ≤ θ * a.a1)
    (h2 : 6 * a.a4 + 24 * a.a6 ≤ a.a2) (h3 : 12 * a.a5 ≤ 2 * a.a3)
    (h4 : 20 * a.a6 ≤ 3 * a.a4) : bkV θ a = constV (4 * a.a4 + 10 * a.a6) := by
  have hm : muV θ a = 2 * a.a3 + 12 * a.a5 := by
    unfold muV
    exact min_eq_right h1
  unfold bkV constV
  rw [hm, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    sub_self]

/-! ## Section 6. The rank -/

/-- **The rank** of a vector: one more than the index of its top coefficient that is not zero,
and `0` for the vector zero. -/
def topV (a : Vec) : ℕ :=
  if a.a6 ≠ 0 then 7 else if a.a5 ≠ 0 then 6 else if a.a4 ≠ 0 then 5 else if a.a3 ≠ 0 then 4
  else if a.a2 ≠ 0 then 3 else if a.a1 ≠ 0 then 2 else if a.a0 ≠ 0 then 1 else 0

theorem topV_le {a : Vec} {j : ℕ} (h6 : a.a6 ≠ 0 → 6 < j) (h5 : a.a5 ≠ 0 → 5 < j)
    (h4 : a.a4 ≠ 0 → 4 < j) (h3 : a.a3 ≠ 0 → 3 < j) (h2 : a.a2 ≠ 0 → 2 < j)
    (h1 : a.a1 ≠ 0 → 1 < j) (h0 : a.a0 ≠ 0 → 0 < j) : topV a ≤ j := by
  unfold topV
  split_ifs with c6 c5 c4 c3 c2 c1 c0
  · exact h6 c6
  · exact h5 c5
  · exact h4 c4
  · exact h3 c3
  · exact h2 c2
  · exact h1 c1
  · exact h0 c0
  · exact Nat.zero_le j

theorem topV_le_six {a : Vec} (h6 : a.a6 = 0) : topV a ≤ 6 :=
  topV_le (fun h ↦ absurd h6 h) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

theorem topV_le_five {a : Vec} (h6 : a.a6 = 0) (h5 : a.a5 = 0) : topV a ≤ 5 :=
  topV_le (fun h ↦ absurd h6 h) (fun h ↦ absurd h5 h) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

theorem topV_le_four {a : Vec} (h6 : a.a6 = 0) (h5 : a.a5 = 0) (h4 : a.a4 = 0) :
    topV a ≤ 4 :=
  topV_le (fun h ↦ absurd h6 h) (fun h ↦ absurd h5 h) (fun h ↦ absurd h4 h)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

theorem topV_le_three {a : Vec} (h6 : a.a6 = 0) (h5 : a.a5 = 0) (h4 : a.a4 = 0)
    (h3 : a.a3 = 0) : topV a ≤ 3 :=
  topV_le (fun h ↦ absurd h6 h) (fun h ↦ absurd h5 h) (fun h ↦ absurd h4 h)
    (fun h ↦ absurd h3 h) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

theorem topV_le_two {a : Vec} (h6 : a.a6 = 0) (h5 : a.a5 = 0) (h4 : a.a4 = 0)
    (h3 : a.a3 = 0) (h2 : a.a2 = 0) : topV a ≤ 2 :=
  topV_le (fun h ↦ absurd h6 h) (fun h ↦ absurd h5 h) (fun h ↦ absurd h4 h)
    (fun h ↦ absurd h3 h) (fun h ↦ absurd h2 h) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

theorem topV_le_one {a : Vec} (h6 : a.a6 = 0) (h5 : a.a5 = 0) (h4 : a.a4 = 0)
    (h3 : a.a3 = 0) (h2 : a.a2 = 0) (h1 : a.a1 = 0) : topV a ≤ 1 :=
  topV_le (fun h ↦ absurd h6 h) (fun h ↦ absurd h5 h) (fun h ↦ absurd h4 h)
    (fun h ↦ absurd h3 h) (fun h ↦ absurd h2 h) (fun h ↦ absurd h1 h) (fun _ ↦ by norm_num)

theorem topV_le_zero {a : Vec} (h6 : a.a6 = 0) (h5 : a.a5 = 0) (h4 : a.a4 = 0)
    (h3 : a.a3 = 0) (h2 : a.a2 = 0) (h1 : a.a1 = 0) (h0 : a.a0 = 0) : topV a ≤ 0 :=
  topV_le (fun h ↦ absurd h6 h) (fun h ↦ absurd h5 h) (fun h ↦ absurd h4 h)
    (fun h ↦ absurd h3 h) (fun h ↦ absurd h2 h) (fun h ↦ absurd h1 h) (fun h ↦ absurd h0 h)

theorem seven_le_topV {a : Vec} (h : a.a6 ≠ 0) : 7 ≤ topV a :=
  le_of_eq (by unfold topV; rw [ite_eq_left h])

theorem six_le_topV {a : Vec} (h : a.a5 ≠ 0) : 6 ≤ topV a := by
  unfold topV
  rw [ite_eq_left h]
  split_ifs <;> omega

theorem five_le_topV {a : Vec} (h : a.a4 ≠ 0) : 5 ≤ topV a := by
  unfold topV
  rw [ite_eq_left h]
  split_ifs <;> omega

theorem four_le_topV {a : Vec} (h : a.a3 ≠ 0) : 4 ≤ topV a := by
  unfold topV
  rw [ite_eq_left h]
  split_ifs <;> omega

theorem three_le_topV {a : Vec} (h : a.a2 ≠ 0) : 3 ≤ topV a := by
  unfold topV
  rw [ite_eq_left h]
  split_ifs <;> omega

theorem two_le_topV {a : Vec} (h : a.a1 ≠ 0) : 2 ≤ topV a := by
  unfold topV
  rw [ite_eq_left h]
  split_ifs <;> omega

theorem nxV_a6 (θ : ℝ) (a : Vec) : (nxV θ a).a6 = 0 := by
  change (0 : ℝ) - 0 = 0
  norm_num

theorem nxV_a5 {θ : ℝ} {a : Vec} (c6 : a.a6 = 0) : (nxV θ a).a5 = 0 := by
  change 6 * a.a6 - 0 = 0
  rw [c6]
  norm_num

theorem nxV_a4 {θ : ℝ} {a : Vec} (c5 : a.a5 = 0) : (nxV θ a).a4 = 0 := by
  change 5 * a.a5 - 0 = 0
  rw [c5]
  norm_num

theorem nxV_a3 {θ : ℝ} {a : Vec} (c4 : a.a4 = 0) (c6 : a.a6 = 0) : (nxV θ a).a3 = 0 := by
  change 4 * (a.a4 + a.a6) - 0 = 0
  rw [c4, c6]
  norm_num

theorem nxV_a2 {θ : ℝ} {a : Vec} (c3 : a.a3 = 0) (c5 : a.a5 = 0) : (nxV θ a).a2 = 0 := by
  change 3 * (a.a3 + a.a5) - 0 = 0
  rw [c3, c5]
  norm_num

theorem nxV_a1 {θ : ℝ} {a : Vec} (c2 : a.a2 = 0) (c4 : a.a4 = 0) (c6 : a.a6 = 0) :
    (nxV θ a).a1 = 0 := by
  change 2 * (a.a2 + a.a4 + a.a6) - 0 = 0
  rw [c2, c4, c6]
  norm_num

/-- **The vector that goes on has a smaller rank**, for a vector that is not flat. -/
theorem topV_nxV_lt {θ : ℝ} {a : Vec} (hf : ¬ flatV a) : topV (nxV θ a) < topV a := by
  by_cases c6 : a.a6 = 0
  · by_cases c5 : a.a5 = 0
    · by_cases c4 : a.a4 = 0
      · by_cases c3 : a.a3 = 0
        · by_cases c2 : a.a2 = 0
          · have c1 : a.a1 ≠ 0 := fun c1 ↦ hf ⟨c1, c2, c3, c4, c5, c6⟩
            have hlo := two_le_topV c1
            have hhi : topV (nxV θ a) ≤ 1 :=
              topV_le_one (nxV_a6 θ a) (nxV_a5 c6) (nxV_a4 c5) (nxV_a3 c4 c6) (nxV_a2 c3 c5)
                (nxV_a1 c2 c4 c6)
            omega
          · have hlo := three_le_topV c2
            have hhi : topV (nxV θ a) ≤ 2 :=
              topV_le_two (nxV_a6 θ a) (nxV_a5 c6) (nxV_a4 c5) (nxV_a3 c4 c6) (nxV_a2 c3 c5)
            omega
        · have hlo := four_le_topV c3
          have hhi : topV (nxV θ a) ≤ 3 :=
            topV_le_three (nxV_a6 θ a) (nxV_a5 c6) (nxV_a4 c5) (nxV_a3 c4 c6)
          omega
      · have hlo := five_le_topV c4
        have hhi : topV (nxV θ a) ≤ 4 := topV_le_four (nxV_a6 θ a) (nxV_a5 c6) (nxV_a4 c5)
        omega
    · have hlo := six_le_topV c5
      have hhi : topV (nxV θ a) ≤ 5 := topV_le_five (nxV_a6 θ a) (nxV_a5 c6)
      omega
  · have hlo := seven_le_topV c6
    have hhi : topV (nxV θ a) ≤ 6 := topV_le_six (nxV_a6 θ a)
    omega

theorem bkV_a4 {θ : ℝ} {a : Vec} (h4 : 0 ≤ a.a4) (c6 : a.a6 = 0) : (bkV θ a).a4 = 0 := by
  change max (20 * a.a6 - 3 * a.a4) 0 = 0
  rw [c6]
  exact max_eq_right (by linarith)

theorem bkV_a3 {θ : ℝ} {a : Vec} (h3 : 0 ≤ a.a3) (c5 : a.a5 = 0) : (bkV θ a).a3 = 0 := by
  change max (12 * a.a5 - 2 * a.a3) 0 = 0
  rw [c5]
  exact max_eq_right (by linarith)

theorem bkV_a2 {θ : ℝ} {a : Vec} (h2 : 0 ≤ a.a2) (c4 : a.a4 = 0) (c6 : a.a6 = 0) :
    (bkV θ a).a2 = 0 := by
  change max (6 * a.a4 + 24 * a.a6 - a.a2) 0 = 0
  rw [c4, c6]
  exact max_eq_right (by linarith)

theorem bkV_a1 {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (h1 : 0 ≤ a.a1) (c3 : a.a3 = 0)
    (c5 : a.a5 = 0) : (bkV θ a).a1 = 0 := by
  have hm : muV θ a = 0 := by
    unfold muV
    rw [c3, c5, min_eq_right (by have := mul_nonneg hθ0 h1; linarith)]
    norm_num
  change 2 * a.a3 + 12 * a.a5 - muV θ a = 0
  rw [hm, c3, c5]
  norm_num

theorem bkV_a0 {θ : ℝ} {a : Vec} (c4 : a.a4 = 0) (c6 : a.a6 = 0) : (bkV θ a).a0 = 0 := by
  change 4 * a.a4 + 10 * a.a6 = 0
  rw [c4, c6]
  norm_num

/-- **The member of the branch has a smaller rank**, for a vector that is not negative and not
flat. -/
theorem topV_bkV_lt {θ : ℝ} {a : Vec} (hθ0 : 0 ≤ θ) (ha : a.Nonneg) (hf : ¬ flatV a) :
    topV (bkV θ a) < topV a := by
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := ha
  by_cases c6 : a.a6 = 0
  · by_cases c5 : a.a5 = 0
    · by_cases c4 : a.a4 = 0
      · by_cases c3 : a.a3 = 0
        · have hhi : topV (bkV θ a) ≤ 0 :=
            topV_le_zero (a := bkV θ a) rfl rfl (bkV_a4 h4 c6) (bkV_a3 h3 c5)
              (bkV_a2 h2 c4 c6) (bkV_a1 hθ0 h1 c3 c5) (bkV_a0 c4 c6)
          by_cases c2 : a.a2 = 0
          · have c1 : a.a1 ≠ 0 := fun c1 ↦ hf ⟨c1, c2, c3, c4, c5, c6⟩
            have hlo := two_le_topV c1
            omega
          · have hlo := three_le_topV c2
            omega
        · have hlo := four_le_topV c3
          have hhi : topV (bkV θ a) ≤ 2 :=
            topV_le_two (a := bkV θ a) rfl rfl (bkV_a4 h4 c6) (bkV_a3 h3 c5)
              (bkV_a2 h2 c4 c6)
          omega
      · have hlo := five_le_topV c4
        have hhi : topV (bkV θ a) ≤ 3 :=
          topV_le_three (a := bkV θ a) rfl rfl (bkV_a4 h4 c6) (bkV_a3 h3 c5)
        omega
    · have hlo := six_le_topV c5
      have hhi : topV (bkV θ a) ≤ 4 := topV_le_four (a := bkV θ a) rfl rfl (bkV_a4 h4 c6)
      omega
  · have hlo := seven_le_topV c6
    have hhi : topV (bkV θ a) ≤ 5 := topV_le_five (a := bkV θ a) rfl rfl
    omega

/-- The vector that goes on from a flat vector is flat. -/
theorem flatV_nxV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : flatV (nxV θ a) := by
  obtain ⟨-, c2, c3, c4, c5, c6⟩ := h
  exact ⟨nxV_a1 c2 c4 c6, nxV_a2 c3 c5, nxV_a3 c4 c6, nxV_a4 c5, nxV_a5 c6, nxV_a6 θ a⟩

/-- The member of the branch of a flat vector is flat. -/
theorem flatV_bkV_of_flatV (θ : ℝ) {a : Vec} (h : flatV a) : flatV (bkV θ a) := by
  rw [bkV_of_flatV θ h]
  exact flatV_constV 0

end

end Aperanton.SevenCoefficientsOfTheLoweredRule4D
