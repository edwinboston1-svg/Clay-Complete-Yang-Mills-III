/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

/-!
# The bilinear curvature of SU(2) as the dot product of the Pauli readings of its two plaquettes

Namespace `Aperanton.BilinearCurvatureAsPauliReadings4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The bilinear curvature `curvBilinear χ A B = χ (A⁻¹ B) - χ (A B)` of the character `χ` of the
fundamental representation of SU(2) (root 383), the Pauli coordinates `coordinate i u` and the
readings `reading g i u` of an element in a frame `g` (root 1715, the letters of the chart chain
of roots 1715 to 1800), the pseudoscalar field `plaqDualPseudoscalarField` and the stress field
`plaqStressTensorField` of the lattice with their corner plaquettes `orientedCornerPlaq`.

## What it proves

* `curvBilinear_pair`: for the elements with the first columns `(a, b)` and `(c, d)`:
  `curvBilinear χ A B = 4 (Im b · Im d + Re b · Re d + Im a · Im c)`.
* `curvBilinear_eq_sum_coordinate`: THE BILINEAR CURVATURE IS THE DOT PRODUCT OF THE PAULI
  COORDINATES. `curvBilinear χ A B = ∑ i, coordinate i A * coordinate i B`, with no remainder.
* `curvBilinear_conj`, `curvBilinear_eq_sum_reading`: it does not change when both elements are
  conjugated by one element, so in EVERY frame `g`:
  `curvBilinear χ A B = ∑ i, reading g i A * reading g i B`.
* `curvBilinear_self`: `curvBilinear χ A A = 4 - (χ A)²`, the power of the readings of `A`.
* `sq_curvBilinear_le`, `sq_curvBilinear_le_defects`: `(curvBilinear χ A B)²` is at most
  `power g A * power g B`, and at most `16 (2 - χ A) (2 - χ B)`: the square of the bilinear
  curvature of two plaquettes is at most sixteen times the product of their two defects.
* `stress_offDiag_eq_readings`: for `μ ≠ ν` and any frames `g ε` at the sixteen corners,
  `plaqStressTensorField χ μ ν x U` is the sum over the corners `ε`, the axes `α` and the three
  colours `i` of `reading (g ε) i (W ε μ α) * reading (g ε) i (W ε ν α)`, over `64 χ 1`.
* `cornerDualDensity_eq_readings`, `pseudoscalar_eq_readings`: the pseudoscalar field is the sum
  over the corners and the colours of the three products of readings on the complementary planes
  `(01, 23)`, `(02, 13)`, `(03, 12)` with the signs `+, -, +`, over `96 χ 1`.

## The constant at the values its hypotheses force

`sq_curvBilinear_le_defects`: with `2 - χ` of a plaquette of the order `1 / β` under Wilson's
law, the bilinear curvature of two plaquettes at one corner is of the order `4 / β`; root 937
holds the bound `2 ((2 - χ A) + (2 - χ B))` of its absolute value, which is not smaller than
`4 √((2 - χ A) (2 - χ B))`.

## The controls

At `B = A` the first statement is `pauli_square` of root 1715. At `A = 1` every coordinate is
zero and so is the bilinear curvature. For the circle group the same identity has one colour:
`cos (θ - φ) - cos (θ + φ) = 2 sin θ sin φ`.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument `hfb`
of the end theorems (roots 1594, 2374, 2472): its conjuncts 41 and 42 ask positive floors of the
reflected two-point functions of the pseudoscalar field and of the stress component `(0, 1)`,
and its conjunct 43 asks states of plaquette words. The chart chain of roots 1715 to 1800 is
typed for the readings of ONE plaquette (the pair of two cube fields, root 2354). Here the two
fields that are bilinear in TWO plaquettes at one corner are written in the same readings, in any
frame, with no remainder: the first statement of the law of a word at the scale of the lattice.
-/

set_option autoImplicit false

namespace Aperanton.BilinearCurvatureAsPauliReadings4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs (su2OfPair su2OfPair_inv su2_eq_su2OfPair su2_col0_normSq_sum)
open Aperanton.SU2HotWitness (charPlaq_eq)
open Aperanton.GaugeCurvatureDualAndStress4D
  (curvBilinear orientedCornerPlaq cornerDualDensity plaqDualPseudoscalarField
    plaqStressTensorField)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
  (coordinate coordinate_pair pauli_square reading reading_eq power power_eq power_nonneg)

noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The character of a product by the first columns -/

/-- The upper left entry of the product of an element given by its first column and an
element. -/
theorem entry_mul (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) (X : G₂) :
    (su2OfPair a b h * X).1.1 0 0 = a * X.1.1 0 0 - star b * X.1.1 1 0 := by
  have e00 : ((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := rfl
  have e01 : ((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star b := rfl
  change (((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) * X.1.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, e00, e01]
  ring

/-- The character of the product of two elements given by their first columns. -/
theorem chi_pair_mul (a b c d : ℂ) (h : Complex.normSq a + Complex.normSq b = 1)
    (h' : Complex.normSq c + Complex.normSq d = 1) :
    χ (su2OfPair a b h * su2OfPair c d h') =
      2 * (a.re * c.re - a.im * c.im - (b.re * d.re + b.im * d.im)) := by
  have e00 : ((su2OfPair c d h').1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = c := rfl
  have e10 : ((su2OfPair c d h').1.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = d := rfl
  rw [charPlaq_eq, entry_mul, e00, e10, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ## Section 2. The bilinear curvature in the Pauli coordinates -/

/-- The bilinear curvature of two elements given by their first columns. -/
theorem curvBilinear_pair (a b c d : ℂ) (h : Complex.normSq a + Complex.normSq b = 1)
    (h' : Complex.normSq c + Complex.normSq d = 1) :
    curvBilinear χ (su2OfPair a b h) (su2OfPair c d h') =
      4 * (b.im * d.im + b.re * d.re + a.im * c.im) := by
  unfold curvBilinear
  rw [su2OfPair_inv, chi_pair_mul, chi_pair_mul, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- **The bilinear curvature is the dot product of the Pauli coordinates.** -/
theorem curvBilinear_eq_sum_coordinate (A B : G₂) :
    curvBilinear χ A B = ∑ i, coordinate i A * coordinate i B := by
  rw [su2_eq_su2OfPair A, su2_eq_su2OfPair B]
  let a := A.1.1 0 0
  let b := A.1.1 1 0
  let c := B.1.1 0 0
  let d := B.1.1 1 0
  have h : Complex.normSq a + Complex.normSq b = 1 := su2_col0_normSq_sum A
  have h' : Complex.normSq c + Complex.normSq d = 1 := su2_col0_normSq_sum B
  change curvBilinear χ (su2OfPair a b h) (su2OfPair c d h') =
    ∑ i, coordinate i (su2OfPair a b h) * coordinate i (su2OfPair c d h')
  obtain ⟨h₁, h₂, h₃⟩ := coordinate_pair a b h
  obtain ⟨k₁, k₂, k₃⟩ := coordinate_pair c d h'
  rw [curvBilinear_pair, Fin.sum_univ_three, h₁, h₂, h₃, k₁, k₂, k₃]
  ring

/-- The bilinear curvature does not change when both elements are conjugated by one element. -/
theorem curvBilinear_conj (g A B : G₂) :
    curvBilinear χ (g * A * g⁻¹) (g * B * g⁻¹) = curvBilinear χ A B := by
  unfold curvBilinear
  rw [show (g * A * g⁻¹)⁻¹ * (g * B * g⁻¹) = g * (A⁻¹ * B) * g⁻¹ by group,
    show g * A * g⁻¹ * (g * B * g⁻¹) = g * (A * B) * g⁻¹ by group,
    charPlaq_conj, charPlaq_conj]

/-- **The bilinear curvature is the dot product of the readings in every frame.** -/
theorem curvBilinear_eq_sum_reading (g A B : G₂) :
    curvBilinear χ A B = ∑ i, reading g i A * reading g i B := by
  simp_rw [reading_eq]
  rw [← curvBilinear_eq_sum_coordinate, curvBilinear_conj]

/-- The bilinear curvature of an element with itself is the power of its readings. -/
theorem curvBilinear_self (A : G₂) : curvBilinear χ A A = 4 - (χ A) ^ 2 := by
  rw [curvBilinear_eq_sum_coordinate, ← pauli_square]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (coordinate i A)).symm

/-- The square of the bilinear curvature is at most the product of the two powers. -/
theorem sq_curvBilinear_le (g A B : G₂) :
    curvBilinear χ A B ^ 2 ≤ power g A * power g B := by
  rw [curvBilinear_eq_sum_reading g]
  unfold power
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ reading g i A)
    (fun i ↦ reading g i B)

/-- The square of the character of SU(2) is at most four. -/
theorem chi_sq_le (u : G₂) : (χ u) ^ 2 ≤ 4 := by
  have h := power_nonneg (1 : G₂) u
  rw [power_eq] at h
  linarith

/-- **The square of the bilinear curvature of two elements is at most sixteen times the product
of their two defects.** -/
theorem sq_curvBilinear_le_defects (A B : G₂) :
    curvBilinear χ A B ^ 2 ≤ 16 * ((2 - χ A) * (2 - χ B)) := by
  have h := sq_curvBilinear_le 1 A B
  rw [power_eq, power_eq] at h
  have hA := chi_sq_le A
  have hB := chi_sq_le B
  have a1 : χ A ≤ 2 := by nlinarith [sq_nonneg (χ A - 2)]
  have b1 : χ B ≤ 2 := by nlinarith [sq_nonneg (χ B - 2)]
  have b2 : -2 ≤ χ B := by nlinarith [sq_nonneg (χ B + 2)]
  have e : (4 - (χ A) ^ 2) * (4 - (χ B) ^ 2) =
      (2 - χ A) * (2 - χ B) * ((2 + χ A) * (2 + χ B)) := by ring
  have h1 : (2 + χ A) * (2 + χ B) ≤ 4 * 4 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h2 : 0 ≤ (2 - χ A) * (2 - χ B) := mul_nonneg (by linarith) (by linarith)
  calc curvBilinear χ A B ^ 2 ≤ (4 - (χ A) ^ 2) * (4 - (χ B) ^ 2) := h
    _ = (2 - χ A) * (2 - χ B) * ((2 + χ A) * (2 + χ B)) := e
    _ ≤ (2 - χ A) * (2 - χ B) * (4 * 4) := mul_le_mul_of_nonneg_left h1 h2
    _ = 16 * ((2 - χ A) * (2 - χ B)) := by ring

/-! ## Section 3. The two bilinear fields of the lattice in the readings of their plaquettes -/

/-- **An off-diagonal component of the stress field of SU(2) in the readings of its corner
plaquettes**, in any frames at the sixteen corners. -/
theorem stress_offDiag_eq_readings {N : Fin 4 → ℕ} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (x : Site4D N) (U : Link4D N → G₂) (g : (Fin 4 → Bool) → G₂) :
    plaqStressTensorField χ μ ν x U =
      (∑ ε : Fin 4 → Bool, ∑ α : Fin 4, ∑ i : Fin 3,
        reading (g ε) i (orientedCornerPlaq U x ε μ α) *
          reading (g ε) i (orientedCornerPlaq U x ε ν α)) / (64 * χ 1) := by
  unfold plaqStressTensorField
  rw [ite_eq_right hμν]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  exact curvBilinear_eq_sum_reading (g ε) _ _

/-- The pseudoscalar density of one corner in the readings of its six corner plaquettes, in any
frame at the corner. -/
theorem cornerDualDensity_eq_readings {N : Fin 4 → ℕ} (U : Link4D N → G₂) (x : Site4D N)
    (ε : Fin 4 → Bool) (g : G₂) :
    cornerDualDensity χ U x ε =
      ∑ i : Fin 3,
        (reading g i (orientedCornerPlaq U x ε 0 1) *
            reading g i (orientedCornerPlaq U x ε 2 3) -
          reading g i (orientedCornerPlaq U x ε 0 2) *
            reading g i (orientedCornerPlaq U x ε 1 3) +
          reading g i (orientedCornerPlaq U x ε 0 3) *
            reading g i (orientedCornerPlaq U x ε 1 2)) := by
  unfold cornerDualDensity
  rw [curvBilinear_eq_sum_reading g (orientedCornerPlaq U x ε 0 1),
    curvBilinear_eq_sum_reading g (orientedCornerPlaq U x ε 0 2),
    curvBilinear_eq_sum_reading g (orientedCornerPlaq U x ε 0 3),
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **The pseudoscalar field of SU(2) in the readings of its corner plaquettes**, in any frames
at the sixteen corners. -/
theorem pseudoscalar_eq_readings {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G₂)
    (g : (Fin 4 → Bool) → G₂) :
    plaqDualPseudoscalarField χ x U =
      (∑ ε : Fin 4 → Bool, ∑ i : Fin 3,
        (reading (g ε) i (orientedCornerPlaq U x ε 0 1) *
            reading (g ε) i (orientedCornerPlaq U x ε 2 3) -
          reading (g ε) i (orientedCornerPlaq U x ε 0 2) *
            reading (g ε) i (orientedCornerPlaq U x ε 1 3) +
          reading (g ε) i (orientedCornerPlaq U x ε 0 3) *
            reading (g ε) i (orientedCornerPlaq U x ε 1 2))) / (96 * χ 1) := by
  unfold plaqDualPseudoscalarField
  congr 1
  exact Finset.sum_congr rfl fun ε _ ↦ cornerDualDensity_eq_readings U x ε (g ε)

end

end Aperanton.BilinearCurvatureAsPauliReadings4D
