/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovarianceOfTwoSquaresOfSU2ThatShareALinkOnTheWindowOfTheSecondRung4D
import Aperanton.Su2OneLinkSharpRow4D
import Aperanton.MeanOfALinkOfSU2OnTheSliceAtWilsonsWeightIsALevelTimesAMember4D

/-!
# The pairing of the mean of the word of three sides of a square of SU(2) with every member

Namespace `Aperanton.ThreeSidesOfASquareAgainstEveryMember4D`.

## What it binds
`someLinks`, `someE`, `someOuter`, `someRest`, `tupField`, `tupOf`, `word4`, `subst4`,
`su2_some_chain`, `listInt_some_weight`, `spatW_eq_some_form`, `someE_add`, `someE_sum`,
`abs_someE_le`, `continuous_someIntegrand`, `outerW_update_of_ne` of root 2011; `listInt`,
`condList`, `listInt_add`, `listInt_const_mul`, `listInt_mono`, `listInt_mul_of_free`,
`listInt_pos` of root 1997; `shiftPoly`, `pow_mul_taylor_eq` of root 2005; `level_second_le`,
`shiftPoly_upper_second`, `shiftPoly_lower_second` of root 2280; `spinChar`, `spinLevel` of
root 1989; `abs_exp_sub_taylor_le`, `abs_spinChar_le` of root 1999; `pr`, `qn`, `qn_pair`,
`exists_traceless_polar`, `exists_rho_eq`, `det_eq_qn` of root 482; `class_comm'` of root 1981;
`spatW` of `Aperanton.BondMoveDecimation4D`; `wilsonP` of `Aperanton.LayerBlockSplit4D`.

## The statement it supplies
Root 2297 holds, for SU(2) at Wilson's weight on the window of the second rung, that the mean
of the character of a square over three of its links, the other links given, is at most
`0.7539`: the pairing of the mean of the word of the three sides with the fourth side itself.
Here the fourth side is replaced in the character by ANY member `y`, the weight unchanged.
`su2_three_links_pairing_le_second`: for `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at
least three, every square `p`, every place `i0`, every list `is` of the three other places,
every field `V` and every member `y`, the mean over the links of `p` at the places of `is`, all
other links given, of `χ (hol (update U (plaqLinks3D p i0) y) p)` is at most `0.76`. This is the
pairing form of the statement that the mean of the word of the three sides has a size at most
`0.38`; the matrix of that mean is not defined in this module.

## What it proves
* `mul_le_of_abs_two`, `abs_mul_mul_le_sizes`, `mul_le_of_abs_three`, `abs_mul_le_of_nonneg_le`,
  `le_of_sq_le_sq_nonneg`, `cauchy_two_four`, `circle_bounds`, `circle_r_le`,
  `sum_sq_le_four_of_pairings`: products from sizes, the unit circle and two squares.
* `exists_rot`, `exists_split`, `chi_mul_of_rho_eq`, `chi_sq_add_chi_sq_le`,
  `exists_word4_pairing`: a rotation about a member of trace zero; the split of a member along
  the unit and a member of trace zero; the character of a product is linear in the matrix of its
  last factor; the pair of the characters along a member and its rotation lies in the disc of
  the radius two; the character of the word of a square as a pairing with one of its places.
* `hol_eq_word4_tupOf`, `hol_update_eq_word4`, `exists_holPairing`, `continuous_updPairing`,
  `someOuter_update`: the holonomy of a square as a function of one of its links.
* `listInt_congr_on`, `listInt_update_comm`, `listInt_exp_chord`: integrals over a list of
  links: functions that agree off the list, a new value at a link off the list, and the chord
  `exp a ≥ 1 + a` under the integral.
* `pairing_core`: the numeric core.
* `sidesWeight`, `sidesPair`, `continuous_sidesWeight`, `sidesPair_linear`, `sidesPair_self`,
  `condList_updPairing_eq`, `sidesPair_chord`, `su2_someE_pow_exp_of_levels`: the pairing of the
  three sides with a member: linear in the matrix of the member, a ratio for the mean, the
  chord at a second member, and the expansion of the integral of `χ^k exp (β χ)` from the
  integrals of the characters with the same levels at two fields.
* `su2_three_links_pairing_le_second`: the ceiling `0.76`.

## From which hypotheses
`48890/100000 ≤ β ≤ 48892/100000`; the sides of the slice are even and at least three; the list
`is` has three different places and the place `i0` is not in it.

## The constants at the values the hypotheses force
At `y` the fourth side itself the kernel holds `0.7539` (root 2297). A desk reading of the
exact series of the mean (`hand_20261210b/proofplan_1219/tb/inst3`, no kernel statement) has
the largest pairing `0.75364`, at the field where the staples are aligned and `y` is the fourth
side; the theorem has `0.76`. The proof rotates the fourth side by the angle with the cosine
`399/401` and the sine `40/401` toward `y`; the chord loses a term of the second order in that
angle, which the room between `0.7539` and `0.76` pays. The steps of the numeric core are
checked in exact arithmetic by `hand_20261210b/proofplan_1219/tb/tg/gen_core.cjs`; its least
margin is at `y` the fourth side.

## The controls
With `r = 0` and `c = 1` the core is the ceiling of the first moment against `0.76` times the
total. With `β = 0` in `listInt_exp_chord` both sides are the integral of `O`.

## The field it works towards
The hypothesis `hrest` of root 2405: the second rung of SU(2) in the first premise
`ColdSchedule` of the end theorem (root 1594). The walks of six links round two squares with a
common side have, with this ceiling on each half, a mean over their six links of the size at
most `2 * 0.38 ^ 2`; that statement on the two halves is not in this module.

## The domain of the theorems
Real numbers in the sections 1 and 5; SU(2) in the section 2; SU(2) on the slice in the
sections 3 and 4; SU(2) at Wilson's weight in the section 6, and on the window of the second
rung in the section 7.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.ThreeSidesOfASquareAgainstEveryMember4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SomeLinksOfASquare4D
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.LinkOfSU2OnTheSlice4D (class_comm')
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho qn qn_rho qn_pair qShape_rho qShape_one
  qShape_add qShape_smul qShape_sub_re sub_re_re exists_traceless_polar exists_rho_eq det_eq_qn)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Products from sizes, the circle and two squares -/

section Reals

/-- A product of two numbers from their sizes. -/
theorem mul_le_of_abs_two {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : x * y ≤ X * Y := by
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  calc x * y ≤ |x * y| := le_abs_self _
    _ = |x| * |y| := abs_mul x y
    _ ≤ X * Y := mul_le_mul hx hy (abs_nonneg y) hX

/-- The size of a product of three numbers from their sizes. -/
theorem abs_mul_mul_le_sizes {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x * y * z| ≤ X * Y * Z := by
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  have hY : 0 ≤ Y := (abs_nonneg y).trans hy
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg y) hX) hz (abs_nonneg z) (mul_nonneg hX hY)

/-- A product of three numbers from their sizes. -/
theorem mul_le_of_abs_three {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    x * y * z ≤ X * Y * Z :=
  (le_abs_self _).trans (abs_mul_mul_le_sizes hx hy hz)

/-- The size of a product whose first factor lies in `[0, U]`. -/
theorem abs_mul_le_of_nonneg_le {s t U T : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ U) (ht : |t| ≤ T) :
    |s * t| ≤ U * T := by
  rw [abs_mul, abs_of_nonneg hs0]
  exact mul_le_mul hs ht (abs_nonneg t) (hs0.trans hs)

/-- A number whose square is at most the square of a nonnegative number. -/
theorem le_of_sq_le_sq_nonneg {x K : ℝ} (h : x ^ 2 ≤ K ^ 2) (hK : 0 ≤ K) : x ≤ K := by
  by_contra hx
  rw [not_le] at hx
  nlinarith [mul_pos (sub_pos.mpr hx) (by linarith : (0 : ℝ) < x + K)]

/-- Cauchy and Schwarz for a pair in the disc of the radius two. -/
theorem cauchy_two_four (a b x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 4) :
    (a * x + b * y) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x),
    mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sub_nonneg.mpr h)]

/-- A coordinate of a point of the unit circle lies in `[-1, 1]`. -/
theorem circle_bounds {c r : ℝ} (h : c ^ 2 + r ^ 2 = 1) : -1 ≤ c ∧ c ≤ 1 := by
  constructor
  · by_contra hc
    rw [not_le] at hc
    nlinarith [sq_nonneg r,
      mul_pos (by linarith : (0 : ℝ) < -1 - c) (by linarith : (0 : ℝ) < 1 - c)]
  · by_contra hc
    rw [not_le] at hc
    nlinarith [sq_nonneg r, mul_pos (sub_pos.mpr hc) (by linarith : (0 : ℝ) < c + 1)]

/-- On the upper half of the unit circle the second coordinate is at most
`5 (1 - c) + 1/10`. -/
theorem circle_r_le {c r : ℝ} (hcr : c ^ 2 + r ^ 2 = 1) (hr : 0 ≤ r) :
    r ≤ 5 * (1 - c) + 1 / 10 := by
  have hc1 : c ≤ 1 := (circle_bounds hcr).2
  by_contra h
  rw [not_le] at h
  nlinarith [mul_pos (sub_pos.mpr h)
      (by linarith only [hr, hc1] : (0 : ℝ) < r + (5 * (1 - c) + 1 / 10)),
    sq_nonneg (1 - c - 1 / 52)]

/-- A pair whose pairing with every point of the unit circle is at most two lies in the disc
of the radius two. -/
theorem sum_sq_le_four_of_pairings {X Y : ℝ}
    (key : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → p * X + q * Y ≤ 2) : X ^ 2 + Y ^ 2 ≤ 4 := by
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 < X ^ 2 + Y ^ 2 := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (X ^ 2 + Y ^ 2) := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]
    exact Real.sqrt_pos.mpr hpos
  have hRR : R ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [hR]
    exact Real.sq_sqrt hpos.le
  have hRne : R ≠ 0 := hR0.ne'
  have hp : (X * R⁻¹) ^ 2 + (Y * R⁻¹) ^ 2 = 1 := by
    rw [show (X * R⁻¹) ^ 2 + (Y * R⁻¹) ^ 2 = (X ^ 2 + Y ^ 2) * R⁻¹ ^ 2 by ring, ← hRR,
      ← mul_pow, mul_inv_cancel₀ hRne, one_pow]
  have h2 := key _ _ hp
  have h3 : X * R⁻¹ * X + Y * R⁻¹ * Y = R := by
    rw [show X * R⁻¹ * X + Y * R⁻¹ * Y = (X ^ 2 + Y ^ 2) * R⁻¹ by ring, ← hRR, sq, mul_assoc,
      mul_inv_cancel₀ hRne, mul_one]
  rw [h3] at h2
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hR0.le]

end Reals

/-! ## Section 2. Rotations of SU(2) and the pairing of a member -/

section Members

/-- **A rotation about a member of trace zero.** For `a` of trace zero and `p² + q² = 1` there
is a member with the matrix `p + q a`. -/
theorem exists_rot {a : SU2Group} (ha : χ a = 0) {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    ∃ u : SU2Group, su2FundRep.ρ u =
      (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (q : ℂ) • su2FundRep.ρ a := by
  have hQ := qShape_add (qShape_smul qShape_one p) (qShape_smul (qShape_rho a) q)
  refine exists_rho_eq hQ ?_
  rw [det_eq_qn hQ, qn_pair ha p q, h, Complex.ofReal_one]

/-- **A member splits along the unit and a member of trace zero**: its matrix is `c + r a` with
`χ a = 0`, `0 ≤ r` and `c² + r² = 1`. -/
theorem exists_split (b : SU2Group) :
    ∃ (a : SU2Group) (c r : ℝ), χ a = 0 ∧ 0 ≤ r ∧ c ^ 2 + r ^ 2 = 1 ∧
      su2FundRep.ρ b =
        (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (r : ℂ) • su2FundRep.ρ a := by
  obtain ⟨r, a, hr, -, ha, hM⟩ :=
    exists_traceless_polar (qShape_sub_re (qShape_rho b)) (sub_re_re (su2FundRep.ρ b))
  have hb : su2FundRep.ρ b =
      (((su2FundRep.ρ b 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (r : ℂ) • su2FundRep.ρ a := by
    rw [← hM]
    abel
  refine ⟨a, (su2FundRep.ρ b 0 0).re, r, ha, hr, ?_, hb⟩
  have h1 := qn_pair ha (su2FundRep.ρ b 0 0).re r
  rw [← hb, qn_rho] at h1
  linarith

/-- **The character of a product is linear in the matrix of its last factor.** -/
theorem chi_mul_of_rho_eq {y y1 y2 : SU2Group} {a b : ℝ}
    (h : su2FundRep.ρ y = (a : ℂ) • su2FundRep.ρ y1 + (b : ℂ) • su2FundRep.ρ y2)
    (g : SU2Group) : χ (g * y) = a * χ (g * y1) + b * χ (g * y2) := by
  rw [← pr_rho g y, ← pr_rho g y1, ← pr_rho g y2]
  unfold pr
  rw [h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

/-- **The pair of the characters along a member and along its rotation by a member of trace
zero lies in the disc of the radius two.** -/
theorem chi_sq_add_chi_sq_le {a : SU2Group} (ha : χ a = 0) (g h : SU2Group) :
    χ (g * h) ^ 2 + χ (g * (a * h)) ^ 2 ≤ 4 := by
  refine sum_sq_le_four_of_pairings fun p q hpq ↦ ?_
  obtain ⟨u, hu⟩ := exists_rot ha hpq
  have h1 : su2FundRep.ρ (u * h) =
      (p : ℂ) • su2FundRep.ρ h + (q : ℂ) • su2FundRep.ρ (a * h) := by
    rw [su2FundRep.ρ_mul u h, hu, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, ← su2FundRep.ρ_mul a h]
  rw [← chi_mul_of_rho_eq h1 g]
  exact (le_abs_self _).trans (su2_abs_charPlaq_le_two _)

/-- **The character of the word of a square is the character of a member times the value at
one place.** -/
theorem exists_word4_pairing (x : Fin 4 → SU2Group) (i : Fin 4) :
    ∃ k : SU2Group, ∀ y : SU2Group, χ (word4 (Function.update x i y)) = χ (k * y) := by
  have key : ∀ u v : SU2Group, χ (u * v) = χ (v * u) :=
    class_comm' (s := χ) (charPlaq_conj SU2Group su2FundRep)
  have hinv : ∀ u : SU2Group, χ u⁻¹ = χ u := charPlaq_inv SU2Group su2FundRep
  have h0 : ∃ k : SU2Group, ∀ y : SU2Group, χ (word4 (Function.update x 0 y)) = χ (k * y) :=
    ⟨x 1 * (x 2)⁻¹ * (x 3)⁻¹, fun y ↦ by
      rw [word4_update0, one_mul]
      exact key _ _⟩
  have h1 : ∃ k : SU2Group, ∀ y : SU2Group, χ (word4 (Function.update x 1 y)) = χ (k * y) :=
    ⟨(x 2)⁻¹ * (x 3)⁻¹ * x 0, fun y ↦ by
      rw [word4_update1, key (x 0 * y) ((x 2)⁻¹ * (x 3)⁻¹), mul_assoc ((x 2)⁻¹ * (x 3)⁻¹)]⟩
  have h2 : ∃ k : SU2Group, ∀ y : SU2Group, χ (word4 (Function.update x 2 y)) = χ (k * y) :=
    ⟨(x 0 * x 1)⁻¹ * x 3, fun y ↦ by
      rw [word4_update2, ← hinv (x 0 * x 1 * y⁻¹ * (x 3)⁻¹),
        show (x 0 * x 1 * y⁻¹ * (x 3)⁻¹)⁻¹ = x 3 * y * (x 0 * x 1)⁻¹ by group,
        key (x 3 * y) (x 0 * x 1)⁻¹, mul_assoc (x 0 * x 1)⁻¹]⟩
  have h3 : ∃ k : SU2Group, ∀ y : SU2Group, χ (word4 (Function.update x 3 y)) = χ (k * y) :=
    ⟨(x 0 * x 1 * (x 2)⁻¹)⁻¹, fun y ↦ by
      rw [word4_update3, mul_one, ← hinv (x 0 * x 1 * (x 2)⁻¹ * y⁻¹),
        show (x 0 * x 1 * (x 2)⁻¹ * y⁻¹)⁻¹ = y * (x 0 * x 1 * (x 2)⁻¹)⁻¹ by group]
      exact key _ _⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Members

/-! ## Section 3. The holonomy of a square as a function of one of its links -/

section Holonomy

/-- The holonomy of a square is the word of the values of its four links. -/
theorem hol_eq_word4_tupOf {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (p : Plaquette3D M) (U : Link3D M → SU2Group) :
    plaquetteHolonomy3D U p = word4 (tupOf p U) := by
  have h := hol_tupField hM p U (tupOf p U)
  rwa [tupField_tupOf hM] at h

/-- The holonomy of a square with a new value at one of its links. -/
theorem hol_update_eq_word4 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (p : Plaquette3D M) (U : Link3D M → SU2Group) (i : Fin 4) (y : SU2Group) :
    plaquetteHolonomy3D (Function.update U (plaqLinks3D p i) y) p =
      word4 (Function.update (tupOf p U) i y) := by
  have h := hol_tupField hM p U (Function.update (tupOf p U) i y)
  rwa [← update_tupField hM, tupField_tupOf hM] at h

/-- **The character of a square with a new value at one of its links** is the character of a
member, which the other links fix, times the new value. -/
theorem exists_holPairing {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (p : Plaquette3D M) (U : Link3D M → SU2Group) (i : Fin 4) :
    ∃ k : SU2Group, ∀ y : SU2Group,
      χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i) y) p) = χ (k * y) := by
  obtain ⟨k, hk⟩ := exists_word4_pairing (tupOf p U) i
  exact ⟨k, fun y ↦ by rw [hol_update_eq_word4 hM, hk]⟩

/-- The character of a square with a new value at one link is continuous in the field. -/
theorem continuous_updPairing {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (p : Plaquette3D M)
    (e : Link3D M) (y : SU2Group) :
    Continuous fun U : Link3D M → SU2Group ↦
      χ (plaquetteHolonomy3D (Function.update U e y) p) := by
  have h1 : Continuous fun U : Link3D M → SU2Group ↦ Function.update U e y :=
    continuous_id.update e continuous_const
  exact (continuous_charPlaq SU2Group su2FundRep).comp
    ((continuous_plaquetteHolonomy3D SU2Group p).comp h1)

/-- The outer factors at a list of places do not see the link at a place off the list. -/
theorem someOuter_update {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM3 : ∀ a, 3 ≤ M a)
    (w : Plane4 → SU2Group → ℝ) (p : Plaquette3D M) (is : List (Fin 4)) {i0 : Fin 4}
    (hi0 : i0 ∉ is) (U : Link3D M → SU2Group) (g : SU2Group) :
    someOuter SU2Group w p is (Function.update U (plaqLinks3D p i0) g) =
      someOuter SU2Group w p is U := by
  unfold someOuter
  exact Finset.prod_congr rfl fun i hi ↦
    outerW_update_of_ne hM3 w p
      (fun h : i0 = i ↦ hi0 (by rw [h]; exact List.mem_toFinset.mp hi)) U g

end Holonomy

/-! ## Section 4. Integrals over a list of links -/

section Lists

/-- **Two functions that agree on the fields equal to `V` off the list** have the same
integral over the links of the list at `V`. -/
theorem listInt_congr_on {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (l : List (Link3D M))
    {F F' : (Link3D M → SU2Group) → ℝ} :
    ∀ V : Link3D M → SU2Group,
      (∀ U : Link3D M → SU2Group, (∀ e, e ∉ l → U e = V e) → F U = F' U) →
        listInt SU2Group l F V = listInt SU2Group l F' V := by
  induction l with
  | nil =>
      intro V h
      exact h V fun _ _ ↦ rfl
  | cons e l ih =>
      intro V h
      change ∫ x, listInt SU2Group l F (Function.update V e x) ∂(probHaar SU2Group) =
        ∫ x, listInt SU2Group l F' (Function.update V e x) ∂(probHaar SU2Group)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      refine ih (Function.update V e x) fun U hU ↦ h U fun e' he' ↦ ?_
      have hne : e' ≠ e := fun h' ↦ he' (List.mem_cons.mpr (Or.inl h'))
      rw [hU e' fun hm ↦ he' (List.mem_cons.mpr (Or.inr hm)), Function.update_of_ne hne]

/-- **A new value at a link off the list goes under the integral.** -/
theorem listInt_update_comm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (l : List (Link3D M))
    (F : (Link3D M → SU2Group) → ℝ) {e : Link3D M} (y : SU2Group) :
    e ∉ l → ∀ V : Link3D M → SU2Group,
      listInt SU2Group l F (Function.update V e y) =
        listInt SU2Group l (fun U ↦ F (Function.update U e y)) V := by
  induction l with
  | nil =>
      intro _ V
      rfl
  | cons e' l ih =>
      intro he V
      have hne : e ≠ e' := fun h ↦ he (List.mem_cons.mpr (Or.inl h))
      have he' : e ∉ l := fun h ↦ he (List.mem_cons.mpr (Or.inr h))
      change ∫ x, listInt SU2Group l F (Function.update (Function.update V e y) e' x)
          ∂(probHaar SU2Group) =
        ∫ x, listInt SU2Group l (fun U ↦ F (Function.update U e y)) (Function.update V e' x)
          ∂(probHaar SU2Group)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change listInt SU2Group l F (Function.update (Function.update V e y) e' x) =
        listInt SU2Group l (fun U ↦ F (Function.update U e y)) (Function.update V e' x)
      rw [Function.update_comm hne y x V]
      exact ih he' (Function.update V e' x)

/-- **The chord of the exponential under the integral.** For continuous `A`, `A'` and a
continuous nonnegative `O`: the integral of `exp (β A) O` plus `β` times the integral of
`(A' - A) exp (β A) O` is at most the integral of `exp (β A') O`. -/
theorem listInt_exp_chord {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (l : List (Link3D M))
    {A A' O : (Link3D M → SU2Group) → ℝ} (hA : Continuous A) (hA' : Continuous A')
    (hO : Continuous O) (hO0 : ∀ U, 0 ≤ O U) (β : ℝ) (V : Link3D M → SU2Group) :
    listInt SU2Group l (fun U ↦ Real.exp (β * A U) * O U) V +
        β * (listInt SU2Group l (fun U ↦ A' U * (Real.exp (β * A U) * O U)) V -
          listInt SU2Group l (fun U ↦ A U * (Real.exp (β * A U) * O U)) V) ≤
      listInt SU2Group l (fun U ↦ Real.exp (β * A' U) * O U) V := by
  have hw : Continuous fun U : Link3D M → SU2Group ↦ Real.exp (β * A U) * O U :=
    (Real.continuous_exp.comp (continuous_const.mul hA)).mul hO
  have hw' : Continuous fun U : Link3D M → SU2Group ↦ Real.exp (β * A' U) * O U :=
    (Real.continuous_exp.comp (continuous_const.mul hA')).mul hO
  have h1 : Continuous fun U : Link3D M → SU2Group ↦
      β * (A' U * (Real.exp (β * A U) * O U)) := continuous_const.mul (hA'.mul hw)
  have h2 : Continuous fun U : Link3D M → SU2Group ↦
      -β * (A U * (Real.exp (β * A U) * O U)) := continuous_const.mul (hA.mul hw)
  have h12 : Continuous fun U : Link3D M → SU2Group ↦
      β * (A' U * (Real.exp (β * A U) * O U)) + -β * (A U * (Real.exp (β * A U) * O U)) :=
    h1.add h2
  have hlin : listInt SU2Group l (fun U ↦ Real.exp (β * A U) * O U +
        (β * (A' U * (Real.exp (β * A U) * O U)) +
          -β * (A U * (Real.exp (β * A U) * O U)))) V =
      listInt SU2Group l (fun U ↦ Real.exp (β * A U) * O U) V +
        (β * listInt SU2Group l (fun U ↦ A' U * (Real.exp (β * A U) * O U)) V +
          -β * listInt SU2Group l (fun U ↦ A U * (Real.exp (β * A U) * O U)) V) := by
    rw [listInt_add SU2Group l hw h12 V, listInt_add SU2Group l h1 h2 V, listInt_const_mul,
      listInt_const_mul]
  have hpt : ∀ U : Link3D M → SU2Group, Real.exp (β * A U) * O U +
      (β * (A' U * (Real.exp (β * A U) * O U)) + -β * (A U * (Real.exp (β * A U) * O U))) ≤
      Real.exp (β * A' U) * O U := by
    intro U
    have he : Real.exp (β * A' U) = Real.exp (β * (A' U - A U)) * Real.exp (β * A U) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 := Real.add_one_le_exp (β * (A' U - A U))
    have h4 : 0 ≤ Real.exp (β * A U) * O U := mul_nonneg (Real.exp_pos _).le (hO0 U)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right h3 h4]
  have hmono : listInt SU2Group l (fun U ↦ Real.exp (β * A U) * O U +
        (β * (A' U * (Real.exp (β * A U) * O U)) +
          -β * (A U * (Real.exp (β * A U) * O U)))) V ≤
      listInt SU2Group l (fun U ↦ Real.exp (β * A' U) * O U) V :=
    listInt_mono SU2Group l (hw.add h12) hw' hpt V
  rw [hlin] at hmono
  linarith

end Lists

/-! ## Section 5. The numeric core -/

section Core

set_option maxHeartbeats 6400000 in
-- three tails and two last sums, each linear in some twenty hypotheses with long numerals
/-- **The numeric core on the window of the second rung.** With `c² + r² = 1`, `0 ≤ r`, the pair
`(X0, Y0)` in the disc of the radius two, the first two terms of the two expansions in the
levels `L1`, `L2` and the tails under their sizes: the combination of the first moment and of
the difference of the two totals that the chord gives is at most `152/2005 β` times the
total. -/
theorem pairing_core {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    {c r X0 Y0 L1 L2 : ℝ} (hcr : c ^ 2 + r ^ 2 = 1) (hr : 0 ≤ r) (hXY : X0 ^ 2 + Y0 ^ 2 ≤ 4)
    (hL1 : |L1| ≤ 17617 / 100000) (hL2 : |L2| ≤ 1310 / 100000)
    {t t' : ℕ → ℝ} (ht0 : t 0 = 1) (ht0' : t' 0 = 1)
    (ht1 : t 1 = L1 * X0) (ht1' : t' 1 = L1 * (399 / 401 * X0 + 40 / 401 * Y0))
    (ht2 : t 2 = L2 * (X0 ^ 2 - 1))
    (ht2' : t' 2 = L2 * ((399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - 1))
    (ht3 : |t 3| ≤ 1936721771 / 1000000000000) (ht4 : |t 4| ≤ 50150909 / 1000000000000)
    (ht5 : |t 5| ≤ 762671 / 1000000000000) (ht6 : |t 6| ≤ 7407 / 1000000000000)
    (ht7 : |t 7| ≤ 51 / 1000000000000) (ht8 : |t 8| ≤ 1 / 1000000000000)
    (ht9 : |t 9| ≤ 1 / 1000000000000)
    (ht3' : |t' 3| ≤ 1936721771 / 1000000000000) (ht4' : |t' 4| ≤ 50150909 / 1000000000000)
    (ht5' : |t' 5| ≤ 762671 / 1000000000000) (ht6' : |t' 6| ≤ 7407 / 1000000000000)
    (ht7' : |t' 7| ≤ 51 / 1000000000000) (ht8' : |t' 8| ≤ 1 / 1000000000000)
    (ht9' : |t' 9| ≤ 1 / 1000000000000)
    {e0 e0' e1 : ℝ} (he0 : |e0| ≤ 414622 / 10000000000)
    (he0' : |e0'| ≤ 414622 / 10000000000) (he1 : |e1| ≤ 2 * (414622 / 10000000000)) :
    β * (40 / 401 * c + 2 / 401 * r) *
          (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1) +
        r * ((∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0') -
          (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0)) ≤
      152 / 2005 * β * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  have h0 : (0 : ℝ) ≤ β := by linarith
  obtain ⟨-, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, -, -, -, -, -, -, -, -, -, -⟩ := shiftPoly_upper_second h0 hβ2
  obtain ⟨l00, l01, l02, l10, l11, l12, -, -, -⟩ := shiftPoly_lower_second hβ1
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  obtain ⟨hcm, hcp⟩ := circle_bounds hcr
  have hr1 : r ≤ 1 := (circle_bounds (c := r) (r := c) (by linarith)).2
  obtain ⟨he0a, he0b⟩ := abs_le.mp he0
  obtain ⟨he0a', he0b'⟩ := abs_le.mp he0'
  obtain ⟨he1a, he1b⟩ := abs_le.mp he1
  -- the tails of the three sums
  have q13 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 3) u13 ht3)
  have q14 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 4) u14 ht4)
  have q15 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 5) u15 ht5)
  have q16 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 6) u16 ht6)
  have q17 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 7) u17 ht7)
  have q18 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 8) u18 ht8)
  have q19 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 9) u19 ht9)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 9) u09 ht9)
  have p03 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 3) u03 ht3')
  have p04 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 4) u04 ht4')
  have p05 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 5) u05 ht5')
  have p06 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 6) u06 ht6')
  have p07 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 7) u07 ht7')
  have p08 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 8) u08 ht8')
  have p09 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 9) u09 ht9')
  obtain ⟨T1, hT1⟩ : ∃ T : ℝ, T = shiftPoly 8 1 3 β * t 3 + shiftPoly 8 1 4 β * t 4 +
      shiftPoly 8 1 5 β * t 5 + shiftPoly 8 1 6 β * t 6 + shiftPoly 8 1 7 β * t 7 +
      shiftPoly 8 1 8 β * t 8 + shiftPoly 8 1 9 β * t 9 + e1 := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T : ℝ, T = shiftPoly 8 0 3 β * t 3 + shiftPoly 8 0 4 β * t 4 +
      shiftPoly 8 0 5 β * t 5 + shiftPoly 8 0 6 β * t 6 + shiftPoly 8 0 7 β * t 7 +
      shiftPoly 8 0 8 β * t 8 + shiftPoly 8 0 9 β * t 9 + e0 := ⟨_, rfl⟩
  obtain ⟨T0', hT0'⟩ : ∃ T : ℝ, T = shiftPoly 8 0 3 β * t' 3 + shiftPoly 8 0 4 β * t' 4 +
      shiftPoly 8 0 5 β * t' 5 + shiftPoly 8 0 6 β * t' 6 + shiftPoly 8 0 7 β * t' 7 +
      shiftPoly 8 0 8 β * t' 8 + shiftPoly 8 0 9 β * t' 9 + e0' := ⟨_, rfl⟩
  have hT1b : |T1| ≤ 334401457 / 1000000000000 := by
    rw [hT1, abs_le]
    constructor <;> linarith only [q13.1, q13.2, q14.1, q14.2, q15.1, q15.2, q16.1, q16.2,
      q17.1, q17.2, q18.1, q18.2, q19.1, q19.2, he1a, he1b]
  have hT0b : |T0| ≤ 10143883 / 125000000000 := by
    rw [hT0, abs_le]
    constructor <;> linarith only [q03.1, q03.2, q04.1, q04.2, q05.1, q05.2, q06.1, q06.2,
      q07.1, q07.2, q08.1, q08.2, q09.1, q09.2, he0a, he0b]
  have hT0b' : |T0'| ≤ 10143883 / 125000000000 := by
    rw [hT0', abs_le]
    constructor <;> linarith only [p03.1, p03.2, p04.1, p04.2, p05.1, p05.2, p06.1, p06.2,
      p07.1, p07.2, p08.1, p08.2, p09.1, p09.2, he0a', he0b']
  have hN1 : ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 =
      shiftPoly 8 1 0 β + shiftPoly 8 1 1 β * t 1 + shiftPoly 8 1 2 β * t 2 + T1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
    rw [hT1]
    ring
  have hD : ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 =
      shiftPoly 8 0 0 β + shiftPoly 8 0 1 β * t 1 + shiftPoly 8 0 2 β * t 2 + T0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
    rw [hT0]
    ring
  have hD' : ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0' =
      shiftPoly 8 0 0 β + shiftPoly 8 0 1 β * t' 1 + shiftPoly 8 0 2 β * t' 2 + T0' := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0', mul_one]
    rw [hT0']
    ring
  rw [hN1, hD, hD', ht1, ht1', ht2, ht2']
  -- the products of the coupling with the first coefficients
  have hU1 : 2586453041 / 10000000000 ≤ β * shiftPoly 8 1 0 β :=
    (by norm_num : (2586453041 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (5290351896 / 10000000000)).trans
      (mul_le_mul hβ1 l10 (by norm_num) h0)
  have hU2 : β * shiftPoly 8 1 0 β ≤ 2586681197 / 10000000000 :=
    (mul_le_mul hβ2 u10 (hn 1 0) (by norm_num)).trans (by norm_num)
  have hV1 : 5497032441 / 10000000000 ≤ β * shiftPoly 8 0 0 β :=
    (by norm_num : (5497032441 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (11243674455 / 10000000000)).trans
      (mul_le_mul hβ1 l00 (by norm_num) h0)
  have hP1 : 244682963 / 400000000 ≤ β * shiftPoly 8 1 1 β :=
    (by norm_num : (244682963 / 400000000 : ℝ) ≤ 48890 / 100000 * (12511912610 / 10000000000)).trans
      (mul_le_mul hβ1 l11 (by norm_num) h0)
  have hP2 : β * shiftPoly 8 1 1 β ≤ 6117429771 / 10000000000 :=
    (mul_le_mul hβ2 u11 (hn 1 1) (by norm_num)).trans (by norm_num)
  have hE1 : 2586453041 / 10000000000 ≤ β * shiftPoly 8 0 1 β :=
    (by norm_num : (2586453041 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (5290351896 / 10000000000)).trans
      (mul_le_mul hβ1 l01 (by norm_num) h0)
  have hE2 : β * shiftPoly 8 0 1 β ≤ 2586681197 / 10000000000 :=
    (mul_le_mul hβ2 u01 (hn 0 1) (by norm_num)).trans (by norm_num)
  have hW1 : 1343157917 / 5000000000 ≤ β * shiftPoly 8 1 2 β :=
    (by norm_num : (1343157917 / 5000000000 : ℝ) ≤ 48890 / 100000 *
        (5494612057 / 10000000000)).trans
      (mul_le_mul hβ1 l12 (by norm_num) h0)
  have hW2 : β * shiftPoly 8 1 2 β ≤ 2686560719 / 10000000000 :=
    (mul_le_mul hβ2 u12 (hn 1 2) (by norm_num)).trans (by norm_num)
  have hZ1 : 620041633 / 10000000000 ≤ β * shiftPoly 8 0 2 β :=
    (by norm_num : (620041633 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (1268238155 / 10000000000)).trans
      (mul_le_mul hβ1 l02 (by norm_num) h0)
  have hZ2 : β * shiftPoly 8 0 2 β ≤ 310060363 / 5000000000 :=
    (mul_le_mul hβ2 u02 (hn 0 2) (by norm_num)).trans (by norm_num)
  have hca : |c| ≤ 1 := abs_le.mpr ⟨hcm, hcp⟩
  have hγ : |40 / 401 * c + 2 / 401 * r| ≤ 42 / 401 :=
    abs_le.mpr ⟨by linarith only [hcm, hr], by linarith only [hcp, hr1]⟩
  have hβa : |β| ≤ 48892 / 100000 := by
    rw [abs_of_nonneg h0]
    exact hβ2
  -- the constant terms
  have hG0 : β * (40 / 401 * c + 2 / 401 * r) * shiftPoly 8 1 0 β -
      152 / 2005 * β * shiftPoly 8 0 0 β ≤
      40 / 401 * (2586567119 / 10000000000 * c + 57039 / 5000000000) + 2 / 401 *
          (2586681197 / 10000000000 * r) - 152 / 2005 * (5497032441 / 10000000000) := by
    have h1 : (β * shiftPoly 8 1 0 β - 2586567119 / 10000000000) * c ≤ 57039 / 5000000000 * 1 :=
      mul_le_of_abs_two (abs_le.mpr ⟨by linarith only [hU1], by linarith only [hU2]⟩) hca
    have h2 : β * shiftPoly 8 1 0 β * r ≤ 2586681197 / 10000000000 * r :=
        mul_le_mul_of_nonneg_right hU2 hr
    linarith only [h1, h2, hV1]
  -- the tails
  have hG3 : β * (40 / 401 * c + 2 / 401 * r) * T1 + r * (T0' - T0) - 152 / 2005 * β * T0 ≤
      48892 / 100000 * (42 / 401) * (334401457 / 1000000000000) + r * (2 *
          (10143883 / 125000000000)) +
        152 / 2005 * (48892 / 100000 * (10143883 / 125000000000)) := by
    have h1 := mul_le_of_abs_three hβa hγ hT1b
    have h2 : r * (T0' - T0) ≤ r * (2 * (10143883 / 125000000000)) :=
      mul_le_mul_of_nonneg_left
        (by linarith only [(abs_le.mp hT0b').2, (abs_le.mp hT0b).1]) hr
    have h3 := mul_le_of_abs_two hβa (by rwa [abs_neg] : |-T0| ≤ 10143883 / 125000000000)
    linarith only [h1, h2, h3]
  -- the terms of the spin one
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = β * (40 / 401 * c + 2 / 401 * r) * shiftPoly 8 1 2 β -
      152 / 2005 * β * shiftPoly 8 0 2 β := ⟨_, rfl⟩
  have hX3 : |X0 ^ 2 - 1| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [sq_nonneg X0], by linarith only [sq_nonneg Y0, hXY]⟩
  have h2xy : 2 * (X0 * Y0) ≤ X0 ^ 2 + Y0 ^ 2 := by
    linarith only [sq_nonneg (X0 - Y0)]
  have h2xy' : -(X0 ^ 2 + Y0 ^ 2) ≤ 2 * (X0 * Y0) := by
    linarith only [sq_nonneg (X0 + Y0)]
  have hΔ : |(399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - X0 ^ 2| ≤ 44 / 100 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg X0, sq_nonneg Y0, h2xy, h2xy', hXY]
  have hs02a : |shiftPoly 8 0 2 β| ≤ 1268348044 / 10000000000 := by
    rw [abs_of_nonneg (hn 0 2)]
    exact u02
  have hra : |r| ≤ r := le_of_eq (abs_of_nonneg hr)
  have hG2 : L2 * (A2 * (X0 ^ 2 - 1) + r * shiftPoly 8 0 2 β *
      ((399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - X0 ^ 2)) ≤
      1310 / 100000 * |A2| * 3 +
        1310 / 100000 * (r * (1268348044 / 10000000000) * (44 / 100)) := by
    have h1 := mul_le_of_abs_three hL2 (le_refl |A2|) hX3
    have h2 := mul_le_of_abs_two hL2 (abs_mul_mul_le_sizes hra hs02a hΔ)
    linarith only [h1, h2]
  -- the terms of the spin one half
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = β * (40 / 401 * c + 2 / 401 * r) * shiftPoly 8 1 1 β -
      152 / 2005 * β * shiftPoly 8 0 1 β - 2 / 401 * r * shiftPoly 8 0 1 β := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 40 / 401 * r * shiftPoly 8 0 1 β := ⟨_, rfl⟩
  have hsq : (L1 * (a * X0 + b * Y0)) ^ 2 ≤ (17617 / 100000) ^ 2 * (4 * (a ^ 2 + b ^ 2)) := by
    rw [mul_pow]
    exact mul_le_mul (sq_le_sq' (abs_le.mp hL1).1 (abs_le.mp hL1).2)
      (cauchy_two_four a b X0 Y0 hXY) (sq_nonneg _) (sq_nonneg _)
  have hda : |a - (40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
      (2586567119 / 10000000000))| ≤ 659719 / 250000000000 + 412507669 / 1000000000000 * r := by
    have h1 : (β * shiftPoly 8 1 1 β - 6117251923 / 10000000000) * c ≤ 22231 / 1250000000 * 1 :=
      mul_le_of_abs_two (abs_le.mpr ⟨by linarith only [hP1], by linarith only [hP2]⟩) hca
    have h1' : (β * shiftPoly 8 1 1 β - 6117251923 / 10000000000) * -c ≤ 22231 / 1250000000 * 1 :=
      mul_le_of_abs_two (abs_le.mpr ⟨by linarith only [hP1], by linarith only [hP2]⟩)
        (by rwa [abs_neg] : |-c| ≤ 1)
    have h3 : 0 ≤ (β * shiftPoly 8 1 1 β - shiftPoly 8 0 1 β) * r :=
      mul_nonneg (by linarith only [hP1, u01]) hr
    have h3' : (β * shiftPoly 8 1 1 β - shiftPoly 8 0 1 β) * r ≤
        (6117429771 / 10000000000 - 5290351896 / 10000000000) * r :=
      mul_le_mul_of_nonneg_right (by linarith only [hP2, l01]) hr
    rw [ha, abs_le]
    constructor <;> linarith only [h1, h1', h3, h3', hE1, hE2, hr]
  have ha0 : |40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
      (2586567119 / 10000000000)| ≤ 201572143 / 2500000000 :=
    abs_le.mpr ⟨by linarith only [hcm, hcp], by linarith only [hcm, hcp]⟩
  have ha2 : a ^ 2 ≤ (40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
      (2586567119 / 10000000000)) ^ 2 +
      2 * (201572143 / 2500000000 * (659719 / 250000000000 + 412507669 / 1000000000000 * r)) +
          (659719 / 250000000000 + 412507669 / 1000000000000 * r) ^ 2 := by
    have hd2 : (a - (40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
        (2586567119 / 10000000000))) ^ 2 ≤
        (659719 / 250000000000 + 412507669 / 1000000000000 * r) ^ 2 :=
            sq_le_sq' (abs_le.mp hda).1 (abs_le.mp hda).2
    have hx := mul_le_of_abs_two ha0 hda
    linarith only [hd2, hx]
  have hb2 : b ^ 2 ≤ (40 / 401) ^ 2 * (5290602137 / 10000000000) ^ 2 * r ^ 2 := by
    rw [hb]
    have h1 : shiftPoly 8 0 1 β ^ 2 ≤ (5290602137 / 10000000000) ^ 2 :=
      pow_le_pow_left₀ (hn 0 1) u01 2
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]
  have hab : a ^ 2 + b ^ 2 ≤ (40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
      (2586567119 / 10000000000)) ^ 2 +
      2 * (201572143 / 2500000000 * (659719 / 250000000000)) + (659719 / 250000000000) ^ 2 + (2 *
          (201572143 / 2500000000) * (412507669 / 1000000000000) + 2 * (659719 / 250000000000) *
          (412507669 / 1000000000000)) * r +
      ((412507669 / 1000000000000) ^ 2 + (40 / 401) ^ 2 * (5290602137 / 10000000000) ^ 2) * (1 -
          c ^ 2) := by
    linarith only [ha2, hb2, hcr]
  rcases le_total (1 / 2) c with hc | hc
  · -- the half of the circle near the fourth side
    have hrb := circle_r_le hcr hr
    have hA2b : |A2| ≤ 2686560719 / 10000000000 * (40 / 401 * c + 2 / 401 * r) - 152 / 2005 *
        (620041633 / 10000000000) := by
      have hγ0 : 0 ≤ 40 / 401 * c + 2 / 401 * r := by linarith only [hc, hr]
      have h1 : β * shiftPoly 8 1 2 β * (40 / 401 * c + 2 / 401 * r) ≤
          2686560719 / 10000000000 * (40 / 401 * c + 2 / 401 * r) :=
              mul_le_mul_of_nonneg_right hW2 hγ0
      have h2 : 1343157917 / 5000000000 * (40 / 401 * c + 2 / 401 * r) ≤
          β * shiftPoly 8 1 2 β * (40 / 401 * c + 2 / 401 * r) :=
        mul_le_mul_of_nonneg_right hW1 hγ0
      rw [hA2, abs_le]
      constructor <;> linarith only [h1, h2, hZ1, hZ2, hc, hr]
    have hPA : a ^ 2 + b ^ 2 ≤ (40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
        (2586567119 / 10000000000)) ^ 2 +
        2 * (201572143 / 2500000000 * (659719 / 250000000000)) + (659719 / 250000000000) ^ 2 +
        (2 * (201572143 / 2500000000) * (412507669 / 1000000000000) + 2 * (659719 / 250000000000) *
            (412507669 / 1000000000000)) * (5 * (1 - c) + 1 / 10) +
        ((412507669 / 1000000000000) ^ 2 + (40 / 401) ^ 2 * (5290602137 / 10000000000) ^ 2) * (1 -
            c ^ 2) := by
      linarith only [hab, hrb]
    have hquad : (17617 / 100000) ^ 2 *
        (4 * ((40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
            (2586567119 / 10000000000)) ^ 2 +
          2 * (201572143 / 2500000000 * (659719 / 250000000000)) + (659719 / 250000000000) ^ 2 +
          (2 * (201572143 / 2500000000) * (412507669 / 1000000000000) + 2 *
              (659719 / 250000000000) * (412507669 / 1000000000000)) * (5 * (1 - c) + 1 / 10) +
          ((412507669 / 1000000000000) ^ 2 + (40 / 401) ^ 2 * (5290602137 / 10000000000) ^ 2) *
              (1 - c ^ 2))) ≤
        (76080869 / 2500000000 - 156735911 / 10000000000 * c) ^ 2 := by
      linarith only [sq_nonneg (c - 1), hc, hcp]
    have hK0 : (0 : ℝ) ≤ 76080869 / 2500000000 - 156735911 / 10000000000 * c :=
        by linarith only [hc, hcp]
    have hG1 : L1 * (a * X0 + b * Y0) ≤ 76080869 / 2500000000 - 156735911 / 10000000000 * c :=
      le_of_sq_le_sq_nonneg (hsq.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hPA (by norm_num)) (by positivity)).trans hquad)) hK0
    subst ha hb hA2
    linarith only [hG0, hG1, hG2, hA2b, hG3, hrb, hr, hc, hcp]
  · -- the rest of the circle
    have hA2b : |A2| ≤ 2686560719 / 10000000000 * (42 / 401) + 152 / 2005 *
        (310060363 / 5000000000) := by
      have hw : |β * shiftPoly 8 1 2 β| ≤ 2686560719 / 10000000000 := by
        rw [abs_of_nonneg (mul_nonneg h0 (hn 1 2))]
        exact hW2
      have h1 := mul_le_of_abs_two hw hγ
      have h1' := mul_le_of_abs_two hw
        (by rwa [abs_neg] : |-(40 / 401 * c + 2 / 401 * r)| ≤ 42 / 401)
      rw [hA2, abs_le]
      constructor <;> linarith only [h1, h1', hZ1, hZ2]
    have hPB : a ^ 2 + b ^ 2 ≤ (40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
        (2586567119 / 10000000000)) ^ 2 +
        2 * (201572143 / 2500000000 * (659719 / 250000000000)) + (659719 / 250000000000) ^ 2 +
        (2 * (201572143 / 2500000000) * (412507669 / 1000000000000) + 2 * (659719 / 250000000000) *
            (412507669 / 1000000000000)) * 1 +
        ((412507669 / 1000000000000) ^ 2 + (40 / 401) ^ 2 * (5290602137 / 10000000000) ^ 2) * (1 -
            c ^ 2) := by
      linarith only [hab, hr1]
    have hquad : (17617 / 100000) ^ 2 *
        (4 * ((40 / 401 * (6117251923 / 10000000000) * c - 152 / 2005 *
            (2586567119 / 10000000000)) ^ 2 +
          2 * (201572143 / 2500000000 * (659719 / 250000000000)) + (659719 / 250000000000) ^ 2 +
          (2 * (201572143 / 2500000000) * (412507669 / 1000000000000) + 2 *
              (659719 / 250000000000) * (412507669 / 1000000000000)) * 1 +
          ((412507669 / 1000000000000) ^ 2 + (40 / 401) ^ 2 * (5290602137 / 10000000000) ^ 2) *
              (1 - c ^ 2))) ≤
        (190889497 / 5000000000 - 258011683 / 10000000000 * c) ^ 2 := by
      linarith only [sq_nonneg (c - 1 / 2), hc, hcm]
    have hK0 : (0 : ℝ) ≤ 190889497 / 5000000000 - 258011683 / 10000000000 * c :=
        by linarith only [hc, hcm]
    have hG1 : L1 * (a * X0 + b * Y0) ≤ 190889497 / 5000000000 - 258011683 / 10000000000 * c :=
      le_of_sq_le_sq_nonneg (hsq.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hPB (by norm_num)) (by positivity)).trans hquad)) hK0
    subst ha hb hA2
    linarith only [hG0, hG1, hG2, hA2b, hG3, hr1, hr, hc, hcm]

end Core

/-! ## Section 6. The pairing of the three sides of a square with a member -/

section Pairing

/-- The weight of the square `p` and of the outer factors at a list of its places. -/
def sidesWeight {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (U : Link3D M → SU2Group) : ℝ :=
  Real.exp (β * χ (plaquetteHolonomy3D U p)) * someOuter SU2Group (wilsonP χ β) p is U

/-- The integral over the links of `p` at a list of places of the character of `p` with the
member `g` at the place `i0`, against the weight of `p` and the outer factors. -/
def sidesPair {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (i0 : Fin 4) (V : Link3D M → SU2Group) (g : SU2Group) : ℝ :=
  listInt SU2Group (someLinks p is)
    (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
      sidesWeight β p is U) V

theorem continuous_sidesWeight {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ)
    (p : Plaquette3D M) (is : List (Fin 4)) :
    Continuous fun U : Link3D M → SU2Group ↦ sidesWeight β p is U := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  exact continuous_someIntegrand SU2Group hw p is (φ := fun g ↦ Real.exp (β * χ g))
    (Real.continuous_exp.comp (continuous_const.mul hχc))

/-- **The pairing is linear in the matrix of the member.** -/
theorem sidesPair_linear {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a) (β : ℝ)
    (p : Plaquette3D M) (is : List (Fin 4)) (i0 : Fin 4) (V : Link3D M → SU2Group)
    {y y1 y2 : SU2Group} {a b : ℝ}
    (h : su2FundRep.ρ y = (a : ℂ) • su2FundRep.ρ y1 + (b : ℂ) • su2FundRep.ρ y2) :
    sidesPair β p is i0 V y = a * sidesPair β p is i0 V y1 + b * sidesPair β p is i0 V y2 := by
  have hpt : (fun U : Link3D M → SU2Group ↦
        χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p) *
          sidesWeight β p is U) =
      fun U ↦ a * (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y1) p) *
          sidesWeight β p is U) +
        b * (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y2) p) *
          sidesWeight β p is U) := by
    funext U
    obtain ⟨k, hk⟩ := exists_holPairing hM p U i0
    rw [hk y, hk y1, hk y2, chi_mul_of_rho_eq h k]
    ring
  have c1 : Continuous fun U : Link3D M → SU2Group ↦
      a * (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y1) p) *
        sidesWeight β p is U) :=
    continuous_const.mul ((continuous_updPairing p _ y1).mul (continuous_sidesWeight β p is))
  have c2 : Continuous fun U : Link3D M → SU2Group ↦
      b * (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y2) p) *
        sidesWeight β p is U) :=
    continuous_const.mul ((continuous_updPairing p _ y2).mul (continuous_sidesWeight β p is))
  unfold sidesPair
  rw [hpt, listInt_add SU2Group (someLinks p is) c1 c2 V, listInt_const_mul,
    listInt_const_mul]

/-- **The pairing with the value of the field at the place** is the integral of the character
of the square against its weight and the outer factors. -/
theorem sidesPair_self {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) {i0 : Fin 4} (he0 : plaqLinks3D p i0 ∉ someLinks p is)
    (V : Link3D M → SU2Group) :
    sidesPair β p is i0 V (V (plaqLinks3D p i0)) =
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 1 * Real.exp (β * χ g)) V := by
  change listInt SU2Group (someLinks p is)
      (fun U ↦ χ (plaquetteHolonomy3D
        (Function.update U (plaqLinks3D p i0) (V (plaqLinks3D p i0))) p) *
          sidesWeight β p is U) V =
    listInt SU2Group (someLinks p is)
      (fun U ↦ χ (plaquetteHolonomy3D U p) ^ 1 * Real.exp (β * χ (plaquetteHolonomy3D U p)) *
        someOuter SU2Group (wilsonP χ β) p is U) V
  refine listInt_congr_on (someLinks p is) V fun U hU ↦ ?_
  have h1 : Function.update U (plaqLinks3D p i0) (V (plaqLinks3D p i0)) = U := by
    rw [← hU _ he0, Function.update_eq_self]
  rw [h1]
  unfold sidesWeight
  ring

/-- **The mean over the links at a list of places of the character of the square with a member
at another place** is the pairing divided by the integral of the weight. -/
theorem condList_updPairing_eq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM3 : ∀ a, 3 ≤ M a)
    (β : ℝ) (p : Plaquette3D M) (is : List (Fin 4)) (i0 : Fin 4) (V : Link3D M → SU2Group)
    (g : SU2Group) :
    condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p)) V =
      sidesPair β p is i0 V g /
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hR : 0 < someRest SU2Group (wilsonP χ β) p is V := by
    unfold someRest restW
    exact mul_pos (Finset.prod_pos fun q _ ↦ hpos _ _) (Finset.prod_pos fun i _ ↦ by
      unfold outerW
      exact Finset.prod_pos fun q _ ↦ hpos _ _)
  have hden : listInt SU2Group (someLinks p is) (fun U ↦ spatW SU2Group (wilsonP χ β) U) V =
      someRest SU2Group (wilsonP χ β) p is V *
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
    have h := listInt_some_weight SU2Group hM3 (wilsonP χ β) p is (fun _ ↦ 1) V
    simp only [one_mul] at h
    have e0f : (fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g)) =
        fun g ↦ wilsonP χ β (spatPlane p.2) g := by
      funext g
      rw [pow_zero, one_mul]
    rw [e0f]
    exact h
  have hnum : listInt SU2Group (someLinks p is)
      (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
        spatW SU2Group (wilsonP χ β) U) V =
      someRest SU2Group (wilsonP χ β) p is V * sidesPair β p is i0 V g := by
    have hpt : (fun U : Link3D M → SU2Group ↦
          χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
            spatW SU2Group (wilsonP χ β) U) =
        fun U ↦ someRest SU2Group (wilsonP χ β) p is U *
          (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
            sidesWeight β p is U) := by
      funext U
      rw [spatW_eq_some_form SU2Group hM3 (wilsonP χ β) p is U]
      change χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
          (someRest SU2Group (wilsonP χ β) p is U *
            (Real.exp (β * χ (plaquetteHolonomy3D U p)) *
              someOuter SU2Group (wilsonP χ β) p is U)) =
        someRest SU2Group (wilsonP χ β) p is U *
          (χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
            (Real.exp (β * χ (plaquetteHolonomy3D U p)) *
              someOuter SU2Group (wilsonP χ β) p is U))
      ring
    rw [hpt]
    exact listInt_mul_of_free SU2Group (someLinks p is)
      (fun e he V x ↦ someRest_update SU2Group hM3 (wilsonP χ β) p is he V x)
      (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
        sidesWeight β p is U) V
  unfold condList
  rw [hnum, hden, mul_div_mul_left _ _ hR.ne']

/-- **The chord of the pairing.** With the place `i0` off the list: the integral of the weight
at the field, plus `β` times the pairing with a member `g` less the pairing with the value of
the field at the place, is at most the integral of the weight at the field with `g` at the
place. -/
theorem sidesPair_chord {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM3 : ∀ a, 3 ≤ M a) (β : ℝ)
    (p : Plaquette3D M) (is : List (Fin 4)) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (he0 : plaqLinks3D p i0 ∉ someLinks p is) (V : Link3D M → SU2Group) (g : SU2Group) :
    someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V +
        β * (sidesPair β p is i0 V g - sidesPair β p is i0 V (V (plaqLinks3D p i0))) ≤
      someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g))
        (Function.update V (plaqLinks3D p i0) g) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hA : Continuous fun U : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D U p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hA' := continuous_updPairing p (plaqLinks3D p i0) g
  have hO : Continuous fun U : Link3D M → SU2Group ↦
      someOuter SU2Group (wilsonP χ β) p is U := by
    unfold someOuter
    exact continuous_finsetProd _ fun i _ ↦ continuous_outerW SU2Group hw p i
  have hO0 : ∀ U : Link3D M → SU2Group, 0 ≤ someOuter SU2Group (wilsonP χ β) p is U :=
    fun U ↦ (someOuter_pos SU2Group (fun _ _ ↦ Real.exp_pos _) p is U).le
  have hch := listInt_exp_chord (someLinks p is) hA hA' hO hO0 β V
  have h1 : someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V =
      listInt SU2Group (someLinks p is) (fun U ↦ Real.exp (β * χ (plaquetteHolonomy3D U p)) *
        someOuter SU2Group (wilsonP χ β) p is U) V := by
    change listInt SU2Group (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D U p) ^ 0 *
          Real.exp (β * χ (plaquetteHolonomy3D U p)) *
            someOuter SU2Group (wilsonP χ β) p is U) V = _
    refine listInt_congr_on (someLinks p is) V fun U _ ↦ ?_
    rw [pow_zero, one_mul]
  have h2 : someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g))
        (Function.update V (plaqLinks3D p i0) g) =
      listInt SU2Group (someLinks p is)
        (fun U ↦ Real.exp (β * χ (plaquetteHolonomy3D
          (Function.update U (plaqLinks3D p i0) g) p)) *
            someOuter SU2Group (wilsonP χ β) p is U) V := by
    change listInt SU2Group (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D U p) ^ 0 *
          Real.exp (β * χ (plaquetteHolonomy3D U p)) *
            someOuter SU2Group (wilsonP χ β) p is U)
        (Function.update V (plaqLinks3D p i0) g) = _
    rw [listInt_update_comm (someLinks p is) _ g he0 V]
    refine listInt_congr_on (someLinks p is) V fun U _ ↦ ?_
    rw [pow_zero, one_mul, someOuter_update hM3 (wilsonP χ β) p is hi0 U g]
  have h3 : sidesPair β p is i0 V g =
      listInt SU2Group (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) g) p) *
          (Real.exp (β * χ (plaquetteHolonomy3D U p)) *
            someOuter SU2Group (wilsonP χ β) p is U)) V := rfl
  have h4 : sidesPair β p is i0 V (V (plaqLinks3D p i0)) =
      listInt SU2Group (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D U p) *
          (Real.exp (β * χ (plaquetteHolonomy3D U p)) *
            someOuter SU2Group (wilsonP χ β) p is U)) V := by
    change listInt SU2Group (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D
          (Function.update U (plaqLinks3D p i0) (V (plaqLinks3D p i0))) p) *
            sidesWeight β p is U) V = _
    refine listInt_congr_on (someLinks p is) V fun U hU ↦ ?_
    have h5 : Function.update U (plaqLinks3D p i0) (V (plaqLinks3D p i0)) = U := by
      rw [← hU _ he0, Function.update_eq_self]
    rw [h5]
    rfl
  rw [h1, h2, h3, h4]
  exact hch

/-- **The integral of `χ^k exp (β χ)` over some links of a square from the integrals of the
characters.** If the integral of the character of the spin `m / 2` at the holonomy of `p`,
against the outer factors, is `Z t m` for every `m`, with `Z > 0` the integral of `1`, then the
integral of `χ^k exp (β χ)` is `Z` times a finite sum over the spins and a remainder at most
`2^k` times the Taylor remainder of the order `K`. -/
theorem su2_someE_pow_exp_of_levels {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {β : ℝ}
    (hβ : 0 ≤ β) (p : Plaquette3D M) (V : Link3D M → SU2Group) (is : List (Fin 4)) {K : ℕ}
    (hK : 2 * β ≤ ((K : ℝ) + 1) / 2) {Z : ℝ} (hZ : 0 < Z) {t : ℕ → ℝ}
    (hsq : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V = Z * t m)
    (hone : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1) V = Z) (k : ℕ) :
    ∃ e : ℝ, |e| ≤ 2 ^ k * (2 * (2 * β) ^ K / (K.factorial : ℝ)) ∧
      ∀ N : ℕ, K + k ≤ N →
        someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * Real.exp (β * χ g)) V =
          Z * (∑ m ∈ Finset.range N, shiftPoly K k m β * t m + e) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hRc : Continuous fun g : SU2Group ↦ χ g ^ k * (Real.exp (β * χ g) -
      ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ)) :=
    (hχc.pow k).mul ((Real.continuous_exp.comp (continuous_const.mul hχc)).sub
      (continuous_finsetSum _ fun n _ ↦ ((continuous_const.mul hχc).pow n).div_const _))
  have hRb : ∀ g : SU2Group, |χ g ^ k * (Real.exp (β * χ g) -
      ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))| ≤
      2 ^ k * (2 * (2 * β) ^ K / (K.factorial : ℝ)) := by
    intro g
    have h2 := su2_abs_charPlaq_le_two g
    have hab : |β * χ g| ≤ 2 * β := by
      rw [abs_mul, abs_of_nonneg hβ]
      calc β * |χ g| ≤ β * 2 := mul_le_mul_of_nonneg_left h2 hβ
        _ = 2 * β := by ring
    have h1 := abs_exp_sub_taylor_le (x := β * χ g) (K := K) (hab.trans hK)
    have h3 : 2 * |β * χ g| ^ K / (K.factorial : ℝ) ≤
        2 * (2 * β) ^ K / (K.factorial : ℝ) :=
      div_factorial_le (by linarith [pow_le_pow_left₀ (abs_nonneg (β * χ g)) hab K]) K
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 k) (h1.trans h3) (abs_nonneg _)
      (by positivity)
  have hR := abs_someE_le SU2Group hw hpos p is hRc hRb V
  rw [hone] at hR
  refine ⟨someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * (Real.exp (β * χ g) -
    ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V / Z, ?_, fun N hN ↦ ?_⟩
  · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact hR
  · have hsum := someE_sum SU2Group hw p is (Finset.range N) (fun m ↦ shiftPoly K k m β)
      (φ := spinChar) continuous_spinChar V
    have hfun : (fun g : SU2Group ↦ χ g ^ k * Real.exp (β * χ g)) =
        fun g ↦ (∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g) +
          χ g ^ k * (Real.exp (β * χ g) -
            ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ)) := by
      funext g
      rw [← pow_mul_taylor_eq K k N hN β g]
      ring
    have hPcont : Continuous fun g : SU2Group ↦
        ∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_spinChar m)
    have hcancel : Z * (someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k *
        (Real.exp (β * χ g) - ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V /
        Z) = someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * (Real.exp (β * χ g) -
          ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V := by
      have hZne : Z ≠ 0 := hZ.ne'
      field_simp
    rw [hfun, someE_add SU2Group hw p is hPcont hRc V, hsum, mul_add, hcancel,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hsq m]
    ring

end Pairing

/-! ## Section 7. The ceiling on the window of the second rung -/

section Ceiling

set_option maxHeartbeats 3200000 in
-- the assembly holds some eighty hypotheses and calls the numeric core once
/-- **The mean over three sides of a square of SU(2) of its character with any member at the
fourth side is at most `0.76`.** For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a
slice of even sides at least three: for every square `p`, every place `i0`, every list `is` of
three different places other than `i0`, every field and every member `y`, the mean over the
links of `p` at the places of `is`, all other links given, of the character of the holonomy of
`p` with `y` in the place of the link at `i0`, is at most `76/100`. -/
theorem su2_three_links_pairing_le_second {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (y : SU2Group) :
    condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V ≤
      76 / 100 := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hβpos : (0 : ℝ) < β := by linarith
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have he0 : plaqLinks3D p i0 ∉ someLinks p is := by
    intro h
    obtain ⟨i, hi, hii⟩ := mem_someLinks.mp h
    by_cases hc : i = i0
    · exact hi0 (hc ▸ hi)
    · exact plaqLinks3D_ne hM p hc hii
  -- the fourth side, the split of `y` at it and the small rotation toward `y`
  obtain ⟨x0, hx0⟩ : ∃ x0 : SU2Group, x0 = V (plaqLinks3D p i0) := ⟨_, rfl⟩
  obtain ⟨a, c, r, ha, hr, hcr, hb⟩ := exists_split (y * x0⁻¹)
  have hy : su2FundRep.ρ y =
      (c : ℂ) • su2FundRep.ρ x0 + (r : ℂ) • su2FundRep.ρ (a * x0) := by
    have h1 : su2FundRep.ρ (y * x0⁻¹) * su2FundRep.ρ x0 = su2FundRep.ρ y := by
      rw [← su2FundRep.ρ_mul, inv_mul_cancel_right]
    rw [← h1, hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      ← su2FundRep.ρ_mul a x0]
  obtain ⟨u, hu⟩ := exists_rot ha (p := 399 / 401) (q := 40 / 401) (by norm_num)
  have hy' : su2FundRep.ρ (u * x0) = ((399 / 401 : ℝ) : ℂ) • su2FundRep.ρ x0 +
      ((40 / 401 : ℝ) : ℂ) • su2FundRep.ρ (a * x0) := by
    rw [su2FundRep.ρ_mul u x0, hu, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, ← su2FundRep.ρ_mul a x0]
  -- the pairings: linear in the member, and the chord at the rotated member
  have f1 := sidesPair_linear hM β p is i0 V hy
  have f2 := sidesPair_linear hM β p is i0 V hy'
  have f3 := sidesPair_chord hM3 β p is hi0 he0 V (u * x0)
  have f4 := sidesPair_self β p is he0 V
  rw [← hx0] at f3 f4
  -- the chain rule at the field and at the field with the rotated fourth side
  obtain ⟨κ, s, hκ, hch⟩ := su2_some_chain hM hM3 hβ p V is hnd
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∏ i ∈ is.toFinset, tiltZ χ (κ i) := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact Finset.prod_pos fun i _ ↦ tiltZ_pos hχc (κ i)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ m, L m = ∏ i ∈ is.toFinset, spinLevel m (κ i) :=
    ⟨fun m ↦ ∏ i ∈ is.toFinset, spinLevel m (κ i), fun _ ↦ rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 4 → SU2Group, ξ = subst4 is s (tupOf p V) := ⟨_, rfl⟩
  have hξ0 : ξ i0 = x0 := by
    rw [hξ, hx0]
    unfold subst4
    exact ite_eq_right hi0
  obtain ⟨k, hk⟩ := exists_word4_pairing ξ i0
  have hv : χ (word4 ξ) = χ (k * x0) := by
    have h := hk x0
    rwa [← hξ0, Function.update_eq_self, hξ0] at h
  have hv' : χ (word4 (Function.update ξ i0 (u * x0))) =
      399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0)) := by
    rw [hk, chi_mul_of_rho_eq hy' k]
  have hXY : χ (k * x0) ^ 2 + χ (k * (a * x0)) ^ 2 ≤ 4 := chi_sq_add_chi_sq_le ha k x0
  have hchV : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      Z * (L m * spinChar m (word4 ξ)) := by
    intro m
    have h := hch m (tupOf p V)
    rw [tupField_tupOf hM, ← hξ, Finset.prod_mul_distrib, ← hZdef, ← hL m] at h
    rw [show someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      L m * Z * spinChar m (word4 ξ) from h]
    ring
  have hchV' : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m)
      (Function.update V (plaqLinks3D p i0) (u * x0)) =
      Z * (L m * spinChar m (word4 (Function.update ξ i0 (u * x0)))) := by
    intro m
    have h := hch m (Function.update (tupOf p V) i0 (u * x0))
    rw [← update_tupField hM, tupField_tupOf hM, subst4_update_of_not_mem hi0, ← hξ,
      Finset.prod_mul_distrib, ← hZdef, ← hL m] at h
    rw [show someE SU2Group (wilsonP χ β) p is (spinChar m)
        (Function.update V (plaqLinks3D p i0) (u * x0)) =
      L m * Z * spinChar m (word4 (Function.update ξ i0 (u * x0))) from h]
    ring
  -- the levels
  have hL0 : L 0 = 1 := by
    rw [hL]
    exact Finset.prod_eq_one fun i _ ↦ spinLevel_zero (κ i)
  have hLb : ∀ (m : ℕ) (ρ : ℝ),
      (∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 146676 / 100000 → |spinLevel m κ'| ≤ ρ) → |L m| ≤ ρ ^ 3 := by
    intro m ρ h
    rw [hL, Finset.abs_prod]
    calc ∏ i ∈ is.toFinset, |spinLevel m (κ i)| ≤ ∏ _i ∈ is.toFinset, ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
            (fun i _ ↦ h (κ i) (hκ i).1 (by linarith only [(hκ i).2, hβ2]))
      _ = ρ ^ 3 := by
          rw [Finset.prod_const, List.toFinset_card_of_nodup hnd, hlen]
  have htb : ∀ (m : ℕ) (g : SU2Group) (ρ : ℝ),
      (∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 146676 / 100000 → |spinLevel m κ'| ≤ ρ) →
        |L m * spinChar m g| ≤ ((m : ℝ) + 1) * ρ ^ 3 := by
    intro m g ρ h
    rw [abs_mul, mul_comm ((m : ℝ) + 1)]
    exact mul_le_mul (hLb m ρ h) (abs_spinChar_le m g) (abs_nonneg _)
      ((abs_nonneg _).trans (hLb m ρ h))
  have hL1 : |L 1| ≤ 17617 / 100000 :=
    (hLb 1 (56058 / 100000) fun κ' h0 h1 ↦ (level_second_le h0 h1).1).trans (by norm_num)
  have hL2 : |L 2| ≤ 1310 / 100000 :=
    (hLb 2 (23570 / 100000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.1).trans (by norm_num)
  -- the two families of terms
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ m, t m = L m * spinChar m (word4 ξ) :=
    ⟨fun m ↦ L m * spinChar m (word4 ξ), fun _ ↦ rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ,
      ∀ m, t' m = L m * spinChar m (word4 (Function.update ξ i0 (u * x0))) :=
    ⟨fun m ↦ L m * spinChar m (word4 (Function.update ξ i0 (u * x0))), fun _ ↦ rfl⟩
  have hsqV : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V = Z * t m :=
    fun m ↦ by rw [hchV m, ht m]
  have hsqV' : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m)
      (Function.update V (plaqLinks3D p i0) (u * x0)) = Z * t' m :=
    fun m ↦ by rw [hchV' m, ht' m]
  have ht0 : t 0 = 1 := by rw [ht 0, hL0, spinChar_zero, mul_one]
  have ht0' : t' 0 = 1 := by rw [ht' 0, hL0, spinChar_zero, mul_one]
  have e0s : spinChar 0 = fun _ : SU2Group ↦ (1 : ℝ) := funext spinChar_zero
  have honeV : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1) V = Z := by
    have h := hsqV 0
    rw [e0s, ht0, mul_one] at h
    exact h
  have honeV' : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1)
      (Function.update V (plaqLinks3D p i0) (u * x0)) = Z := by
    have h := hsqV' 0
    rw [e0s, ht0', mul_one] at h
    exact h
  have hs2 : ∀ g : SU2Group, spinChar 2 g = χ g ^ 2 - 1 := by
    intro g
    have h : spinChar 2 g = χ g * spinChar 1 g - spinChar 0 g := spinChar_add_two 0 g
    rw [h, spinChar_one, spinChar_zero]
    ring
  have ht1 : t 1 = L 1 * χ (k * x0) := by rw [ht 1, spinChar_one, hv]
  have ht1' : t' 1 = L 1 * (399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0))) := by
    rw [ht' 1, spinChar_one, hv']
  have ht2 : t 2 = L 2 * (χ (k * x0) ^ 2 - 1) := by rw [ht 2, hs2, hv]
  have ht2' : t' 2 =
      L 2 * ((399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0))) ^ 2 - 1) := by
    rw [ht' 2, hs2, hv']
  have hb3 : ∀ g : SU2Group, |L 3 * spinChar 3 g| ≤ 1936721771 / 1000000000000 := fun g ↦
    (htb 3 g (78524 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.1).trans
      (by norm_num)
  have hb4 : ∀ g : SU2Group, |L 4 * spinChar 4 g| ≤ 50150909 / 1000000000000 := fun g ↦
    (htb 4 g (21566 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.1).trans
      (by norm_num)
  have hb5 : ∀ g : SU2Group, |L 5 * spinChar 5 g| ≤ 762671 / 1000000000000 := fun g ↦
    (htb 5 g (5028 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.1).trans
      (by norm_num)
  have hb6 : ∀ g : SU2Group, |L 6 * spinChar 6 g| ≤ 7407 / 1000000000000 := fun g ↦
    (htb 6 g (1019 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.1).trans
      (by norm_num)
  have hb7 : ∀ g : SU2Group, |L 7 * spinChar 7 g| ≤ 51 / 1000000000000 := fun g ↦
    (htb 7 g (185 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.1).trans
      (by norm_num)
  have hb8 : ∀ g : SU2Group, |L 8 * spinChar 8 g| ≤ 1 / 1000000000000 := fun g ↦
    (htb 8 g (33 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.2.1).trans
      (by norm_num)
  have hb9 : ∀ g : SU2Group, |L 9 * spinChar 9 g| ≤ 1 / 1000000000000 := fun g ↦
    (htb 9 g (8 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.2.2).trans
      (by norm_num)
  -- the three expansions
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 414622 / 10000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (48892 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (48892 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 414622 / 10000000000 := by norm_num [Nat.factorial]
  obtain ⟨e0, he0, hD0⟩ := su2_someE_pow_exp_of_levels hβ p V is hK hZ hsqV honeV 0
  obtain ⟨e1, he1, hD1⟩ := su2_someE_pow_exp_of_levels hβ p V is hK hZ hsqV honeV 1
  obtain ⟨e0', he0', hD0'⟩ := su2_someE_pow_exp_of_levels hβ p
    (Function.update V (plaqLinks3D p i0) (u * x0)) is hK hZ hsqV' honeV' 0
  have hD := hD0 10 (by norm_num)
  have hI := hD1 10 (by norm_num)
  have hD' := hD0' 10 (by norm_num)
  have he0b : |e0| ≤ 414622 / 10000000000 := by
    refine he0.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he0b' : |e0'| ≤ 414622 / 10000000000 := by
    refine he0'.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he1b : |e1| ≤ 2 * (414622 / 10000000000) := by
    refine he1.trans ?_
    rw [pow_one]
    linarith only [hε]
  -- the numeric core
  have hcore := pairing_core hβ1 hβ2 hcr hr hXY hL1 hL2 ht0 ht0' ht1 ht1' ht2 ht2'
    (by rw [ht 3]; exact hb3 _) (by rw [ht 4]; exact hb4 _) (by rw [ht 5]; exact hb5 _)
    (by rw [ht 6]; exact hb6 _) (by rw [ht 7]; exact hb7 _) (by rw [ht 8]; exact hb8 _)
    (by rw [ht 9]; exact hb9 _)
    (by rw [ht' 3]; exact hb3 _) (by rw [ht' 4]; exact hb4 _) (by rw [ht' 5]; exact hb5 _)
    (by rw [ht' 6]; exact hb6 _) (by rw [ht' 7]; exact hb7 _) (by rw [ht' 8]; exact hb8 _)
    (by rw [ht' 9]; exact hb9 _) he0b he0b' he1b
  -- the assembly
  have hφpos : ∀ g : SU2Group, 0 < χ g ^ 0 * Real.exp (β * χ g) := fun g ↦ by
    rw [pow_zero, one_mul]
    exact Real.exp_pos _
  have hDpos : 0 < someE SU2Group (wilsonP χ β) p is
      (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V :=
    listInt_pos SU2Group (someLinks p is)
      (continuous_someIntegrand SU2Group hw p is
        (φ := fun g ↦ χ g ^ 0 * Real.exp (β * χ g))
        ((hχc.pow 0).mul (Real.continuous_exp.comp (continuous_const.mul hχc))))
      (fun U ↦ mul_pos (hφpos _)
        (someOuter_pos SU2Group (fun _ _ ↦ Real.exp_pos _) p is U)) V
  rw [condList_updPairing_eq hM3 β p is i0 V y, div_le_iff₀ hDpos]
  rw [f2] at f3
  rw [hD] at f3 ⊢
  rw [hD'] at f3
  rw [f4, hI] at f3 f1
  rw [f1]
  have h1 : 40 / 401 * β * sidesPair β p is i0 V (a * x0) ≤
      Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0') -
        Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) +
        2 / 401 * β * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1)) := by
    linarith only [f3]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 := mul_le_mul_of_nonneg_left hcore hZ.le
  have h4 : 40 / 401 * β *
      (c * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1)) +
        r * sidesPair β p is i0 V (a * x0)) ≤
      40 / 401 * β *
        (76 / 100 * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0))) := by
    linarith only [h2, h3]
  exact le_of_mul_le_mul_left h4 (mul_pos (by norm_num) hβpos)

end Ceiling

end

end Aperanton.ThreeSidesOfASquareAgainstEveryMember4D
