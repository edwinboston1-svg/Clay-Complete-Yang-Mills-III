/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PairingOfTheMeanOfTheWordOfThreeSidesOfASquareOfSU2WithEveryMemberAtTheSecondWindow4D

/-!
# The mean of the word of three sides of a square of SU(2) is a level times a member

Namespace `Aperanton.LevelOfTheThreeSidesOfASquare4D`.

## What it binds
`sidesPair`, `sidesWeight`, `continuous_sidesWeight`, `condList_updPairing_eq`,
`hol_update_eq_word4`, `su2_three_links_pairing_le_second` of the module
`PairingOfTheMeanOfTheWordOfThreeSidesOfASquareOfSU2WithEveryMemberAtTheSecondWindow4D`;
`someLinks`, `someE`, `someOuter`, `tupOf`, `word4`, `continuous_someIntegrand` of root 2011;
`listInt`, `condList`, `listInt_add`, `listInt_const_mul`, `listInt_pos` of root 1997; `pr`,
`pr_formula`, `c0`, `c1`, `c2`, `c3`, `coords_sq`, `chi_diagI_mul`, `chi_swap_mul`,
`chi_diagISwap_mul`, `exists_polar` of root 482; `class_comm'` of root 1981.

## The statement it supplies
The module above bounds, on the window of the second rung, the mean over three sides of a
square of its character with any member `y` at the fourth side by `0.76`. Here that mean is
given its form: `su2_three_links_mean_eq_level_mul_member`: there are a number `lev` with
`0 ≤ lev ≤ 0.38` and a member `v`, the same for every `y`, with

  the mean over the three sides of `χ (hol (update U (plaqLinks3D p i0) y) p)` `= lev * χ (v * y)`.

So the mean of the word of the three sides is the level `lev` times a member, as the mean of
one link is a level times a member (root 1981); the level of one link is at most `0.6514` on
this window and the level of the three sides at most `0.38`.

## What it proves
* `sideMember`, `chi_word4_update`, `chi_hol_update`, `continuous_sideMember`: the member that
  the three other values of a square pair with the value at one place, as a function of the
  field.
* `chi_mul_coords`: the character of a product in the four coordinates of its two factors.
* `sidesPair_eq_level_mul`: at every coupling the pairing of the three sides with a member `y`
  is `r χ (u y)` with `0 ≤ r` and a member `u` that do not depend on `y`.
* `someE_weight_pos`: the integral of the weight of a square against the outer factors is
  positive.
* `su2_three_links_mean_eq_level_mul_member`: the level and the member on the window of the
  second rung, the level at most `38/100`.

## From which hypotheses
The sides of the slice are even; on the window `48890/100000 ≤ β ≤ 48892/100000`, the sides at
least three, the list `is` of three different places and the place `i0` not in it.

## The controls
At `y` the inverse of the member `v` the mean is `2 lev`, and the ceiling `0.76` of the module
above is the bound `lev ≤ 0.38`.

## The field it works towards
The hypothesis `hrest` of root 2405: the second rung of SU(2) in the first premise
`ColdSchedule` of the end theorem (root 1594). In a walk of six links round two squares with a
common side the mean over the three sides of one square is `lev χ (v y)` with `y` the word of
the three sides of the other square, a character of that square with the member `v` at its
fourth side: the ceiling `0.76` applies to it again, and the mean over the six links has a size
at most `0.38 * 0.76`; that statement on the two halves is not in this module.

## The domain of the theorems
SU(2) on the slice at Wilson's weight; the last theorem on the window of the second rung.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.LevelOfTheThreeSidesOfASquare4D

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
open Aperanton.LinkOfSU2OnTheSlice4D (class_comm')
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho pr_add pr_smul pr_one pr_formula c0 c1 c2 c3
  coords_sq c0_inv c1_inv c2_inv c3_inv chi_eq_c0 chi_diagI_mul chi_swap_mul chi_diagISwap_mul
  qShape_rho qShape_one qShape_add qShape_smul exists_polar)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The member of the three other sides -/

section Member

/-- The member that the three other values of a square pair with the value at a place. -/
def sideMember (x : Fin 4 → SU2Group) : Fin 4 → SU2Group :=
  ![x 1 * (x 2)⁻¹ * (x 3)⁻¹, (x 2)⁻¹ * (x 3)⁻¹ * x 0, (x 0 * x 1)⁻¹ * x 3,
    (x 0 * x 1 * (x 2)⁻¹)⁻¹]

/-- **The character of the word of a square is the character of the member of the three other
values times the value at the place.** -/
theorem chi_word4_update (x : Fin 4 → SU2Group) (i : Fin 4) (y : SU2Group) :
    χ (word4 (Function.update x i y)) = χ (sideMember x i * y) := by
  have key : ∀ u v : SU2Group, χ (u * v) = χ (v * u) :=
    class_comm' (s := χ) (charPlaq_conj SU2Group su2FundRep)
  have hinv : ∀ u : SU2Group, χ u⁻¹ = χ u := charPlaq_inv SU2Group su2FundRep
  have h0 : χ (word4 (Function.update x 0 y)) = χ (sideMember x 0 * y) := by
    change _ = χ (x 1 * (x 2)⁻¹ * (x 3)⁻¹ * y)
    rw [word4_update0, one_mul]
    exact key _ _
  have h1 : χ (word4 (Function.update x 1 y)) = χ (sideMember x 1 * y) := by
    change _ = χ ((x 2)⁻¹ * (x 3)⁻¹ * x 0 * y)
    rw [word4_update1, key (x 0 * y) ((x 2)⁻¹ * (x 3)⁻¹), mul_assoc ((x 2)⁻¹ * (x 3)⁻¹)]
  have h2 : χ (word4 (Function.update x 2 y)) = χ (sideMember x 2 * y) := by
    change _ = χ ((x 0 * x 1)⁻¹ * x 3 * y)
    rw [word4_update2, ← hinv (x 0 * x 1 * y⁻¹ * (x 3)⁻¹),
      show (x 0 * x 1 * y⁻¹ * (x 3)⁻¹)⁻¹ = x 3 * y * (x 0 * x 1)⁻¹ by group,
      key (x 3 * y) (x 0 * x 1)⁻¹, mul_assoc (x 0 * x 1)⁻¹]
  have h3 : χ (word4 (Function.update x 3 y)) = χ (sideMember x 3 * y) := by
    change _ = χ ((x 0 * x 1 * (x 2)⁻¹)⁻¹ * y)
    rw [word4_update3, mul_one, ← hinv (x 0 * x 1 * (x 2)⁻¹ * y⁻¹),
      show (x 0 * x 1 * (x 2)⁻¹ * y⁻¹)⁻¹ = y * (x 0 * x 1 * (x 2)⁻¹)⁻¹ by group]
    exact key _ _
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The character of a square with a new value at one of its links. -/
theorem chi_hol_update {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (p : Plaquette3D M) (U : Link3D M → SU2Group) (i : Fin 4) (y : SU2Group) :
    χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i) y) p) =
      χ (sideMember (tupOf p U) i * y) := by
  rw [hol_update_eq_word4 hM, chi_word4_update]

/-- The member of the three other sides is continuous in the field. -/
theorem continuous_sideMember {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (p : Plaquette3D M)
    (i : Fin 4) : Continuous fun U : Link3D M → SU2Group ↦ sideMember (tupOf p U) i := by
  have h : ∀ j : Fin 4, Continuous fun U : Link3D M → SU2Group ↦ U (plaqLinks3D p j) :=
    fun j ↦ continuous_apply _
  have h0 : Continuous fun U : Link3D M → SU2Group ↦ sideMember (tupOf p U) 0 := by
    change Continuous fun U : Link3D M → SU2Group ↦
      U (plaqLinks3D p 1) * (U (plaqLinks3D p 2))⁻¹ * (U (plaqLinks3D p 3))⁻¹
    exact ((h 1).mul (h 2).inv).mul (h 3).inv
  have h1 : Continuous fun U : Link3D M → SU2Group ↦ sideMember (tupOf p U) 1 := by
    change Continuous fun U : Link3D M → SU2Group ↦
      (U (plaqLinks3D p 2))⁻¹ * (U (plaqLinks3D p 3))⁻¹ * U (plaqLinks3D p 0)
    exact ((h 2).inv.mul (h 3).inv).mul (h 0)
  have h2 : Continuous fun U : Link3D M → SU2Group ↦ sideMember (tupOf p U) 2 := by
    change Continuous fun U : Link3D M → SU2Group ↦
      (U (plaqLinks3D p 0) * U (plaqLinks3D p 1))⁻¹ * U (plaqLinks3D p 3)
    exact ((h 0).mul (h 1)).inv.mul (h 3)
  have h3 : Continuous fun U : Link3D M → SU2Group ↦ sideMember (tupOf p U) 3 := by
    change Continuous fun U : Link3D M → SU2Group ↦
      (U (plaqLinks3D p 0) * U (plaqLinks3D p 1) * (U (plaqLinks3D p 2))⁻¹)⁻¹
    exact (((h 0).mul (h 1)).mul (h 2).inv).inv
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **The character of a product in the coordinates of its two factors.** -/
theorem chi_mul_coords (k y : SU2Group) :
    χ (k * y) = 2 * (c0 k * c0 y - c1 k * c1 y - c2 k * c2 y - c3 k * c3 y) := by
  have h := pr_formula (qShape_rho k) y
  rw [pr_rho] at h
  exact h

end Member

/-! ## Section 2. The pairing is a level times the character at a member -/

section Level

/-- **The pairing of the three sides of a square with a member `y` is `r χ (u y)`**, with
`0 ≤ r` and a member `u` that do not depend on `y`. -/
theorem sidesPair_eq_level_mul {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (β : ℝ) (p : Plaquette3D M) (is : List (Fin 4)) (i0 : Fin 4) (V : Link3D M → SU2Group) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧
      ∀ y : SU2Group, sidesPair β p is i0 V y = r * χ (u * y) := by
  have hk := continuous_sideMember p i0
  have hW := continuous_sidesWeight β p is
  have hc0 : Continuous fun U : Link3D M → SU2Group ↦
      c0 (sideMember (tupOf p U) i0) * sidesWeight β p is U :=
    (Complex.continuous_re.comp ((su2FundRep.ρ_cont 0 0).comp hk)).mul hW
  have hc1 : Continuous fun U : Link3D M → SU2Group ↦
      c1 (sideMember (tupOf p U) i0) * sidesWeight β p is U :=
    (Complex.continuous_im.comp ((su2FundRep.ρ_cont 0 0).comp hk)).mul hW
  have hc2 : Continuous fun U : Link3D M → SU2Group ↦
      c2 (sideMember (tupOf p U) i0) * sidesWeight β p is U :=
    (Complex.continuous_re.comp ((su2FundRep.ρ_cont 1 0).comp hk)).mul hW
  have hc3 : Continuous fun U : Link3D M → SU2Group ↦
      c3 (sideMember (tupOf p U) i0) * sidesWeight β p is U :=
    (Complex.continuous_im.comp ((su2FundRep.ρ_cont 1 0).comp hk)).mul hW
  obtain ⟨m0, hm0⟩ : ∃ m : ℝ, m = listInt SU2Group (someLinks p is)
      (fun U ↦ c0 (sideMember (tupOf p U) i0) * sidesWeight β p is U) V := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m : ℝ, m = listInt SU2Group (someLinks p is)
      (fun U ↦ c1 (sideMember (tupOf p U) i0) * sidesWeight β p is U) V := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : ℝ, m = listInt SU2Group (someLinks p is)
      (fun U ↦ c2 (sideMember (tupOf p U) i0) * sidesWeight β p is U) V := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m : ℝ, m = listInt SU2Group (someLinks p is)
      (fun U ↦ c3 (sideMember (tupOf p U) i0) * sidesWeight β p is U) V := ⟨_, rfl⟩
  -- the pairing in the four integrals of the coordinates
  have hP : ∀ y : SU2Group, sidesPair β p is i0 V y =
      2 * c0 y * m0 + (-(2 * c1 y) * m1 + (-(2 * c2 y) * m2 + -(2 * c3 y) * m3)) := by
    intro y
    have hpt : (fun U : Link3D M → SU2Group ↦
          χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p) *
            sidesWeight β p is U) =
        fun U ↦ 2 * c0 y * (c0 (sideMember (tupOf p U) i0) * sidesWeight β p is U) +
          (-(2 * c1 y) * (c1 (sideMember (tupOf p U) i0) * sidesWeight β p is U) +
            (-(2 * c2 y) * (c2 (sideMember (tupOf p U) i0) * sidesWeight β p is U) +
              -(2 * c3 y) * (c3 (sideMember (tupOf p U) i0) * sidesWeight β p is U))) := by
      funext U
      rw [chi_hol_update hM, chi_mul_coords]
      ring
    have d0 : Continuous fun U : Link3D M → SU2Group ↦
        2 * c0 y * (c0 (sideMember (tupOf p U) i0) * sidesWeight β p is U) :=
      continuous_const.mul hc0
    have d1 : Continuous fun U : Link3D M → SU2Group ↦
        -(2 * c1 y) * (c1 (sideMember (tupOf p U) i0) * sidesWeight β p is U) :=
      continuous_const.mul hc1
    have d2 : Continuous fun U : Link3D M → SU2Group ↦
        -(2 * c2 y) * (c2 (sideMember (tupOf p U) i0) * sidesWeight β p is U) :=
      continuous_const.mul hc2
    have d3 : Continuous fun U : Link3D M → SU2Group ↦
        -(2 * c3 y) * (c3 (sideMember (tupOf p U) i0) * sidesWeight β p is U) :=
      continuous_const.mul hc3
    have d23 : Continuous fun U : Link3D M → SU2Group ↦
        -(2 * c2 y) * (c2 (sideMember (tupOf p U) i0) * sidesWeight β p is U) +
          -(2 * c3 y) * (c3 (sideMember (tupOf p U) i0) * sidesWeight β p is U) :=
      d2.add d3
    have d123 : Continuous fun U : Link3D M → SU2Group ↦
        -(2 * c1 y) * (c1 (sideMember (tupOf p U) i0) * sidesWeight β p is U) +
          (-(2 * c2 y) * (c2 (sideMember (tupOf p U) i0) * sidesWeight β p is U) +
            -(2 * c3 y) * (c3 (sideMember (tupOf p U) i0) * sidesWeight β p is U)) :=
      d1.add d23
    change listInt SU2Group (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p) *
          sidesWeight β p is U) V = _
    rw [hpt, listInt_add SU2Group (someLinks p is) d0 d123 V,
      listInt_add SU2Group (someLinks p is) d1 d23 V,
      listInt_add SU2Group (someLinks p is) d2 d3 V, listInt_const_mul, listInt_const_mul,
      listInt_const_mul, listInt_const_mul, ← hm0, ← hm1, ← hm2, ← hm3]
  -- the matrix of the four integrals, and its polar form
  have hpr : ∀ y : SU2Group,
      pr ((m0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((m1 : ℂ) • su2FundRep.ρ su2DiagI +
        ((m2 : ℂ) • su2FundRep.ρ su2Swap +
          ((-m3 : ℝ) : ℂ) • su2FundRep.ρ (su2DiagI * su2Swap)))) y =
      2 * c0 y * m0 + (-(2 * c1 y) * m1 + (-(2 * c2 y) * m2 + -(2 * c3 y) * m3)) := by
    intro y
    rw [pr_add, pr_add, pr_add, pr_smul, pr_smul, pr_smul, pr_smul, pr_one, pr_rho, pr_rho,
      pr_rho, chi_eq_c0 y, chi_diagI_mul y, chi_swap_mul y, chi_diagISwap_mul y]
    ring
  obtain ⟨r, u, hr, -, hNu⟩ := exists_polar
    (qShape_add (qShape_smul qShape_one m0) (qShape_add (qShape_smul (qShape_rho su2DiagI) m1)
      (qShape_add (qShape_smul (qShape_rho su2Swap) m2)
        (qShape_smul (qShape_rho (su2DiagI * su2Swap)) (-m3)))))
  refine ⟨r, u, hr, fun y ↦ ?_⟩
  rw [hP y, ← hpr y, hNu, pr_smul, pr_rho]

/-- The integral of the weight of a square against the outer factors at some of its links is
positive. -/
theorem someE_weight_pos {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (β : ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (V : Link3D M → SU2Group) :
    0 < someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hφpos : ∀ g : SU2Group, 0 < χ g ^ 0 * Real.exp (β * χ g) := fun g ↦ by
    rw [pow_zero, one_mul]
    exact Real.exp_pos _
  have hφc : Continuous fun g : SU2Group ↦ χ g ^ 0 * Real.exp (β * χ g) :=
    (hχc.pow 0).mul (Real.continuous_exp.comp (continuous_const.mul hχc))
  exact listInt_pos SU2Group (someLinks p is)
    (continuous_someIntegrand SU2Group hw p is
      (φ := fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) hφc)
    (fun U ↦ mul_pos (hφpos _) (someOuter_pos SU2Group hpos p is U)) V

/-- **The mean over three sides of a square of SU(2) of its character with a member at the
fourth side is a level at most `0.38` times the character at a member.** For SU(2) at Wilson's
weight with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least three: for every square
`p`, every place `i0`, every list `is` of three different places other than `i0` and every
field there are `0 ≤ lev ≤ 38/100` and a member `v` with, for every member `y`, the mean over
the links of `p` at the places of `is`, all other links given, of the character of the holonomy
of `p` with `y` in the place of the link at `i0`, equal to `lev * χ (v * y)`. -/
theorem su2_three_links_mean_eq_level_mul_member {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is) :
    ∃ (lev : ℝ) (v : SU2Group), 0 ≤ lev ∧ lev ≤ 38 / 100 ∧ ∀ y : SU2Group,
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V =
        lev * χ (v * y) := by
  obtain ⟨r, u, hr, hP⟩ := sidesPair_eq_level_mul hM β p is i0 V
  have hD := someE_weight_pos β p is V
  have hall : ∀ y : SU2Group,
      condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V =
      r / someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V *
        χ (u * y) := fun y ↦ by
    rw [condList_updPairing_eq hM3 β p is i0 V y, hP y, mul_div_right_comm]
  refine ⟨_, u, div_nonneg hr hD.le, ?_, hall⟩
  have h1 := su2_three_links_pairing_le_second hM hM3 hβ1 hβ2 p V hnd hlen hi0 u⁻¹
  rw [hall u⁻¹] at h1
  have h2 : χ (u * u⁻¹) = 2 := by
    have h := chi_mul_coords u u⁻¹
    rw [c0_inv, c1_inv, c2_inv, c3_inv] at h
    linarith only [h, coords_sq u]
  rw [h2] at h1
  linarith only [h1]

end Level

end

end Aperanton.LevelOfTheThreeSidesOfASquare4D
