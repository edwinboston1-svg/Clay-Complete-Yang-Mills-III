/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D
import Aperanton.SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D

/-!
# The largest variance of the copies of a function of a tile, in the covariance form of the
# slice of SU(2)

Namespace
`Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The bound of the variance of a combination of the copies of a function of the closed tile under
the law of the slice, `sliceLawCov_tile_combination_le` (the module
`LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D`); the covariance
form `covW` of two functions under the weight of the slice of SU(2) (root 2356); the total of the
slice `halfTotal` with `halfTotal_pos` and `halfTotal_eq_integral_spatW`; the character
`charPlaq SU2Group su2FundRep` with `charPlaq_conj`, `charPlaq_inv`.

## What it proves

1. `integral_spatW_wilsonP_pos`: for a continuous `s`, the total weight of a slice at Wilson's
   weight is positive.
2. `sliceRawCov`, `sliceRawCov_eq`: the covariance form
   `(∫ W) * ∫ f g W - (∫ f W) * (∫ g W)` under the weight `W = spatW (wilsonP s β)` of the slice is
   `(∫ W) ^ 2` times the covariance `sliceLawCov` under the law of the slice.
3. `sliceRawCov_tile_combination_le`: THE SUM OF THE COPIES OF A FUNCTION OF THE CLOSED TILE HAS
   THE LARGEST VARIANCE FOR ONE TILE, IN THE COVARIANCE FORM: on a three-torus `Ms a = m3 a * L`
   with every `m3 a` even,
   `sliceRawCov (∑ t, ρ t * F (copy at t)) (the same) ≤ (∑ t, ρ t ^ 2) * ((number of tiles)⁻¹ *
   sliceRawCov (∑ t, F (copy at t)) (the same))`.
4. `covW_eq_sliceRawCov`, `covW_tile_combination_le`: the form `covW β` of root 2356 is
   `sliceRawCov` at the character of SU(2), and statement 3 holds for `covW β` at every `β`.

## The row

Roots 2356 to 2405 bound the covariances `covW β` of the characters of the walks of the slice
pair by pair. Statement 4 bounds the covariance form of ANY combination of the copies of one
function of a tile by the sum of the squares of its numbers times the variance for one tile of
the sum of the copies: the matrix of the covariances of the copies has its largest eigenvalue at
the constant numbers.

## The constants

`(number of tiles)⁻¹`, the tiles of the slice: `(m3 0) * (m3 1) * (m3 2)` of them.

## The controls

For the numbers `ρ t = 1` the two sides of statement 3 are equal.

## The field it works towards

The rest of the layer at the second rung of SU(2) (`hrest` of root 2405, premise 1 of the
end theorem of root 1594).

## The proofs

Statement 2: the total weight is positive, so the quotients of `sliceLawCov` clear. Statement 3:
`sliceLawCov_tile_combination_le` times the square of the total weight. Statement 4: the two
forms are the same expression.
-/

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (halfTotal)
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
  (halfTotal_pos)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (halfTotal_eq_integral_spatW)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (covW)
open Aperanton.WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D
open Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D

namespace Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D

noncomputable section

/-! ## Section 1. The covariance form under the weight of the slice -/

section Form

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The covariance form of two functions under the weight of the slice, not normalised:
`(∫ W) * ∫ f g W - (∫ f W) * (∫ g W)`. -/
def sliceRawCov (s : G → ℝ) (β : ℝ) (f g : (Link3D Ms → G) → ℝ) : ℝ :=
  (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) *
      ∫ V, f V * g V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) -
    (∫ V, f V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) *
      ∫ V, g V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)

end Form

section General

variable {G : Type*}

/-- The total weight of a slice at Wilson's weight is positive. -/
theorem integral_spatW_wilsonP_pos [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    0 < ∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) := by
  have h1 : 0 < halfTotal G Ms (wilsonP s β) :=
    halfTotal_pos G (fun _ ↦ Real.continuous_exp.comp (continuous_const.mul hs))
      fun _ _ ↦ Real.exp_pos _
  rwa [halfTotal_eq_integral_spatW G (M := Ms) (w := wilsonP s β)
    fun _ _ ↦ (Real.exp_pos _).le] at h1

/-- **THE COVARIANCE FORM IS THE SQUARE OF THE TOTAL WEIGHT TIMES THE COVARIANCE UNDER THE LAW OF
THE SLICE.** -/
theorem sliceRawCov_eq [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (f g : (Link3D Ms → G) → ℝ) :
    sliceRawCov s β f g =
      (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) ^ 2 * sliceLawCov s β f g := by
  have hZ : (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) ≠ 0 :=
    (integral_spatW_wilsonP_pos hs β).ne'
  have eA : ∫ V, f V * g V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) =
      ∫ V, spatW G (wilsonP s β) V * (f V * g V) ∂(sliceHaar3D G Ms) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
  have eB : ∫ V, f V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) =
      ∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
  have eC : ∫ V, g V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) =
      ∫ V, spatW G (wilsonP s β) V * g V ∂(sliceHaar3D G Ms) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
  change (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) *
        ∫ V, f V * g V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) -
      (∫ V, f V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) *
        ∫ V, g V * spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) =
    (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) ^ 2 *
      ((∫ V, spatW G (wilsonP s β) V * (f V * g V) ∂(sliceHaar3D G Ms)) /
          (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) -
        (∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)) /
            (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) *
          ((∫ V, spatW G (wilsonP s β) V * g V ∂(sliceHaar3D G Ms)) /
            ∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)))
  rw [eA, eB, eC]
  generalize (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) = Z at hZ ⊢
  generalize (∫ V, spatW G (wilsonP s β) V * (f V * g V) ∂(sliceHaar3D G Ms)) = A
  generalize (∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)) = B
  generalize (∫ V, spatW G (wilsonP s β) V * g V ∂(sliceHaar3D G Ms)) = C
  have hI : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(Z * A - B * C * (1 + Z * Z⁻¹))) * hI

/-- **THE SUM OF THE COPIES HAS THE LARGEST VARIANCE FOR ONE TILE, IN THE COVARIANCE FORM.** -/
theorem sliceRawCov_tile_combination_le [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Ms m3 n3 : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] [∀ a, NeZero (m3 a)] {L : ℕ}
    (hMs : ∀ a, Ms a = m3 a * L) (hm3 : ∀ a, m3 a = 2 * n3 a)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F : (Link3D Ms → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ V W : Link3D Ms → G, (∀ e, closedTileLink3 L e → V e = W e) → F V = F W)
    (ρ : (∀ a : Fin 3, ZMod (m3 a)) → ℝ) :
    sliceRawCov s β (fun V ↦ ∑ t, ρ t * F (tilePull3 L t V))
        (fun V ↦ ∑ t, ρ t * F (tilePull3 L t V)) ≤
      (∑ t, ρ t ^ 2) * ((Fintype.card (∀ a : Fin 3, ZMod (m3 a)) : ℝ)⁻¹ *
        sliceRawCov s β (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), F (tilePull3 L t V))
          (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), F (tilePull3 L t V))) := by
  rw [sliceRawCov_eq hs β, sliceRawCov_eq hs β]
  have h := sliceLawCov_tile_combination_le hMs hm3 hs hs_conj hs_inv β hF hF_loc ρ
  have h2 := mul_le_mul_of_nonneg_left h
    (sq_nonneg (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)))
  refine h2.trans (le_of_eq ?_)
  ring

end General

/-! ## Section 2. The covariance form of the slice of SU(2) -/

section SU2

local notation "χ" => charPlaq SU2Group su2FundRep

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The covariance form of root 2356 is the covariance form of the weight of the slice at the
character of SU(2). -/
theorem covW_eq_sliceRawCov (β : ℝ) (f g : (Link3D M → SU2Group) → ℝ) :
    covW β f g = sliceRawCov χ β f g := rfl

/-- **THE SUM OF THE COPIES HAS THE LARGEST VARIANCE FOR ONE TILE, FOR THE COVARIANCE FORM OF THE
SLICE OF SU(2).** -/
theorem covW_tile_combination_le {m3 n3 : Fin 3 → ℕ} [∀ a, NeZero (m3 a)] {L : ℕ}
    (hM : ∀ a, M a = m3 a * L) (hm3 : ∀ a, m3 a = 2 * n3 a) (β : ℝ)
    {F : (Link3D M → SU2Group) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ V W : Link3D M → SU2Group, (∀ e, closedTileLink3 L e → V e = W e) → F V = F W)
    (ρ : (∀ a : Fin 3, ZMod (m3 a)) → ℝ) :
    covW β (fun V ↦ ∑ t, ρ t * F (tilePull3 L t V))
        (fun V ↦ ∑ t, ρ t * F (tilePull3 L t V)) ≤
      (∑ t, ρ t ^ 2) * ((Fintype.card (∀ a : Fin 3, ZMod (m3 a)) : ℝ)⁻¹ *
        covW β (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), F (tilePull3 L t V))
          (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), F (tilePull3 L t V))) :=
  sliceRawCov_tile_combination_le hM hm3 (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep) β hF hF_loc ρ

end SU2

end

end Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D
