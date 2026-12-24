/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D
import Aperanton.LayerBlockSplit4D

/-!
# Wilson's law tilted by its time squares is the product of the laws of the slices

Namespace `Aperanton.WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The weighted squares of the closed tile `tileSquares` and `tileSum_tileSquares` (the module
`SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D`); the mean and the covariance
under Wilson's law tilted by a function, `torusTiltMean` (root 2298) and `torusTiltCov` (root
2309); the weight of the planes `planeBoltzmann4D`, the slice variables `sliceSplit` and the
weights `tempW`, `spatW` of the squares between two slices and of one slice (the modules
`BondMoveDecimation4D`, `SliceInsertionTrace4D`); Wilson's weight of a plane `wilsonP` (root 411);
the Haar measure of the links of a slice `sliceHaar3D`.

## What it proves

1. `wilsonBoltzmann4D_mul_exp_timeSquares`: on a torus `N μ = m μ * L` with `2 ≤ m μ`, for a
   class function `s` with `s u⁻¹ = s u`, Wilson's weight at the coupling `β` times the weight
   `exp (-β * tileSum (tileSquares timeInd s L))` of the tilt by the squares that hold the axis
   `0` is `planeBoltzmann4D (sliceWeight s β)`: Wilson's weight on the squares of the slices and
   `1` on the squares that hold the axis `0`.
2. `torusTiltMean_timeSquares`: the mean of any `Φ` under Wilson's law tilted so is the integral
   of `Φ` against that weight over the integral of the weight.
3. `integral_planeBoltzmann4D_sliceWeight_mul`: on `cons4 L0 Ms`, the integral of that weight
   times a function `f` of the slice at the time `0` is
   `(∫ spatW * f) * (∫ spatW) ^ (L0 - 1)` over the Haar measure of the links of one slice.
4. `torusTiltMean_timeSquares_slice`, `torusTiltCov_timeSquares_slice`: THE MEAN AND THE
   COVARIANCE OF FUNCTIONS OF THE SLICE AT THE TIME `0`, UNDER WILSON'S LAW ON THE TORUS TILTED BY
   THE TIME SQUARES WITH THE COEFFICIENT `-β`, ARE THEIR MEAN `sliceLawMean` AND THEIR COVARIANCE
   `sliceLawCov` UNDER THE LAW OF THE SLICE: the weight `spatW (wilsonP s β)` against
   `sliceHaar3D`, normalised.

## The row

Root 2325 bounds the variance of a combination of the copies of a function of the closed tile
under Wilson's law tilted by the sum of the copies of any continuous function of the closed
tile. With the tilt of this module that law is the product of the laws of the slices, so a
bound of root 2325 for functions of the slice at the time `0` is a bound under the law of one
slice.

## The constants

None: every statement is an equality. The power `L0 - 1` of statement 3 is the number of the
slices that the function does not read.

## The controls

With the indicator of all planes in the place of `timeInd` the weight of statement 1 is `1` and
the tilted law is the Haar measure of the links. At `β = 0` the two sides of statement 4 are
the mean of `f` under the Haar measure of the links of the slice.

## The field it works towards

The rest of the layer at the second rung of SU(2) (`hrest` of root 2405, premise 1 of the
end theorem of root 1594): the form of `torusTiltCov_combination_le` (root 2325) for the law of
the slice.

## The proofs

Statement 1: the sum of the copies of the weighted time squares is the sum of the squares that
hold the axis `0` (`tileSum_tileSquares`), and the exponential of a sum is the product.
Statement 3: in the slice variables the weight is the product over the times of the weights of
the slices, the squares between two slices having the weight `1`; the time-like links are
integrated out and the integral of a product over the times is the product of the integrals.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D

namespace Aperanton.WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D

noncomputable section

/-! ## Section 1. Two finite products -/

section Finite

/-- A product with one more factor at the index `i0`. -/
theorem prod_mul_at {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (i0 : ι) :
    ∏ t, (if t = i0 then a t * b t else a t) = (∏ t, a t) * b i0 := by
  have e : ∀ t, (if t = i0 then a t * b t else a t) = a t * (if t = i0 then b t else 1) := by
    intro t
    by_cases h : t = i0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_one]
  rw [Finset.prod_congr rfl fun t _ ↦ e t, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left (Finset.mem_univ i0)]

/-- The product of one number at the index `i0` and of another number at every other index. -/
theorem prod_ite_const {ι : Type*} [Fintype ι] [DecidableEq ι] (A Z : ℝ) (i0 : ι) :
    ∏ t : ι, (if t = i0 then A else Z) = A * Z ^ (Fintype.card ι - 1) := by
  have e2 : ∏ t ∈ Finset.univ.erase i0, (if t = i0 then A else Z) =
      ∏ _t ∈ Finset.univ.erase i0, Z :=
    Finset.prod_congr rfl fun t ht ↦ ite_eq_right (Finset.ne_of_mem_erase ht)
  rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ if t = i0 then A else Z) (Finset.mem_univ i0),
    ite_eq_left rfl, e2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ]

end Finite

/-! ## Section 2. The weight of the slices -/

section Weight

variable {G : Type*}

/-- The indicator of the planes that hold the axis `0`. -/
def timeInd (p : Plane4) : ℝ := if p.1.1 = 0 then 1 else 0

/-- Wilson's weight on the planes of the slices, and the weight `1` on the planes that hold the
axis `0`. -/
def sliceWeight (s : G → ℝ) (β : ℝ) : Plane4 → G → ℝ :=
  fun p g ↦ if p.1.1 = 0 then 1 else Real.exp (β * s g)

theorem sliceWeight_tempPlane (s : G → ℝ) (β : ℝ) (a : Fin 3) :
    sliceWeight s β (tempPlane a) = fun _ ↦ 1 := by
  have h : (tempPlane a).1.1 = 0 := rfl
  exact funext fun _ ↦ ite_eq_left h

theorem sliceWeight_spatPlane (s : G → ℝ) (β : ℝ) (ab : Plane3) :
    sliceWeight s β (spatPlane ab) = wilsonP s β (spatPlane ab) := by
  have h : (spatPlane ab).1.1 ≠ 0 := Fin.succ_ne_zero _
  exact funext fun _ ↦ ite_eq_right h

end Weight

/-! ## Section 3. Wilson's weight times the weight of the tilt -/

section Algebra

variable {G : Type*} [Group G]

/-- **WILSON'S WEIGHT TIMES THE WEIGHT OF THE TILT BY THE TIME SQUARES IS THE WEIGHT OF THE
SLICES.** -/
theorem wilsonBoltzmann4D_mul_exp_timeSquares {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, 2 ≤ m μ) {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U *
        Real.exp (-β * tileSum G m L (tileSquares timeInd s L) U) =
      planeBoltzmann4D G (sliceWeight s β) U := by
  rw [tileSum_tileSquares hN hm hs_conj hs_inv]
  unfold wilsonBoltzmann4D wilsonAction4D planeBoltzmann4D
  rw [← Real.exp_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases h : p.2.1.1 = 0
  · have e1 : timeInd p.2 = 1 := ite_eq_left h
    have e2 : sliceWeight s β p.2 (plaquetteHolonomy4D U p) = 1 := ite_eq_left h
    have e3 : β * s (plaquetteHolonomy4D U p) +
        -β * (1 * s (plaquetteHolonomy4D U p)) = 0 := by ring
    rw [e1, e2, e3, Real.exp_zero]
  · have e1 : timeInd p.2 = 0 := ite_eq_right h
    have e2 : sliceWeight s β p.2 (plaquetteHolonomy4D U p) =
        Real.exp (β * s (plaquetteHolonomy4D U p)) := ite_eq_right h
    rw [e1, e2]
    congr 1
    ring

/-- The weight of the squares of one slice under the weight of the slices is Wilson's. -/
theorem spatW_sliceWeight {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (s : G → ℝ) (β : ℝ)
    (V : Link3D Ms → G) :
    spatW G (sliceWeight s β) V = spatW G (wilsonP s β) V := by
  simp only [spatW, sliceWeight_spatPlane]

/-- The squares between two slices have the weight `1` under the weight of the slices. -/
theorem tempW_sliceWeight {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (s : G → ℝ) (β : ℝ)
    (τ : Site3D Ms → G) (V V' : Link3D Ms → G) :
    tempW G (sliceWeight s β) τ V V' = 1 := by
  simp only [tempW, sliceWeight_tempPlane, Finset.prod_const_one]

end Algebra

/-! ## Section 4. The tilted law and the law of the slice -/

section Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE MEAN UNDER WILSON'S LAW TILTED BY THE TIME SQUARES IS THE MEAN UNDER THE WEIGHT OF THE
SLICES.** -/
theorem torusTiltMean_timeSquares {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, 2 ≤ m μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (Φ : (Link4D N → G) → ℝ) :
    torusTiltMean G s β (tileSum G m L (tileSquares timeInd s L)) (-β) Φ =
      (∫ U, planeBoltzmann4D G (sliceWeight s β) U * Φ U ∂(linkHaar4D G N)) /
        ∫ U, planeBoltzmann4D G (sliceWeight s β) U ∂(linkHaar4D G N) := by
  have hZ : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  have h1 : ymExpect4D G s β N (fun U ↦ Φ U *
        Real.exp (-β * tileSum G m L (tileSquares timeInd s L) U)) =
      (∫ U, planeBoltzmann4D G (sliceWeight s β) U * Φ U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N := by
    unfold ymExpect4D
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change wilsonBoltzmann4D s β U *
        (Φ U * Real.exp (-β * tileSum G m L (tileSquares timeInd s L) U)) =
      planeBoltzmann4D G (sliceWeight s β) U * Φ U
    rw [← wilsonBoltzmann4D_mul_exp_timeSquares hN hm hs_conj hs_inv β U]
    ring
  have h2 : ymExpect4D G s β N (fun U ↦
        Real.exp (-β * tileSum G m L (tileSquares timeInd s L) U)) =
      (∫ U, planeBoltzmann4D G (sliceWeight s β) U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N := by
    unfold ymExpect4D
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact wilsonBoltzmann4D_mul_exp_timeSquares hN hm hs_conj hs_inv β U
  change ymExpect4D G s β N (fun U ↦ Φ U *
        Real.exp (-β * tileSum G m L (tileSquares timeInd s L) U)) /
      ymExpect4D G s β N (fun U ↦
        Real.exp (-β * tileSum G m L (tileSquares timeInd s L) U)) = _
  rw [h1, h2, div_div_div_eq, mul_comm (wilsonPartition4D G s β N), mul_div_mul_right _ _ hZ]

variable {L0 : ℕ} [NeZero L0] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- **THE INTEGRAL OF A FUNCTION OF ONE SLICE AGAINST THE WEIGHT OF THE SLICES**: the integral
against the law of that slice times the integral of the weight of each other slice. -/
theorem integral_planeBoltzmann4D_sliceWeight_mul (s : G → ℝ) (β : ℝ)
    (f : (Link3D Ms → G) → ℝ) :
    ∫ U, planeBoltzmann4D G (sliceWeight s β) U * f (sliceAt 0 U)
        ∂(linkHaar4D G (cons4 L0 Ms)) =
      (∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)) *
        (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) ^ (L0 - 1) := by
  obtain ⟨h, hh⟩ : ∃ h : ZMod L0 → (Link3D Ms → G) → ℝ, h = fun t V ↦
      if t = 0 then spatW G (wilsonP s β) V * f V else spatW G (wilsonP s β) V := ⟨_, rfl⟩
  have e : ∀ p : (ZMod L0 → Site3D Ms → G) × (ZMod L0 → Link3D Ms → G),
      planeBoltzmann4D G (sliceWeight s β) (sliceSplit G L0 Ms p) *
          f (sliceAt 0 (sliceSplit G L0 Ms p)) = ∏ t, h t (p.2 t) := by
    rintro ⟨T, S⟩
    rw [planeBoltzmann_sliceSplit, sliceAt_sliceSplit, hh]
    simp only [tempW_sliceWeight, one_mul, spatW_sliceWeight]
    exact (prod_mul_at (fun t ↦ spatW G (wilsonP s β) (S t)) (fun t ↦ f (S t)) 0).symm
  have hi : ∀ t : ZMod L0, ∫ V, h t V ∂(sliceHaar3D G Ms) =
      if t = 0 then ∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)
        else ∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) := by
    intro t
    rw [hh]
    by_cases ht : t = 0
    · simp only [ite_eq_left ht]
    · simp only [ite_eq_right ht]
  calc ∫ U, planeBoltzmann4D G (sliceWeight s β) U * f (sliceAt 0 U)
        ∂(linkHaar4D G (cons4 L0 Ms))
      = ∫ p, planeBoltzmann4D G (sliceWeight s β) (sliceSplit G L0 Ms p) *
            f (sliceAt 0 (sliceSplit G L0 Ms p))
          ∂((Measure.pi fun _ : ZMod L0 ↦ siteHaar3D G Ms).prod
            (Measure.pi fun _ : ZMod L0 ↦ sliceHaar3D G Ms)) :=
        ((measurePreserving_sliceSplit G L0 Ms).integral_comp'
          (fun U ↦ planeBoltzmann4D G (sliceWeight s β) U * f (sliceAt 0 U))).symm
    _ = ∫ p : (ZMod L0 → Site3D Ms → G) × (ZMod L0 → Link3D Ms → G), ∏ t, h t (p.2 t)
          ∂((Measure.pi fun _ : ZMod L0 ↦ siteHaar3D G Ms).prod
            (Measure.pi fun _ : ZMod L0 ↦ sliceHaar3D G Ms)) :=
        integral_congr_ae (Filter.Eventually.of_forall e)
    _ = ∫ S : ZMod L0 → Link3D Ms → G, ∏ t, h t (S t)
          ∂(Measure.pi fun _ : ZMod L0 ↦ sliceHaar3D G Ms) := by
        rw [integral_fun_snd (fun S : ZMod L0 → Link3D Ms → G ↦ ∏ t, h t (S t)),
          probReal_univ, one_smul]
    _ = ∏ t : ZMod L0, ∫ V, h t V ∂(sliceHaar3D G Ms) := integral_fintype_prod_eq_prod h
    _ = (∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)) *
          (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) ^ (L0 - 1) := by
        rw [Finset.prod_congr rfl fun t _ ↦ hi t, prod_ite_const, ZMod.card]

/-- The mean of a function of a slice under the law of the slice: Wilson's weight of the
squares of the slice against the Haar measure of its links, normalised. -/
def sliceLawMean (s : G → ℝ) (β : ℝ) (f : (Link3D Ms → G) → ℝ) : ℝ :=
  (∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)) /
    ∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)

/-- The covariance of two functions of a slice under the law of the slice. -/
def sliceLawCov (s : G → ℝ) (β : ℝ) (f g : (Link3D Ms → G) → ℝ) : ℝ :=
  sliceLawMean s β (fun V ↦ f V * g V) - sliceLawMean s β f * sliceLawMean s β g

/-- **THE MEAN OF A FUNCTION OF THE SLICE AT THE TIME `0` UNDER WILSON'S LAW TILTED BY THE TIME
SQUARES IS ITS MEAN UNDER THE LAW OF THE SLICE.** -/
theorem torusTiltMean_timeSquares_slice {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, cons4 L0 Ms μ = m μ * L) (hm : ∀ μ, 2 ≤ m μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (f : (Link3D Ms → G) → ℝ) :
    torusTiltMean G s β (tileSum G m L (tileSquares timeInd s L)) (-β)
        (fun U : Link4D (cons4 L0 Ms) → G ↦ f (sliceAt 0 U)) =
      sliceLawMean s β f := by
  have h1 : ∫ U, planeBoltzmann4D G (sliceWeight s β) U ∂(linkHaar4D G (cons4 L0 Ms)) =
      (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) *
        (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) ^ (L0 - 1) := by
    have h := integral_planeBoltzmann4D_sliceWeight_mul (L0 := L0) s β
      (fun _ : Link3D Ms → G ↦ (1 : ℝ))
    simp only [mul_one] at h
    exact h
  rw [torusTiltMean_timeSquares hN hm hs hs_conj hs_inv β,
    integral_planeBoltzmann4D_sliceWeight_mul s β f, h1]
  unfold sliceLawMean
  by_cases hZ : ∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms) = 0
  · rw [hZ, zero_mul, div_zero, div_zero]
  · exact mul_div_mul_right _ _ (pow_ne_zero _ hZ)

/-- **THE COVARIANCE OF TWO FUNCTIONS OF THE SLICE AT THE TIME `0` UNDER WILSON'S LAW TILTED BY
THE TIME SQUARES IS THEIR COVARIANCE UNDER THE LAW OF THE SLICE.** -/
theorem torusTiltCov_timeSquares_slice {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, cons4 L0 Ms μ = m μ * L) (hm : ∀ μ, 2 ≤ m μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (f g : (Link3D Ms → G) → ℝ) :
    torusTiltCov s β (tileSum G m L (tileSquares timeInd s L)) (-β)
        (fun U : Link4D (cons4 L0 Ms) → G ↦ f (sliceAt 0 U))
        (fun U : Link4D (cons4 L0 Ms) → G ↦ g (sliceAt 0 U)) =
      sliceLawCov s β f g := by
  change torusTiltMean G s β (tileSum G m L (tileSquares timeInd s L)) (-β)
        (fun U : Link4D (cons4 L0 Ms) → G ↦ f (sliceAt 0 U) * g (sliceAt 0 U)) -
      torusTiltMean G s β (tileSum G m L (tileSquares timeInd s L)) (-β)
          (fun U : Link4D (cons4 L0 Ms) → G ↦ f (sliceAt 0 U)) *
        torusTiltMean G s β (tileSum G m L (tileSquares timeInd s L)) (-β)
          (fun U : Link4D (cons4 L0 Ms) → G ↦ g (sliceAt 0 U)) =
      sliceLawMean s β (fun V ↦ f V * g V) - sliceLawMean s β f * sliceLawMean s β g
  rw [torusTiltMean_timeSquares_slice hN hm hs hs_conj hs_inv β (fun V ↦ f V * g V),
    torusTiltMean_timeSquares_slice hN hm hs hs_conj hs_inv β f,
    torusTiltMean_timeSquares_slice hN hm hs hs_conj hs_inv β g]

end Measure

end

end Aperanton.WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D
