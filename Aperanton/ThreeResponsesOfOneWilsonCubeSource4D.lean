/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D
import Aperanton.MicroscopicSourceOfTheSecondWilsonStiffness4D
import Aperanton.QuotientContinuumUniversality4D

/-!
# One microscopic cube source on the second Wilson step

On the matrix range take the actual one-parameter subgroup of each
Lie tangent. The signed defect, stiffness and thick annulus use the
same full-box mass. Use a single source increment for all three.
The increment is the inverse fourth power of the annulus radius.
-/
namespace Aperanton.ThreeResponsesOfOneWilsonCubeSource4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SignedSourcesOfTwoWilsonBlocks4D Aperanton.AnnulusCubeSourceThroughTwoWilsonBlocks4D
open Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D
open Aperanton.MicroscopicSourceOfTheSecondWilsonStiffness4D
open Aperanton.ContinuumO4Restoration4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClayYangMillsDefs
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.QuotientContinuumUniversality4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
theorem full_cube_log (l : ℕ) [NeZero l] (s : G → ℝ) (β a b t : ℝ) :
    logMass (boxFull4D (2 * l)) (boxFull4D l) s β a b (N := boxFull4D (4 * l))
      (plaqCubeCellField s 0) t =
    logMass (boxFull4D (2 * l)) (boxFull4D l) s β a b (N := cube4 (2 * (4 * l)))
      (plaqCubeCellField s 0) t := by
  have he (N K : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (K μ)] (h : N = K) :
      logMass (boxFull4D (2 * l)) (boxFull4D l) s β a b (N := N) (plaqCubeCellField s 0) t =
      logMass (boxFull4D (2 * l)) (boxFull4D l) s β a b (N := K) (plaqCubeCellField s 0) t := by
    subst K
    rfl
  apply he
  funext μ
  fin_cases μ <;> rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- The signed defect written with exactly the full logarithm used in the annulus. -/
theorem signed_cube_log (l : ℕ) [NeZero l] (s : G → ℝ) (β a b t : ℝ) :
    signedMass l s β a b (plaqCubeCellField s 0) (plaqCubeCellField s 0) t =
      2 * logMass (boxHalf4D (2 * l)) (boxHalf4D l) s β a b (N := boxHalf4D (4 * l))
        (plaqCubeCellField s 0) t -
      logMass (boxFull4D (2 * l)) (boxFull4D l) s β a b (N := cube4 (2 * (4 * l)))
        (plaqCubeCellField s 0) t := by
  unfold signedMass
  rw [full_cube_log]

theorem three_responses (D : IsCompactConnectedSimpleLieGroup G) (X : rangeTangent D)
    (l : ℕ) [NeZero l] (μ ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ)
    {R : ℕ} (hR : 0 < R) (W : Link4D (cube4 (2 * (4 * l))) → carrierRange D) :
    let s := matrixPlaq D
    let M := boxFull4D (2 * l)
    let L := boxFull4D l
    let φ := plaqCubeCellField s (N := cube4 (2 * (4 * l))) 0
    let T := simpleGroupOneParamRegular D X
    let K := coeff M L β a b φ T μ ν
    let A := signedMass l s β a b (plaqCubeCellField s 0) (plaqCubeCellField s 0)
    let g := annulusLog M L s β a b R W
    let q := (R : ℝ) ^ 4
    (∃ u ∈ Set.Ioo 0 q⁻¹, q * (K q⁻¹ - K 0) = coeffResponse M L β a b φ T μ ν u) ∧
    (q * (A q⁻¹ - swapDefect4D (carrierRange D) s β (4 * l)) - deriv A 0 ∈
      Set.Icc (-(q⁻¹ / 2)) q⁻¹) ∧
    |q ^ 2 * (g q⁻¹ - g 0) - q * annulusCondCentred (carrierRange D) s β
      (2 * (4 * l)) R (plaqCubeCellField s) 0 W| ≤ 1 / 2 := by
  intro s M L φ T K A g q
  have hs : Continuous s := continuous_matrixPlaq D
  have hq : 0 < q := by unfold q; positivity
  have hφ : Continuous φ := continuous_plaqCubeCellField hs 0
  have hb := abs_wilsonPlaq_le_and_one_pos (carrierRangeFaithfulCarrier D)
  have hu {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (U : Link4D N → carrierRange D) :
      |plaqCubeCellField s 0 U - 0| ≤ 1 := by
    rw [sub_zero]
    exact abs_plaqCubeCellField_le s hb.1 hb.2 0 U
  refine ⟨?_, ?_, annulus_scaled_window M L (carrierRangeFaithfulCarrier D) β a b hR W⟩
  · obtain ⟨u, hu', he⟩ :=
      coeff_change M L hs β a b hφ T μ ν (inv_pos.mpr hq)
    refine ⟨u, hu', ?_⟩
    unfold K
    rw [he, sub_zero, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  · have hw := signed_mass_window l hs hβ a b (continuous_plaqCubeCellField hs 0)
      (continuous_plaqCubeCellField hs 0) hu hu q⁻¹
    simp only [one_pow, one_mul] at hw
    let Y := A q⁻¹ - swapDefect4D (carrierRange D) s β (4 * l)
    have he : q * (Y - deriv A 0 * q⁻¹) = q * Y - deriv A 0 := by
      rw [mul_sub, ← mul_assoc, mul_comm q (deriv A 0), mul_assoc, mul_inv_cancel₀ hq.ne',
        mul_one]
    change q * Y - deriv A 0 ∈ _
    rw [← he]
    constructor
    · have ht : -(q⁻¹ / 2) = q * (-(q⁻¹ ^ 2 / 2)) := by field_simp
      rw [ht]
      exact mul_le_mul_of_nonneg_left hw.1 hq.le
    · have ht : q * q⁻¹ ^ 2 = q⁻¹ := by field_simp
      exact (mul_le_mul_of_nonneg_left hw.2 hq.le).trans ht.le

end
end Aperanton.ThreeResponsesOfOneWilsonCubeSource4D
