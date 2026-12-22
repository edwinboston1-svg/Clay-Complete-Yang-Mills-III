/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AbsorptionOfTheCubicWilsonErrorOnTheHarmonicAverage4D
import Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D
import Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D

/-!
# Uniform second moment for the Wilson shell through t¹⁶ ≤ β

On a slice of the harmonic stencil of radius K there are (4K+1)³
readings. The squared weights sum to order K⁻⁵. Combining the slices
in the normal direction costs (4K+1)⁴ for the fourth moment.
For β at least 32(4K+1)⁹ the resulting bound is C/K⁶.

Use an inner radius d between t/16 and t/8. Choose K to be the first
integer with K³ ≥ 64 d⁴. Its cube is at most 125 d⁴. This pays for
the signed fourth moment, for the chart errors at width 32K+4, and
for the error of order K⁶/β after absorbing the measured fourth moment.
In the sparse case
the residual cost is controlled by the cubic probability margin.
-/

namespace Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D
  (current_difference conjugate_distance reverse_current four_characters)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.PlaquetteFourthCumulant4D (plaqThrough planeOf_of_lt planeOf_of_gt
  exists_plaqThrough_eq unshiftSite4D)
open Aperanton.PlaquetteSliceCumulant4D (shiftSite4D_unshiftSite4D)

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells
  (weights_sum weights_nonneg kernel_sum weights_layer weights_bound)
local notation "wgt" => Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells.weights
open Aperanton.ConditionalVarianceShellDecomposition4D (torusInfDist_le_side)

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D (cutConstant cutConstant_pos)
open Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw raw_nonneg raw_excision cont unit_bound)
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
  (centred_measurable centred_bound)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (initial_second energy_decreasing prob prob_univ)
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D
  (count3 allPlanes size3 slicePrice sliced_outer)
open Aperanton.TheAxialFrameOnATransportedWilsonSlice4D (cutPrice price)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D (fourthBound)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (initial shellCost_bound)
open Aperanton.TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D
  (coefficient_nn)
open Aperanton.AbsorptionOfTheCubicWilsonErrorOnTheHarmonicAverage4D (scaled_fourth)
local notation "unitCost" =>
  TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D.coefficient 1 6
set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

local notation "δ" => pairDeficit su2FundRep
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ} {a b : ℝ}

variable {d t K : ℕ}

/-! ## An integer scale for the three-dimensional average -/

theorem radius_choice (hd : 1 ≤ d) :
    ∃ K : ℕ, 4 * d ≤ K ∧ 64 * d ^ 4 ≤ K ^ 3 ∧ K ^ 3 ≤ 125 * d ^ 4 := by
  have h : ∃ u : ℕ, 64 * d ^ 4 ≤ u ^ 3 :=
    ⟨64 * d ^ 4,Nat.le_self_pow (by decide) _⟩
  let K := Nat.find h
  have h₀ : 64 * d ^ 4 ≤ K ^ 3 := Nat.find_spec h
  have h₁ : 4 * d ≤ K := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right hd (by decide : 3 ≤ 4))).trans h₀
  refine ⟨K,h₁,h₀,?_⟩
  by_cases he : K ≤ 4
  · have hd' := Nat.pow_le_pow_left hd 4
    have hk := Nat.pow_le_pow_left he 3
    omega
  have h₂ : (K-1)^3 < 64 * d^4 := Nat.lt_of_not_ge
    (Nat.find_min h (show K-1 < Nat.find h by change K-1 < K; omega))
  have h₃ := Nat.pow_le_pow_left (show 4*K ≤ 5*(K-1) by omega) 3
  rw [mul_pow,mul_pow] at h₃
  omega

omit [NeZero M] in
theorem parameters (hd : 1 ≤ d) (hK : 4 * d ≤ K) (hk : K ^ 3 ≤ 125 * d ^ 4)
    (hl : 8 * d ≤ t) (hM : 12 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 16 ≤ β) :
    width (16 * K) ≤ M ∧ 32 * (count3 K : ℝ) ^ 3 ≤ β ∧
    (K : ℝ) ^ 9 ≤ β ∧ (K : ℝ) ^ 6 * (d : ℝ) ^ 8 ≤ β := by
  have hu : K ≤ 5 * d^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
    rw [mul_pow,←pow_mul]
    exact hk.trans (Nat.mul_le_mul_left 125 (Nat.pow_le_pow_right hd (by decide : 4 ≤ 2*3)))
  have hm : width (16*K) ≤ M := by
    have h := Nat.pow_le_pow_left hl 2
    have hh := Nat.pow_le_pow_left hd 2
    rw [mul_pow] at h
    unfold width
    omega
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (8:ℝ)^16 * (d:ℝ)^16 ≤ β := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : 8 * (d:ℝ) ≤ t) 16).trans hb
  have hk' : (K:ℝ)^3 ≤ 125 * (d:ℝ)^4 := by exact_mod_cast hk
  have hh : (lineLength K : ℝ) ≤ 5 * K := by
    exact_mod_cast (show lineLength K ≤ 5 * K by unfold lineLength; omega)
  have hc : (count3 K : ℝ) ≤ 15625 * (d:ℝ)^4 := by
    rw [count3,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hh 3).trans ?_
    rw [mul_pow]
    linarith only [hk']
  have ht : 32 * (count3 K : ℝ)^3 ≤ β := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 3)
      (by norm_num : (0:ℝ) ≤ 32)).trans (le_trans ?_ h₀)
    rw [mul_pow,←pow_mul,←mul_assoc]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hD (by decide : 4*3 ≤ 16))
      (by positivity) (by norm_num)
  refine ⟨hm,ht,?_,?_⟩
  · have hw : (K:ℝ)^3 ≤ count3 K := by
      rw [count3,Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show K ≤ lineLength K by unfold lineLength; omega)) _
    rw [show (9:ℕ) = 3 * 3 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hw 3).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 32)).trans ht)
  apply le_trans _ h₀
  have hf := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk' 2)
    (show 0 ≤ (d:ℝ)^8 by positivity)
  refine le_trans (le_of_eq ?_) (hf.trans ?_)
  · ring
  rw [mul_pow,←pow_mul,mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ## The sixth power from a slice -/

def sliceConstant := 8 * 64 ^ 4 *
  (5 ^ 16 * (256 * (13 * 145) ^ 4 * fourthBound) + 9 * (5 ^ 10 * cutConstant))

theorem sliceConstant_nn : 0 ≤ sliceConstant := by
  have := cutConstant_pos
  unfold sliceConstant fourthBound
  positivity

theorem scaled_planes (hk : 1 ≤ K) (hb : (K : ℝ) ^ 9 ≤ β) :
    (K : ℝ) ^ 6 * allPlanes β (16 * K) K ≤ sliceConstant := by
  have hx : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hp := lt_of_lt_of_le (by positivity) hb
  let A := price (width (16*K)) (12*K)
  have ha : 0 ≤ A := by unfold A price; positivity
  have hu : A ≤ 13 * 145 * (K : ℝ)^2 := by
    unfold A price width
    push_cast
    rw [show 13 * 145 * (K : ℝ)^2 = (13 * K) * (145 * K) by ring]
    exact mul_le_mul (by linarith only [hx]) (by linarith only [hx])
      (by positivity) (by positivity)
  have hd : (K : ℝ)^6 * A^4 / β^2 ≤ (13 * 145)^4 := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hu 4)
      (show 0 ≤ (K:ℝ)^6 by positivity)).trans ?_
    rw [show (K:ℝ)^6 * (13 * 145 * (K:ℝ)^2)^4 = (13 * 145)^4 * (K:ℝ)^14 by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (pow_le_pow_right₀ hx (by decide : 14 ≤ 18)).trans ?_
    rw [show (18:ℕ) = 9 * 2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hb 2
  let z := (lineLength K : ℝ) / K
  have hz : 0 ≤ z := by unfold z; positivity
  have hl : z ≤ 5 := by
    unfold z
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show lineLength K ≤ 5 * K by unfold lineLength; omega)
  have hc := cutConstant_pos
  have hm : 0 ≤ fourthBound := by unfold fourthBound; positivity
  calc
    (K : ℝ)^6 * allPlanes β (16*K) K = 8 * 64 ^ 4 *
        (z^16 * (256 * ((K : ℝ)^6 * A^4 / β^2) * fourthBound) + 9 * (z^10 * cutConstant)) := by
      unfold allPlanes slicePrice cutPrice size3 count3 z A
      rw [Nat.cast_pow]
      field_simp
    _ ≤ _ := by
      unfold sliceConstant
      gcongr

theorem scaled_power (hd : 1 ≤ d) (h : 4 * d ≤ K) (hk : 64 * d ^ 4 ≤ K ^ 3)
    (hb : (K : ℝ) ^ 9 ≤ β) :
    (d : ℝ) ^ 8 * allPlanes β (16 * K) K ≤ sliceConstant := by
  have hh : 1 ≤ K := by omega
  have hu : (d:ℝ)^4 ≤ (K:ℝ)^3 := by exact_mod_cast (show d^4 ≤ K^3 by omega)
  have hc := cutConstant_pos
  have hm : 0 ≤ fourthBound := by unfold fourthBound; positivity
  have hp : 0 ≤ allPlanes β (16*K) K := by
    unfold allPlanes slicePrice cutPrice size3
    positivity
  rw [show (8:ℕ) = 4 * 2 by decide,pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) hp).trans ?_
  rw [←pow_mul]
  exact scaled_planes hh hb


theorem scaled_shell (hd : 1 ≤ d) (hk : 4 * d ≤ K) (hb : (K : ℝ) ^ 6 * (d : ℝ) ^ 8 ≤ β) :
    (d : ℝ) ^ 8 * shellCost β (16 * K) d ≤ 16 ^ 6 * spatialConstant := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hu := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk') (one_le_pow₀ hd')).trans hb
  have h₀ := shellCost_bound (by omega : 1 ≤ 16*K) (by omega : d ≤ 16*K) hu
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hu)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₀
  linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (d:ℝ)^8 by positivity),
    mul_le_mul_of_nonneg_right hb spatialConstant_nn]

def fourthCost := 4 * sliceConstant + 289 * 64 ^ 2 + 2014209 * 256 * unitCost

def amount :=
  2 * (16 ^ 6 * spatialConstant) + (9 / 32) * fourthCost

def constant := max (7 ^ 8 * (16 / Real.exp 1 ^ 2)) (16 ^ 8 * amount)

theorem constant_pos : 0 < constant := lt_of_lt_of_le (by positivity) (le_max_left _ _)
theorem inner_power (he : M = 2 * m) (hm : 2 ≤ m) (hd : 1 ≤ d) (h : 4 * d ≤ K)
    (hM : width (16 * K) ≤ M) (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β)
    (hk : 64 * d ^ 4 ≤ K ^ 3) (hβ : (K : ℝ) ^ 9 ≤ β) (hb : (K : ℝ) ^ 6 * (d : ℝ) ^ 8 ≤ β)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    (d : ℝ) ^ 8 * fourth β (averaged (16 * K) d z j p) ≤
      fourthCost := by
  have hk' : 1 ≤ K := by omega
  have hp := lt_of_lt_of_le (by positivity) hβ
  have hu := sliced_outer he hm hp hM hd hk' (by omega) ht z j p
  have h₀ := scaled_fourth he hm ((one_le_pow₀ (by exact_mod_cast hk')).trans hβ)
    hM hd h (by omega) z j p
  have hf : (d:ℝ)^8 * (64 / (d:ℝ)^4)^2 = 64 ^ 2 := by field_simp
  have hh : (d:ℝ)^8 * ((K:ℝ)^4 * (((16*K:ℕ):ℝ)^2 * unitCost / β)) ≤ 256 * unitCost := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hp,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hb
      (coefficient_nn (by norm_num : (0:ℝ) < 1) 6)]
  have h₁ := (mul_le_mul_of_nonneg_left hu (show 0 ≤ (d:ℝ)^8 by positivity)).trans
    (scaled_power hd h hk hβ)
  unfold fourthCost
  linarith only [h₁,hf,hh,
    mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (d:ℝ)^8 by positivity)]

theorem joint_estimate (he : M = 2 * m) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hM : 12 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 16 ≤ β) (hl : 8 * d ≤ t) (hu : t ≤ 16 * d) :
    (d : ℝ) ^ 8 * (β ^ 2 * raw β (Set.univ : Set Ω) t) ≤ amount := by
  obtain ⟨K,hK,hk,hw⟩ := radius_choice hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := parameters hd hK hw hl hM hb
  have hk' : 1 ≤ K := by omega
  have hp := lt_of_lt_of_le (by positivity) h₂
  have hf : (d:ℝ)^8 * (β ^ 2 * fourthSum M β (16*K) d) ≤
      72 * fourthCost := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun p _ ↦
      Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
        inner_power he hm hd hK h₀ h₁ hk h₂ h₃ 0 j p))
    simp only [TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth,
      Finset.sum_const,Finset.card_univ,card_cubeFace4D,Fintype.card_fin,
      nsmul_eq_mul,←Finset.mul_sum] at hh
    push_cast at hh
    exact hh.trans_eq (by ring)
  have hr := raw_spatial he hm hp h₀ hd (by omega : 2 * d + 1 < t) (by omega)
  unfold amount
  linarith only [hf,scaled_shell hd hK h₃,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (d:ℝ)^8 by positivity)]

theorem through_sixteen (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hM : 12 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 16 ≤ β) :
    (t : ℝ) ^ 8 * (β ^ 2 * raw β (Set.univ : Set Ω) t) ≤ constant := by
  have hp := lt_of_lt_of_le (by positivity) hb
  by_cases hs : t ≤ 7
  · have hx : (t : ℝ) ≤ 7 := by exact_mod_cast hs
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 8) (initial he hm hp t)
      (mul_nonneg (sq_nonneg _) (raw_nonneg β MeasurableSet.univ t)) (by positivity)
  let d := t / 8
  have hd : 1 ≤ d := by unfold d; omega
  have hl : 8 * d ≤ t := by unfold d; omega
  have hu : t ≤ 16 * d := by unfold d; omega
  have hv : (t:ℝ) ≤ 16 * d := by exact_mod_cast hu
  have ha := joint_estimate he hm hd hM hb hl hu
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 8)
    (mul_nonneg (sq_nonneg _) (raw_nonneg β MeasurableSet.univ t))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem restricted (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hM : 12 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 16 ≤ β)
    {E : Set Ω} (hE : IsOpen E) (hp : 1 / 2 ≤ prob χ β E) (hq : β ^ 3 * prob χ β Eᶜ ≤ 1) :
    (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) ≤ 2 * (constant + 4) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu := (pow_le_pow_right₀ ht' (show 8 ≤ 16 by decide)).trans hb
  have hh := raw_excision β hE (by linarith only [hp]) ht
  have hz := raw_nonneg β hE.measurableSet t
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp hh).1
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) 8) (sq_nonneg β))
  have ha := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg β)
      (FirstRetainedContributionToTheWilsonShellGains4D.prob_nn β Eᶜ))
  have hx := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) by positivity)
  linarith only [hx,ha,hd,hq,through_sixteen he hm ht hM hb]

end
end Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D
