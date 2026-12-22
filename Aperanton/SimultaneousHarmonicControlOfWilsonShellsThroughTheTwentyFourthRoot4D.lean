/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AWeightedExteriorComparisonForTheCentralWilsonResidual4D
import Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D

/-!
# A uniform harmonic approximation through the twenty-fourth root of the coupling

For every observation s through the reference radius t use a single
axial chart. First take t = u². Each of the two signed variables is
averaged over a stencil of radius u³. The normal varies with the
plane of the plaquette. The price of the two stencils is O(u⁻⁸).

Test the change in the interior with weight s⁴u⁸ on the source
and weight s³ on the mean square of the residual. The latter
is bounded at this weight by the harmonic diagonal and the entry
error times the square of the logarithmic mass. The link error
has size at most a constant times u⁹⁶/β². This is bounded even at
the last scale u⁴⁸ = β.

The term independent of s is determined up to order u⁻¹⁶ by
applying the same comparison at t itself. Integer square rounding
then gives a bound uniform over every pair of radii 1 ≤ s ≤ t.
-/

namespace Aperanton.SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (amplitude)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (edges)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (freeError projectionPrice)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw raw_nonneg)
open Aperanton.ContinuumO4Restoration4D Aperanton.Peristrophe

open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
  (Scale mark_nn)
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D (shift offsetTerm)
open Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D (smoothLoss)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D (fourthBound edgePrice)
open Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D (fourthSource)
open Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
  (entryPrice entry_growth energy_growth)
open Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D (allPlanes count3)
open Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D
  (through_sixteen scaled_planes sliceConstant sliceConstant_nn)
open Aperanton.LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D
  (linkBudget faceBudget shellBound logarithmic)
local notation "linPrice" => LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D.linear
open Aperanton.AWeightedCentralProjectionInTheConditionalWilsonCube4D
  (divergence centralPairPrice centralModelPrice expense mass curlCost common_sumCross)
open Aperanton.TheHarmonicDiagonalInTheMeanWilsonResidualPower4D
  (mass_positive residualPrice pairError sliced_shift)
open Aperanton.AWeightedExteriorComparisonForTheCentralWilsonResidual4D
  (coefficient toll refreshBound energy_error errorBound)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (offset_bound)
local notation "baseCost" => WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D.constant

set_option autoImplicit false
noncomputable section

variable {s t : ℕ} {β : ℝ}

private theorem inv48 (ht : 1 ≤ t) (hb : (t : ℝ) ^ 48 ≤ β) : Scale t (-48) β⁻¹ 1 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  refine ⟨ht',by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat]
  exact inv_anti₀ (by positivity) hb

def outer (t : ℕ) := t ^ 3
def reach (t : ℕ) := 16 * outer t

private theorem outer_scale (ht : 1 ≤ t) : Scale t 3 (outer t) 1 := by
  have h := (Scale.radius ht).pow 3
  rw [one_pow,one_mul] at h
  rw [outer,Nat.cast_pow]
  exact h

private theorem width_scale (ht : 1 ≤ t) : Scale t 3 (width (reach t)) 36 := by
  have h := (((outer_scale ht).left 16 (by norm_num)).left 2 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 4 by norm_num)).up 3 (by decide))
  unfold width reach
  push_cast
  rw [show (36 : ℝ) = 2 * (16 * 1) + 4 by norm_num]
  exact h

private theorem len_scale (ht : 1 ≤ t) :
    Scale t 3 (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width (reach t)))
      (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 36) := by
  unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
  push_cast
  exact ((width_scale ht).left 4 (by norm_num)).add ((Scale.fixed ht zero_le_one).up 3 (by decide))

private theorem flux_length (ht : 1 ≤ t) :
    Scale t 3 (lengthBound (width (reach t))) (lengthBound 36) := by
  unfold lengthBound
  push_cast
  exact ((width_scale ht).left 8 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 5 by norm_num)).up 3 (by decide))

private theorem flux_scale' (ht : 1 ≤ t) :
    Scale t 6 (fluxBound (width (reach t))) (fluxBound 36) :=
  (((flux_length ht).pow 2).left 9216 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)

private theorem div_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-42) (divCost β (width (reach t))) (divCost 1 36) := by
  have h := inv48 ht hb
  have h₁ := ((flux_scale' ht).left 2 (by norm_num)).mul h
  have h₂ := ((h.pow 2).left (128 / Real.exp 1 ^ 2) (by positivity)).up (-42) (by decide)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [show divCost β (width (reach t)) = 2 * fluxBound (width (reach t)) * β⁻¹ +
        128 / Real.exp 1 ^ 2 * (β⁻¹) ^ 2 by unfold divCost; field_simp,
      show divCost 1 36 = 2 * fluxBound 36 * 1 + 128 / Real.exp 1 ^ 2 * 1 ^ 2 by
        unfold divCost; ring]
  exact h₁.add h₂

private theorem cycle_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-42) (cycleCost β (width (reach t))) (cycleCost 1 36) := by
  have h : Scale t 6 (bianchiCost (width (reach t))) (bianchiCost 36) :=
    ((Scale.fixed ht (show (0 : ℝ) ≤ 1440 by norm_num)).up 6 (by decide)).add
      ((((len_scale ht).pow 2).left 16 (by norm_num)).left 596 (by norm_num))
  unfold cycleCost
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((h.left 4 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)).mul (inv48 ht hb))

private theorem product_nn : 0 ≤ productPrice := by
  unfold productPrice secondPrice
  positivity

private theorem remainder_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-42) (divPrice β (width (reach t))) (divPrice 1 36) := by
  have h := inv48 ht hb
  have hf : Scale t (-42) (fluxBound (width (reach t)) / β) (fluxBound 36 / 1) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact (flux_scale' ht).mul h
  have hb' : Scale t (-42) (markPrice * secondPrice / β ^ 2)
      (markPrice * secondPrice / 1 ^ 2) := by
    simp only [div_eq_mul_inv,← inv_pow,inv_one]
    exact ((h.pow 2).left _ (mul_nonneg mark_nn (by unfold secondPrice; positivity))).up _
      (by decide)
  have hg : Scale t (-42) (changePrice (width (reach t)) / β) (changePrice 36 / 1) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact ((((flux_length ht).pow 2).left 256 (by norm_num)).mul
      (Scale.fixed ht thirdBound_nn)).mul h
  have hq := div_nonneg product_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have ha : Scale t (-42) (divPrice β (width (reach t))) (divPrice 1 36) :=
    ((((hf.left _ mark_nn).add hb').add hg).add ((div_scale ht hb).left _ hq)).left 4
      (by norm_num)
  exact ha


theorem logarithm_square (hs : 1 ≤ s) :
    ((Nat.log 2 s : ℝ) + 1) ^ 2 + 2 ≤ 4 * s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 2
    · have he : s = 1 := by omega
      rw [he]
      norm_num
    have h₁ := ih (s/2) (by omega) (by omega)
    have h₂ : 2 * ((s / 2 : ℕ) : ℝ) ≤ s := by
      exact_mod_cast (show 2 * (s / 2) ≤ s by omega)
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ s by omega)]
    push_cast
    linarith only [h₁,h₂,sq_nonneg (Nat.log 2 (s / 2) : ℝ)]

private theorem mass_scale (ht : 1 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2) :
    Scale t 1 (mass s) (mass 2) := by
  have h₀ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (s : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hs
  have h₂ : (Nat.log 2 s : ℝ) + 1 ≤ 2 * t := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [logarithm_square h,h₁]
  refine ⟨h₀,(mass_positive _).le,(mass_positive _).le,?_⟩
  unfold mass logarithmic
  rw [show Nat.log 2 2 = 1 by decide,zpow_one]
  push_cast
  linarith only [h₀,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ faceBudget by unfold faceBudget shellBound; positivity)]

private theorem linear_scale (ht : 1 ≤ t) (hs : s ≤ t ^ 2) :
    Scale t 2 (linPrice s) (linPrice 2) := by
  have h₀ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (s : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hs
  have hc : 0 ≤ 3 * linkBudget := by unfold linkBudget shellBound; positivity
  unfold LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D.linear
  refine ⟨h₀,by positivity,by positivity,?_⟩
  rw [zpow_ofNat,mul_assoc (3 * linkBudget)]
  apply mul_le_mul_of_nonneg_left _ hc
  push_cast
  linarith only [one_le_pow₀ h₀ (n := 2),h₁]

private theorem shifted_scale (ht : 1 ≤ t) (hs : s ≤ t ^ 2) (a : ℕ) :
    Scale t 2 ((s + a : ℕ) : ℝ) ((1 + a : ℕ) : ℝ) := by
  push_cast
  have h : Scale t 2 s 1 :=
    ⟨by exact_mod_cast ht,by positivity,zero_le_one,by
      simpa using (Nat.cast_le (α := ℝ)).mpr hs⟩
  exact h.add ((Scale.fixed ht (Nat.cast_nonneg a)).up _ (by decide))

private theorem edges_scale (ht : 1 ≤ t) (hs : s ≤ t ^ 2) (a : ℕ) :
    Scale t 8 (edges (s + a)).card (edges (1 + a)).card := by
  rw [edges_count,edges_count]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  have h := (((shifted_scale ht hs a).left (↑(2 : ℕ)) (by norm_num)).add
    ((Scale.fixed ht (Nat.cast_nonneg 1)).up 2 (by decide))).pow 4
  simp only [Nat.cast_add] at h
  exact h.mul (Scale.fixed ht (Nat.cast_nonneg 4))


private theorem expense_scale (ht : 1 ≤ t) (hs : s ≤ t ^ 2) {x c : ℝ}
    (h : Scale t (-42) x c) : Scale t (-19) (expense s x) (expense 2 c) :=
  by
  have hm : Scale t ((-21:ℤ)*2) x c := by norm_num; exact h
  exact (linear_scale ht hs).mul (Scale.root (e := -21) hm)

theorem curl_scale (ht : 1 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-16) (curlCost β (reach t) s) (curlCost 1 16 2) := by
  have hc := mass_scale ht h hs
  have h₁ := hc.add ((Scale.fixed ht zero_le_one).up 1 (by decide))
  have h₂ := ((hc.mul (Scale.fixed ht (Real.sqrt_nonneg productPrice))).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 2 by norm_num)).up 1 (by decide))).add
      ((Scale.fixed ht (show 0 ≤ Real.sqrt productPrice + 2 by positivity)).up 1 (by decide))
  have hp := expense_scale ht hs (remainder_scale ht hb)
  have hd := expense_scale ht hs (div_scale ht hb)
  exact ((h₁.mul hp).add ((hd.mul h₂).div 2 (by norm_num))).up _ (by decide)

theorem central_scale (ht : 1 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-32) (centralModelPrice β (reach t) s) (centralModelPrice 1 16 2) := by
  have hf : Scale t (-32) (fourthPrice β) (fourthPrice 1) := by
    unfold fourthPrice
    rw [div_eq_mul_inv _ (β ^ 2),div_eq_mul_inv _ ((1 : ℝ) ^ 2),← inv_pow,← inv_pow,inv_one]
    exact (((inv48 ht hb).pow 2).left _ (by positivity)).up _ (by decide)
  have h₁ : Scale t (-38) (divergence β (reach t) s) (divergence 1 16 2) :=
    ((linear_scale ht hs).pow 2).mul (div_scale ht hb)
  have h₂ := ((Scale.fixed ht (show (0:ℝ) ≤ 1 by exact zero_le_one)).up 1
    (by decide)).add (mass_scale ht h hs)
  have h₃ : Scale t (-32) (centralPairPrice β (reach t) s) (centralPairPrice 1 16 2) := by
    unfold mass at h₂
    rw [←add_assoc,←add_assoc,one_add_one_eq_two] at h₂
    exact ((h₂.pow 2).mul h₁).up _ (by decide)
  exact (((h₃.left 9 (by norm_num)).add hf).div 32 (by norm_num))

def signPrice :=
  2 * smoothLoss 1 16 1 + (Real.sqrt sliceConstant + 2 * 64)

private theorem outer_cost (ht : 1 ≤ t) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-18) (allPlanes β (reach t) (outer t)) sliceConstant := by
  have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hK : 1 ≤ outer t := Nat.one_le_pow 3 _ ht
  have hK' : (outer t : ℝ) ^ 9 ≤ β := by
    rw [outer,Nat.cast_pow,←pow_mul]
    exact (pow_le_pow_right₀ h₁ (by decide : 3 * 9 ≤ 48)).trans hb
  have hn : 0 ≤ allPlanes β (reach t) (outer t) := by
    have hc := UniformFourthMomentOfTransportedPauliCurrentsOnACut4D.cutConstant_pos
    unfold allPlanes SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D.slicePrice
    unfold TheAxialFrameOnATransportedWilsonSlice4D.cutPrice
    unfold SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D.size3 fourthBound
    positivity
  refine ⟨h₁,hn,sliceConstant_nn,?_⟩
  rw [zpow_neg,zpow_ofNat,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have h := scaled_planes hK hK'
  rw [show (outer t : ℝ) ^ 6 = (t : ℝ) ^ 18 by rw [outer,Nat.cast_pow,←pow_mul]] at h
  exact h

theorem signed_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t (-8) (pairError β (reach t) (outer t)) signPrice := by
  have h : Scale t (-42) (projectionPrice β (width (reach t))) (projectionPrice 1 36) :=
    ((div_scale ht hb).left 32 (by norm_num)).add ((cycle_scale ht hb).left 128 (by norm_num))
  have hs : Scale t (-30) (smoothingCost (outer t) (projectionPrice β (width (reach t))))
      (smoothingCost 1 (projectionPrice 1 36)) := by
    unfold smoothingCost
    rw [Nat.cast_one]
    exact ((((outer_scale ht).pow 2).div 2 (by norm_num)).pow 2).mul h
  have hi : Scale t (-3) (outer t : ℝ)⁻¹ 1 := by
    refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
    rw [one_mul,zpow_neg,zpow_ofNat,outer,Nat.cast_pow]
  have hp : Scale t (-8) (64 / (outer t : ℝ) ^ 4) 64 := by
    rw [div_eq_mul_inv,←inv_pow]
    have hx := ((hi.pow 4).left 64 (by norm_num)).up (-8) (by decide)
    rwa [one_pow,mul_one] at hx
  have hl := (Scale.root (e := -9) (outer_cost ht hb)).up (-8) (by decide)
  exact (((Scale.root (e := -15) hs).left 2 (by norm_num)).up (-8) (by decide)).add
    (hl.add (hp.left 2 (by norm_num)))

private theorem coeff_scale (ht : 1 ≤ t) (h₀ : 1 ≤ s) (hs : s ≤ t ^ 2) :
    Scale t 3 (coefficient (mass s) (s + 1)) (coefficient (mass 2) (1 + 1)) := by
  have h := shifted_scale ht hs 3
  have he := (((h.left 8 (by norm_num)).add
    ((Scale.fixed ht zero_le_one).up 2 (by decide))).left 8 (by norm_num)).left 4 (by norm_num)
  exact (mass_scale ht h₀ hs).mul
    (((Scale.fixed ht (show (0 : ℝ) ≤ 24 by norm_num)).up 2 (by decide)).add he)

private theorem inner_scale (ht : 1 ≤ t) (hs : s ≤ t ^ 2) : Scale t 2 s 1 := by
  refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr hs

def linkPrice := coefficient (mass 2) (1 + 1) ^ 4 * edgePrice 16 1

def weight (s t : ℕ) := (s : ℝ) ^ 4 * (t : ℝ) ^ 8

private theorem link_scale (ht : 1 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2)
    (hb : (t : ℝ) ^ 48 ≤ β) :
    Scale t 0 (toll β (weight s t) ((s : ℝ)^3) s * (edgePrice (reach t) s / β ^ 4))
      linkPrice := by
  have h₁ : Scale t 32 (edgePrice (reach t) s) (edgePrice 16 1) :=
    (edges_scale ht hs 3).mul (((len_scale ht).pow 8).mul
      (Scale.fixed ht (show 0 ≤ fourthBound by unfold fourthBound; positivity)))
  have h₂ := ((((inner_scale ht hs).pow 10).mul ((Scale.radius ht).pow 32)).mul
    ((coeff_scale ht h hs).pow 4)).mul h₁
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  unfold linkPrice toll weight
  convert h₂.mul ((inv48 ht hb).pow 2) using 1
  · norm_num
  · field_simp
  · ring

private theorem scalar {a b : ℝ} (h : Scale t 0 a b) : a ≤ b := by
  simpa using h.bound

private theorem end_weight (ht : 1 ≤ t) (hs : s ≤ t ^ 2) :
    Scale t 16 (weight s t) 1 := by
  have h := ((inner_scale ht hs).pow 4).mul ((Scale.radius ht).pow 8)
  simp only [one_pow,one_mul] at h
  exact h

def diagonalPrice := 2 * entryPrice + mass 2 ^ 2 * signPrice

private theorem diagonal_scale (ht : 1 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2)
    (hb : (t : ℝ) ^ 48 ≤ β) :
    (s : ℝ) ^ 3 * residualPrice β (reach t) (outer t) s ≤ diagonalPrice := by
  have h₁ : (s : ℝ) ^ 3 * (2 * (entryPrice / (s : ℝ) ^ 4)) ≤ 2 * entryPrice := by
    rw [show (s : ℝ) ^ 3 * (2 * (entryPrice / (s : ℝ) ^ 4)) =
        2 * entryPrice / s by field_simp]
    exact div_le_self (by unfold entryPrice; positivity) (by exact_mod_cast h)
  have h₂ := ((inner_scale ht hs).pow 3).mul
    (((mass_scale ht h hs).pow 2).mul (signed_scale ht hb))
  norm_num at h₂
  rw [TheHarmonicDiagonalInTheMeanWilsonResidualPower4D.residualPrice,mul_add]
  exact add_le_add h₁ (scalar h₂)

def price := Real.sqrt (markPrice / 4 * centralModelPrice 1 16 2) +
  (fourthSource + 2 * ((3 / 8) * diagonalPrice + linkPrice))

theorem error_price (ht : 1 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2) (hb : (t : ℝ) ^ 48 ≤ β) :
    weight s t * errorBound β (weight s t) ((s : ℝ)^3) (reach t) (outer t) s ≤ price := by
  have hw : 0 < weight s t := by unfold weight; positivity
  have hr := Scale.root (e := -16)
    ((central_scale ht h hs hb).left _ (div_nonneg mark_nn (by norm_num : (0 : ℝ) ≤ 4)))
  have hm := scalar ((end_weight ht hs).mul hr)
  rw [one_mul] at hm
  rw [errorBound,mul_add,mul_div_cancel₀ _ hw.ne']
  refine add_le_add hm ?_
  unfold refreshBound
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_
    (scalar (link_scale ht h hs hb))) (by norm_num))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (diagonal_scale ht h hs hb) (by norm_num)

theorem chart_sizes {M : ℕ} (ht : 4 ≤ t) (hM : 36 * (t ^ 2) ^ 2 ≤ M) (hb : (t : ℝ) ^ 48 ≤ β) :
    width (reach t) ≤ M ∧ 1 ≤ outer t ∧ 2 * t ^ 2 + 14 * outer t + 1 ≤ reach t ∧
    32 * (count3 (outer t) : ℝ) ^ 3 ≤ β := by
  have ht' : 1 ≤ t := by omega
  have hk : 4 * t ^ 2 ≤ outer t := by
    rw [outer,pow_succ,mul_comm 4]
    exact Nat.mul_le_mul_left _ ht
  have hw : width (reach t) ≤ M := by
    have hi : 1 ≤ outer t := Nat.one_le_pow _ _ ht'
    have hl : outer t ≤ (t ^ 2) ^ 2 := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right ht' (by decide : 3 ≤ 2 * 2)
    unfold width reach
    omega
  have h₀ : 1 ≤ outer t := Nat.one_le_pow _ _ ht'
  refine ⟨hw,h₀,by unfold reach; omega,?_⟩
  have h₄ : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht'
  have hl : (lineLength (outer t) : ℝ) ≤ 5 * (t : ℝ) ^ 3 := by
    unfold lineLength outer
    push_cast
    linarith only [one_le_pow₀ h₁ (n := 3)]
  have hv : 32 * 5 ^ 9 ≤ (t : ℝ) ^ 21 :=
    le_trans (by norm_num : (32 : ℝ) * 5 ^ 9 ≤ 4 ^ 21)
      (pow_le_pow_left₀ (by norm_num) h₄ 21)
  unfold count3
  rw [Nat.cast_pow,←pow_mul,show (3:ℕ)*3 = 9 by decide]
  refine le_trans ?_ hb
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 9)
    (by norm_num : (0:ℝ)≤32)).trans ?_
  rw [mul_pow,←pow_mul,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hv (by positivity : 0≤(t:ℝ)^(3*9))).trans_eq (by ring)

def intermediate := price + (3/16) * (curlCost 1 16 2 + 2 * (entryPrice * signPrice))

variable {M m : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → SU2Group)

theorem with_offset (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 4 ≤ t) (h : 1 ≤ s) (hs : s ≤ t ^ 2)
    (hM : 36 * (t ^ 2) ^ 2 ≤ M) (hb : (t : ℝ) ^ 48 ≤ β) :
    weight s t *
      |β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s - offsetTerm M β (reach t)| ≤
        intermediate := by
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have ht' : 1 ≤ t := by omega
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have ht₂ : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht'
  have hw' : 0 < weight s t := by unfold weight; positivity
  let W := weight s t
  let A := β ^ 2 * raw β (Set.univ : Set Ω) s
  let B := sumCross M β (reach t) s
  let D := offsetTerm M β (reach t)
  have h₁ : W * |A - B| ≤ price :=
    (mul_le_mul_of_nonneg_left (energy_error he hm hp hw hk hr hc (by omega : s + 1 ≤ 2 * t ^ 2)
      h (show 0 < (s : ℝ) ^ 3 by positivity) hw') hw'.le).trans (error_price ht' h hs hb)
  let a := entryPrice / ((s : ℝ) ^ 4) * pairError β (reach t) (outer t)
  have h₂ : W * a ≤ entryPrice * signPrice := by
    have hi := ((Scale.radius ht').pow 8).mul (signed_scale ht' hb)
    norm_num at hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (scalar hi)
      (by unfold entryPrice; positivity))
    unfold W weight a
    exact le_of_eq (by field_simp)
  have h₃ : W * |B - kernelEnergy s - D| ≤
      (3/16) * (curlCost 1 16 2 + 2 * (entryPrice * signPrice)) := by
    have hi (p : CubeFace4D) : (index p).1 ∈ WeitzenbockLatticeGreenTent4D.boxZ4 (2*t^2) :=
      (WeitzenbockLatticeGreenTent4D.mem_boxZ4_iff _ _).mpr
        ((show WeitzenbockLatticeGreenTent4D.infNormZ4 (index p).1 ≤ 1 from
          offset_bound p).trans (by omega))
    have hsp (q p : CubeFace4D) (j : Fin 3) :
        |kernel s (index p) (index q)| * |shift β (chart (reach t) 0)
          (0 : Site4D (cube4 M)) j (index q) (index p)| ≤ a :=
      mul_le_mul ((le_div_iff₀ (by positivity : 0 < (s : ℝ) ^ 4)).mpr
        ((mul_comm _ _).trans_le (entry_growth s p q)))
        (sliced_shift he hm hp hw hk hr hc 0 j (hi q) (hi p))
        (abs_nonneg _) (div_nonneg (by unfold entryPrice; positivity) (by positivity))
    have hcomp : |B - kernelEnergy s - D| ≤ (3/16) * (curlCost β (reach t) s + 2 * a) :=
      common_sumCross he hm hp hw (by omega) hsp
    have hu := scalar ((end_weight ht' hs).mul (curl_scale ht' h hs hb))
    rw [one_mul] at hu
    refine (mul_le_mul_of_nonneg_left hcomp hw'.le).trans ?_
    change W * _ ≤ _
    rw [mul_left_comm W,mul_add W,mul_left_comm W]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hu (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (by norm_num)
  change W * |A - kernelEnergy s - D| ≤ _
  rw [show A - kernelEnergy s - D = A - B + (B - kernelEnergy s - D) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw'.le).trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₃

def endpoint := baseCost + (3/8) * entryPrice ^ 2

theorem at_radius (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hM : 12 * s ^ 2 ≤ M) (hb : (s : ℝ) ^ 24 ≤ β) :
    (s : ℝ) ^ 8 * |β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s| ≤ endpoint := by
  have hx : 0 ≤ β ^ 2 * raw β (Set.univ : Set Ω) s :=
    mul_nonneg (sq_nonneg _) (raw_nonneg β MeasurableSet.univ s)
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ (s : ℝ) ^ 8)).trans ?_
  rw [abs_of_nonneg hx,mul_add]
  exact add_le_add (through_sixteen he hm hs hM
    ((pow_le_pow_right₀ (by exact_mod_cast hs) (by decide : 16 ≤ 24)).trans hb)) (energy_growth s)

theorem common_bound (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 4 ≤ t) (hM : 36 * (t ^ 2) ^ 2 ≤ M) (hb : (t : ℝ) ^ 48 ≤ β) :
    (t : ℝ) ^ 16 * |offsetTerm M β (reach t)| ≤ intermediate + endpoint := by
  have ht' : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h := with_offset he hm ht ht' le_rfl hM hb
  have hx := at_radius (β := β) he hm ht' (by omega) (by rw [Nat.cast_pow,←pow_mul]; exact hb)
  rw [weight,Nat.cast_pow,←pow_mul,←pow_add] at h
  rw [Nat.cast_pow,←pow_mul] at hx
  let A := β ^ 2 * raw β (Set.univ : Set Ω) (t^2) - kernelEnergy (t^2)
  have h₁ := abs_sub_le (offsetTerm M β (reach t)) A 0
  rw [sub_zero,sub_zero,abs_sub_comm _ A] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (t : ℝ) ^ 16)).trans ?_
  rw [mul_add]
  exact add_le_add h hx

def price24 := 16 ^ 4 * (|endpoint| + (|intermediate| + |intermediate + endpoint|))

theorem price24_nn : 0 ≤ price24 := by unfold price24; positivity

theorem simultaneous (he : M = 2 * m) (hm : 2 ≤ m)
    (hs : 1 ≤ s) (hst : s ≤ t) (hM : 36 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s| ≤ price24 := by
  let X := β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s
  have lift (v : ℕ) (ht : t ≤ 16 * v) :
      (s : ℝ)^4 * (t : ℝ)^4 * |X| ≤ 16 ^ 4 * ((s : ℝ)^4 * (v : ℝ)^4 * |X|) := by
    have h : (t : ℝ) ≤ 16 * v := by exact_mod_cast ht
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h 4) (by positivity : 0 ≤ (s : ℝ)^4))
      (abs_nonneg X)).trans_eq ?_
    ring
  by_cases ht : t ≤ 16 * s
  · have hm' : 12 * s ^ 2 ≤ M := by
      have := Nat.pow_le_pow_left hst 2
      omega
    have hb' := (pow_le_pow_left₀ (Nat.cast_nonneg s)
      (Nat.cast_le.mpr hst : (s : ℝ) ≤ t) 24).trans hb
    refine (lift s ht).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [←pow_add]
    exact (at_radius he hm hs hm' hb').trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  let u := Nat.sqrt t
  have hu : u ^ 2 ≤ t := by rw [sq]; exact Nat.sqrt_le t
  have hl : t < (u + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt t
  have hu₀ : 4 ≤ u := by
    by_contra! h
    have := Nat.pow_le_pow_left (show u+1 ≤ 4 by omega) 2
    omega
  have ht' : t ≤ 16 * u ^ 2 := by
    have h := Nat.pow_le_pow_left (show u + 1 ≤ 4 * u by omega) 2
    rw [mul_pow] at h
    omega
  have hsu : s ≤ u ^ 2 := by omega
  have hm' : 36 * (u ^ 2) ^ 2 ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans hM
  have hb' : (u : ℝ)^48 ≤ β := by
    have h : (u : ℝ)^2 ≤ t := by exact_mod_cast hu
    rw [show 48 = 2 * 24 from rfl,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h _).trans hb
  let D := offsetTerm M β (reach u)
  have hx : |X| ≤ |X - D| + |D| := by simpa only [sub_zero] using abs_sub_le X D 0
  have ha := with_offset he hm hu₀ hs hsu hm' hb'
  have hd := common_bound he hm hu₀ hm' hb'
  have he' : weight s u ≤ (u : ℝ) ^ 16 := by
    have h : (s : ℝ) ≤ (u : ℝ)^2 := by exact_mod_cast hsu
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 4)
      (by positivity : 0 ≤ (u : ℝ)^8)).trans_eq (by ring)
  refine (lift _ ht').trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Nat.cast_pow,←pow_mul]
  refine le_trans (b := |intermediate| + |intermediate + endpoint|) ?_
    (le_add_of_nonneg_left (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left hx (by unfold weight; positivity : 0 ≤ weight s u)).trans ?_
  rw [mul_add]
  exact add_le_add (ha.trans (le_abs_self _)) (((mul_le_mul_of_nonneg_right he'
    (abs_nonneg D)).trans hd).trans (le_abs_self _))

end
end Aperanton.SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D
