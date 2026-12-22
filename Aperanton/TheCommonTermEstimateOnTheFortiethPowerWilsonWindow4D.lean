/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D
import Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
import Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D

/-!
# Compare two Wilson shell energies on the fortieth-power window

Use an averaging radius of t⁴ for every observation from 1 to t.
The two-leg smoothing bound gives an error of order t⁻⁴ on each
signed pair. In the covariance with the marked cube this error
multiplies a harmonic entry of order s⁻⁴. All terms independent of
s are common to the two radii. The price of removing the curls and
refreshing the interior is of order t⁻⁸ uniformly.

Control the common term by taking s = t and using the upper bound
on the true conditional second moment there. This gives one estimate
of order (s t)⁻⁴ simultaneously throughout the window.

-/

namespace Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D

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
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D
  (shift expense curlCost common_sumCross offsetTerm)
open Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D
  (uniform_shift smoothLoss twoError squarePrice)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
  (coefficient fourthBound edgePrice toll)
open Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D
  (energy_error fourthSource refreshBound errorBound)
open Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D
  (modelPriceW twoPriceW harmonic_entry)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (power_window uniformConstant uniformConstant_pos)
open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D (offset_bound)

set_option autoImplicit false
noncomputable section


variable {s t : ℕ} {β : ℝ}

private theorem inv40 (ht : 1 ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) : Scale t (-40) β⁻¹ 1 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  refine ⟨ht',by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat]
  exact inv_anti₀ (by positivity) hb

def outer (t : ℕ) := t ^ 4
def reach (t : ℕ) := 6 * outer t

private theorem outer_scale (ht : 1 ≤ t) : Scale t 4 (outer t) 1 := by
  have h := (Scale.radius ht).pow 4
  rw [one_pow,one_mul] at h
  rw [outer,Nat.cast_pow]
  exact h

private theorem width_scale (ht : 1 ≤ t) : Scale t 4 (width (reach t)) 16 := by
  have h := (((outer_scale ht).left 6 (by norm_num)).left 2 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 4 by norm_num)).up 4 (by decide))
  unfold width reach
  push_cast
  rw [show (16 : ℝ) = 2 * (6 * 1) + 4 by norm_num]
  exact h

private theorem len_scale (ht : 1 ≤ t) :
    Scale t 4 (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width (reach t)))
      (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 16) := by
  unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
  push_cast
  exact ((width_scale ht).left 4 (by norm_num)).add ((Scale.fixed ht zero_le_one).up 4 (by decide))

private theorem flux_length (ht : 1 ≤ t) :
    Scale t 4 (lengthBound (width (reach t))) (lengthBound 16) := by
  unfold lengthBound
  push_cast
  exact ((width_scale ht).left 8 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 5 by norm_num)).up 4 (by decide))

private theorem flux_scale' (ht : 1 ≤ t) :
    Scale t 8 (fluxBound (width (reach t))) (fluxBound 16) :=
  (((flux_length ht).pow 2).left 9216 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)

private theorem div_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-32) (divCost β (width (reach t))) (divCost 1 16) := by
  have h := inv40 ht hb
  have h₁ := ((flux_scale' ht).left 2 (by norm_num)).mul h
  have h₂ := ((h.pow 2).left (128 / Real.exp 1 ^ 2) (by positivity)).up (-32) (by decide)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [show divCost β (width (reach t)) = 2 * fluxBound (width (reach t)) * β⁻¹ +
        128 / Real.exp 1 ^ 2 * (β⁻¹) ^ 2 by unfold divCost; field_simp,
      show divCost 1 16 = 2 * fluxBound 16 * 1 + 128 / Real.exp 1 ^ 2 * 1 ^ 2 by
        unfold divCost; ring]
  exact h₁.add h₂

private theorem cycle_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-32) (cycleCost β (width (reach t))) (cycleCost 1 16) := by
  have h : Scale t 8 (bianchiCost (width (reach t))) (bianchiCost 16) :=
    ((Scale.fixed ht (show (0 : ℝ) ≤ 1440 by norm_num)).up 8 (by decide)).add
      ((((len_scale ht).pow 2).left 16 (by norm_num)).left 596 (by norm_num))
  unfold cycleCost
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((h.left 4 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)).mul (inv40 ht hb))

private theorem product_nn : 0 ≤ productPrice := by
  unfold productPrice secondPrice
  positivity

private theorem remainder_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-32) (divPrice β (width (reach t))) (divPrice 1 16) := by
  have h := inv40 ht hb
  have hf : Scale t (-32) (fluxBound (width (reach t)) / β) (fluxBound 16 / 1) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact (flux_scale' ht).mul h
  have hb' : Scale t (-32) (markPrice * secondPrice / β ^ 2)
      (markPrice * secondPrice / 1 ^ 2) := by
    simp only [div_eq_mul_inv,← inv_pow,inv_one]
    exact ((h.pow 2).left _ (mul_nonneg mark_nn (by unfold secondPrice; positivity))).up _
      (by decide)
  have hg : Scale t (-32) (changePrice (width (reach t)) / β) (changePrice 16 / 1) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact ((((flux_length ht).pow 2).left 256 (by norm_num)).mul
      (Scale.fixed ht thirdBound_nn)).mul h
  have hq := div_nonneg product_nn (show (0 : ℝ) ≤ 4 by norm_num)
  have ha : Scale t (-32) (divPrice β (width (reach t))) (divPrice 1 16) :=
    ((((hf.left _ mark_nn).add hb').add hg).add ((div_scale ht hb).left _ hq)).left 4
      (by norm_num)
  exact ha

private theorem reciprocal (ht : 1 ≤ t) : Scale t (-4) (outer t : ℝ)⁻¹ 1 := by
  refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat,outer,Nat.cast_pow]

private theorem shifted_scale (ht : 1 ≤ t) (hs : s ≤ t) (a : ℕ) :
    Scale t 1 ((s + a : ℕ) : ℝ) ((1 + a : ℕ) : ℝ) := by
  push_cast
  have h : Scale t 1 s 1 :=
    ⟨by exact_mod_cast ht,by positivity,zero_le_one,by simpa using (Nat.cast_le (α := ℝ)).mpr hs⟩
  exact h.add ((Scale.fixed ht (Nat.cast_nonneg a)).up _ (by decide))

private theorem faces_scale (ht : 1 ≤ t) (hs : s ≤ t) :
    Scale t 4 (faces (s + 1)).card (faces (1 + 1)).card := by
  rw [faces_count,faces_count]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  have h := (((shifted_scale ht hs 1).left (↑(2 : ℕ)) (by norm_num)).add
    ((Scale.fixed ht (Nat.cast_nonneg 1)).up 1 (by decide))).pow 4
  simp only [Nat.cast_add] at h
  exact h.mul (Scale.fixed ht (Nat.cast_nonneg 6))

private theorem edges_scale (ht : 1 ≤ t) (hs : s ≤ t) (a : ℕ) :
    Scale t 4 (edges (s + a)).card (edges (1 + a)).card := by
  rw [edges_count,edges_count]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  have h := (((shifted_scale ht hs a).left (↑(2 : ℕ)) (by norm_num)).add
    ((Scale.fixed ht (Nat.cast_nonneg 1)).up 1 (by decide))).pow 4
  simp only [Nat.cast_add] at h
  exact h.mul (Scale.fixed ht (Nat.cast_nonneg 4))


private theorem amp_scale (ht : 1 ≤ t) (hs : s ≤ t) :
    Scale t 2 (amplitude (s + 1)) (amplitude (1 + 1)) := by
  have h := shifted_scale ht hs 1
  exact ((h.left 16 (by norm_num)).add ((Scale.fixed ht (show (0 : ℝ) ≤ 3 by norm_num)).up _
    (by decide))).mul (h.left 2 (by norm_num))

private theorem expense_scale (ht : 1 ≤ t) (hs : s ≤ t) {x c : ℝ} (h : Scale t (-32) x c) :
    Scale t (-10) (expense s x) (expense 1 c) := by
  rw [show (-32 : ℤ) = -16 * 2 by decide] at h
  exact (edges_scale ht hs 0).mul ((amp_scale ht hs).mul (Scale.root (e := -16) h))

theorem curl_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-8) (curlCost β (reach t) s) (curlCost 1 6 1) := by
  have hc := Scale.root (e := 2) (faces_scale ht hs)
  have h₁ := hc.add ((Scale.fixed ht zero_le_one).up 2 (by decide))
  have h₂ := ((hc.mul (Scale.fixed ht (Real.sqrt_nonneg productPrice))).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 2 by norm_num)).up 2 (by decide))).add
      ((Scale.fixed ht (show 0 ≤ Real.sqrt productPrice + 2 by positivity)).up 2 (by decide))
  have hp := expense_scale ht hs (remainder_scale ht hb)
  have hd := expense_scale ht hs (div_scale ht hb)
  exact (h₁.mul hp).add ((hd.mul h₂).div 2 (by norm_num))

theorem signed_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-4) (twoError β (reach t) (outer t)) (twoError 1 6 1) := by
  have h : Scale t (-32) (projectionPrice β (width (reach t))) (projectionPrice 1 16) :=
    ((div_scale ht hb).left 32 (by norm_num)).add ((cycle_scale ht hb).left 128 (by norm_num))
  have hs : Scale t (-16) (smoothingCost (outer t) (projectionPrice β (width (reach t))))
      (smoothingCost 1 (projectionPrice 1 16)) := by
    unfold smoothingCost
    rw [Nat.cast_one]
    exact ((((outer_scale ht).pow 2).div 2 (by norm_num)).pow 2).mul h
  have hl : Scale t (-4) (Real.sqrt lineConstant / (outer t : ℝ))
      (Real.sqrt lineConstant / (1 : ℕ)) := by
    simp only [div_eq_mul_inv,Nat.cast_one,inv_one]
    exact (reciprocal ht).left _ (Real.sqrt_nonneg _)
  have hp : Scale t (-4) (64 / (outer t : ℝ) ^ 4) (64 / ((1 : ℕ) : ℝ) ^ 4) := by
    simp only [Nat.cast_one,div_eq_mul_inv,←inv_pow,inv_one]
    exact (((reciprocal ht).pow 4).left 64 (by norm_num)).up _ (by decide)
  exact (((Scale.root (e := -8) hs).left 2 (by norm_num)).up (-4) (by decide)).add
    (hl.add (hp.left 2 (by norm_num)))

private theorem model_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-16) (modelPriceW β (reach t) s) (modelPriceW 1 6 1) := by
  have hf : Scale t (-16) (fourthPrice β) (fourthPrice 1) := by
    unfold fourthPrice
    rw [div_eq_mul_inv _ (β ^ 2),div_eq_mul_inv _ ((1 : ℝ) ^ 2),← inv_pow,← inv_pow,inv_one]
    exact (((inv40 ht hb).pow 2).left _ (by positivity)).up _ (by decide)
  have h₁ : Scale t (-20) (onePrice β (reach t) s) (onePrice 1 6 1) :=
    ((edges_scale ht hs 0).pow 2).mul (((amp_scale ht hs).pow 2).mul (div_scale ht hb))
  have h₂ : Scale t (-16) (twoPriceW β (reach t) s) (twoPriceW 1 6 1) :=
    ((faces_scale ht hs).mul h₁).left 4 (by norm_num)
  exact (((h₂.left 9 (by norm_num)).add hf).div 32 (by norm_num))

private theorem coeff_scale (ht : 1 ≤ t) (hs : s ≤ t) :
    Scale t 3 (coefficient (s + 1)) (coefficient (1 + 1)) := by
  have h := shifted_scale ht hs 3
  have he := (((h.left 8 (by norm_num)).add
    ((Scale.fixed ht zero_le_one).up 1 (by decide))).left 8 (by norm_num)).left 4 (by norm_num)
  exact (Scale.root (e := 2) (faces_scale ht hs)).mul
    (((Scale.fixed ht (show (0 : ℝ) ≤ 24 by norm_num)).up 1 (by decide)).add he)

private theorem refresh_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t 0 (refreshBound β ((t : ℝ) ^ 8) (reach t) (outer t) s)
      (refreshBound 1 1 6 1 1) := by
  have h₁ : Scale t 0 (squarePrice β (reach t) (outer t) s) (squarePrice 1 6 1 1) :=
    (Scale.fixed ht (show (0 : ℝ) ≤ 2 by norm_num)).add
      ((faces_scale ht hs).mul (signed_scale ht hb))
  have h₂ : Scale t 36 (edgePrice (reach t) s) (edgePrice 6 1) :=
    (edges_scale ht hs 3).mul (((len_scale ht).pow 8).mul
      (Scale.fixed ht (show 0 ≤ fourthBound by unfold fourthBound; positivity)))
  have hv : Scale t 8 ((t : ℝ) ^ 8) 1 := by
    have h := (Scale.radius ht).pow 8
    rwa [one_pow,one_mul] at h
  have h₃ : Scale t 0 (toll β ((t : ℝ) ^ 8) s * (edgePrice (reach t) s / β ^ 4))
      (toll 1 1 1 * (edgePrice 6 1 / 1 ^ 4)) := by
    have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
    have h := (((hv.pow 4).mul ((coeff_scale ht hs).pow 4)).mul h₂).mul ((inv40 ht hb).pow 2)
    unfold toll
    convert h using 1
    · norm_num
    · field_simp
    · ring
  have hl : 0 ≤ fourthSource := by unfold fourthSource fourthBound secondPrice; positivity
  exact (Scale.fixed ht hl).add (((h₁.left (3/8) (by norm_num)).add h₃).left 2 (by norm_num))

theorem error_scale (ht : 1 ≤ t) (hs : s ≤ t) (hb : (t : ℝ) ^ 40 ≤ β) :
    Scale t (-8) (errorBound β ((t : ℝ) ^ 8) (reach t) (outer t) s)
      (errorBound 1 1 6 1 1) := by
  have hi : Scale t (-8) ((t : ℝ) ^ 8)⁻¹ 1 := by
    refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
    rw [one_mul,zpow_neg,zpow_ofNat]
  have hm := Scale.root (e := -8)
    ((model_scale ht hs hb).left _ (div_nonneg mark_nn (by norm_num : (0 : ℝ) ≤ 4)))
  unfold errorBound
  rw [div_eq_mul_inv _ ((t : ℝ) ^ 8),div_eq_mul_inv _ (1 : ℝ),inv_one]
  exact hm.add ((refresh_scale ht hs hb).mul hi)

theorem chart_sizes {M : ℕ} (ht : 2 ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    width (reach t) ≤ M ∧ 1 ≤ outer t ∧ 2 * (4 * t) + 2 * outer t + 1 < reach t ∧
    32 * (lineLength (outer t) : ℝ) ^ 3 ≤ β := by
  have hk : 4 * t ≤ outer t := by
    have h : 4 ≤ t ^ 2 := (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_left ht 2)
    refine (Nat.mul_le_mul_right t h).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide : 2 + 1 ≤ 4)
  have hr : 2 * (4 * t) + 2 * outer t + 1 < reach t := by unfold reach; omega
  have hs : width (reach t) ≤ M := by unfold width reach; unfold outer at hk; unfold outer; omega
  have hc : 32 * (lineLength (outer t) : ℝ) ^ 3 ≤ β := by
    have h₂ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h₁ : (1 : ℝ) ≤ t := by linarith only [h₂]
    have hl : (lineLength (outer t) : ℝ) ≤ 5 * (t : ℝ) ^ 4 := by
      unfold lineLength outer
      push_cast
      linarith only [one_le_pow₀ h₁ (n := 4)]
    have hv : 4000 ≤ (t : ℝ) ^ 12 :=
      le_trans (by norm_num : (4000 : ℝ) ≤ 2 ^ 12) (pow_le_pow_left₀ (by norm_num) h₂ 12)
    refine le_trans ?_ ((pow_le_pow_right₀ h₁ (show 24 ≤ 40 by decide)).trans hb)
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3,
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (t : ℝ) ^ 12 by positivity)]
  exact ⟨hs,by omega,hr,hc⟩

def entryPrice : ℝ := 64 * 32 ^ 4

theorem entry_growth (s : ℕ) (p q : CubeFace4D) :
    (s : ℝ) ^ 4 * |kernel s (index p) (index q)| ≤ entryPrice := by
  by_cases hs : s < 16
  · have hh : (s : ℝ) ≤ 16 := by exact_mod_cast hs.le
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 4) (kernel_bound _ _ _)
      (abs_nonneg _) (by norm_num)).trans (by norm_num [entryPrice])
  let d := s / 16
  have hd : 1 ≤ d := by unfold d; omega
  have hx (p : CubeFace4D) : WeitzenbockLatticeGreenTent4D.infNormZ4 (index p).1 +
      8 * d + 1 < s := by
    have hp : WeitzenbockLatticeGreenTent4D.infNormZ4 (index p).1 ≤ 1 := offset_bound p
    unfold d
    omega
  have h : |kernel s (index p) (index q)| ≤ 64 / (d : ℝ) ^ 4 :=
    harmonic_entry hd (hx p) (hx q) (index p).2 (index q).2
  have hy : (s : ℝ) ≤ 32 * d := by
    exact_mod_cast (show s ≤ 32 * d by unfold d; omega)
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hy 4) h
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold entryPrice
  field_simp

theorem energy_growth (s : ℕ) :
    (s : ℝ) ^ 8 * |kernelEnergy s| ≤ (3/8) * entryPrice ^ 2 := by
  have h (q p : CubeFace4D) : (s : ℝ) ^ 8 * kernel s (index p) (index q) ^ 2 ≤ entryPrice ^ 2 := by
    have hx := pow_le_pow_left₀ (by positivity) (entry_growth s p q) 2
    rwa [mul_pow,sq_abs,←pow_mul] at hx
  have hq (q) : (s : ℝ) ^ 8 * ∑ p, kernel s (index p) (index q) ^ 2 ≤ 24 * entryPrice ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun p _ ↦ h q p)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
    norm_num
  have hp : 0 ≤ kernelEnergy s := by unfold kernelEnergy; positivity
  rw [abs_of_nonneg hp,kernelEnergy,mul_left_comm,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hq q)
    (by norm_num : (0 : ℝ) ≤ 1/1536)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  push_cast
  ring

theorem power_four {x c : ℝ} (h : Scale t (-4) x c) :
    (t : ℝ) ^ 4 * x ≤ c := by
  have hh := h.bound
  have ht := h.one
  rw [zpow_neg,zpow_ofNat,←div_eq_mul_inv] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

theorem power_eight {x c : ℝ} (h : Scale t (-8) x c) (hs : s ≤ t) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * x ≤ c := by
  have hh := h.bound
  have ht := h.one
  rw [zpow_neg,zpow_ofNat,←div_eq_mul_inv] at hh
  have hp : (s : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _
  have he : (s : ℝ) ^ 4 * (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 8 :=
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (t : ℝ) ^ 4)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right he h.nn).trans
    ((mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh))

def intermediate :=
  errorBound 1 1 6 1 1 + (3/16) * (curlCost 1 6 1 + 2 * (entryPrice * twoError 1 6 1))

variable {M m : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → SU2Group)

theorem with_offset (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 2 ≤ t) (hs : s ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s - offsetTerm M β (reach t)| ≤
        intermediate := by
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have ht' : 1 ≤ t := by omega
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  let W := (s : ℝ) ^ 4 * (t : ℝ) ^ 4
  have hw' : 0 ≤ W := by unfold W; positivity
  let A := β ^ 2 * raw β (Set.univ : Set Ω) s
  let B := sumCross M β (reach t) s
  let D := offsetTerm M β (reach t)
  have h₁ : W * |A - B| ≤ errorBound 1 1 6 1 1 :=
    (mul_le_mul_of_nonneg_left (energy_error he hm hp hw hk hr hc
      (show s + 1 ≤ 2 * (4*t) by omega) (show 0 < (t : ℝ) ^ 8 by positivity)) hw').trans
        (power_eight (error_scale ht' hs hb) hs)
  let a := 64 * 32 ^ 4 / ((s : ℝ) ^ 4) * twoError β (reach t) (outer t)
  have h₂ : W * (entryPrice / ((s : ℝ) ^ 4) * twoError β (reach t) (outer t)) ≤
      entryPrice * twoError 1 6 1 := by
    by_cases h : s = 0
    · simp only [h,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),zero_mul,W]
      exact mul_nonneg (by unfold entryPrice; positivity) (signed_scale ht' hb).ref
    refine le_trans (b := entryPrice * ((t : ℝ) ^ 4 * twoError β (reach t) (outer t))) ?_
      (mul_le_mul_of_nonneg_left (power_four (signed_scale ht' hb))
        (by unfold entryPrice; positivity))
    unfold W
    exact le_of_eq (by field_simp)
  have h₃ : W * |B - kernelEnergy s - D| ≤
      (3/16) * (curlCost 1 6 1 + 2 * (entryPrice * twoError 1 6 1)) := by
    by_cases h : s = 0
    · have h₀ : 0 ≤ curlCost 1 6 1 := (curl_scale ht' hs hb).ref
      have h₀' : 0 ≤ twoError 1 6 1 := (signed_scale ht' hb).ref
      simp only [W,h,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),zero_mul]
      unfold entryPrice
      positivity
    have hi (p : CubeFace4D) : (index p).1 ∈ WeitzenbockLatticeGreenTent4D.boxZ4 (2*(4*t)) :=
      (WeitzenbockLatticeGreenTent4D.mem_boxZ4_iff _ _).mpr
        ((show WeitzenbockLatticeGreenTent4D.infNormZ4 (index p).1 ≤ 1 from
          offset_bound p).trans (by omega))
    have hsp (q p : CubeFace4D) (j : Fin 3) :
        |kernel s (index p) (index q)| * |shift β (chart (reach t) 0)
          (0 : Site4D (cube4 M)) j (index q) (index p)| ≤ a :=
      mul_le_mul ((le_div_iff₀ (by positivity : 0 < (s : ℝ) ^ 4)).mpr
        ((mul_comm _ _).trans_le (entry_growth s p q)))
        (uniform_shift he hm hp hw hk hr hc 0 j (hi q) (hi p))
        (abs_nonneg _) (by positivity)
    have hcomp : |B - kernelEnergy s - D| ≤ (3/16) * (curlCost β (reach t) s + 2 * a) :=
      common_sumCross he hm hp hw (by omega) hsp
    refine (mul_le_mul_of_nonneg_left hcomp hw').trans ?_
    rw [mul_left_comm W,mul_add W,mul_left_comm W]
    exact mul_le_mul_of_nonneg_left (add_le_add (power_eight (curl_scale ht' hs hb) hs)
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (by norm_num)
  change W * |A - kernelEnergy s - D| ≤ _
  rw [show A - kernelEnergy s - D = A - B + (B - kernelEnergy s - D) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw').trans ?_
  rw [mul_add]
  exact add_le_add h₁ h₃

def combined := intermediate + uniformConstant + (3/8) * entryPrice ^ 2

theorem common_bound (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 2 ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    (t : ℝ) ^ 8 * |offsetTerm M β (reach t)| ≤ combined := by
  let X := β ^ 2 * raw β (Set.univ : Set Ω) t
  let Y := kernelEnergy t
  let D := offsetTerm M β (reach t)
  have hx : 0 ≤ X := mul_nonneg (sq_nonneg _) (raw_nonneg β MeasurableSet.univ t)
  have h₁ : (t : ℝ) ^ 8 * |X| ≤ uniformConstant := by
    rw [abs_of_nonneg hx]
    exact power_window he hm (by omega) (by omega) hb
  have h₂ : (t : ℝ) ^ 8 * |X - Y - D| ≤ intermediate := by
    rw [show (t : ℝ) ^ 8 = (t : ℝ) ^ 4 * t ^ 4 by ring]
    exact with_offset he hm ht le_rfl hM hb
  have h : |D| ≤ |X - Y - D| + (|X| + |Y|) := by
    have hl := abs_sub_le D (X - Y) 0
    rw [sub_zero,sub_zero,abs_sub_comm D] at hl
    exact hl.trans (add_le_add le_rfl (abs_sub _ _))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 8)).trans ?_
  rw [mul_add,mul_add,combined,add_assoc]
  exact add_le_add h₂ (add_le_add h₁ (energy_growth t))

def price40 := |intermediate| + |combined|

theorem price40_nn : 0 ≤ price40 := by unfold price40; positivity

theorem simultaneous (he : M = 2 * m) (hm : 2 ≤ m)
    (ht : 2 ≤ t) (hs : s ≤ t) (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s| ≤ price40 := by
  let X := β ^ 2 * raw β (Set.univ : Set Ω) s - kernelEnergy s
  let D := offsetTerm M β (reach t)
  have h : |X| ≤ |X - D| + |D| := by simpa only [sub_zero] using abs_sub_le X D 0
  have hp : (s : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _
  have he' : (s : ℝ) ^ 4 * (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 8 :=
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (t : ℝ) ^ 4)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (s : ℝ) ^ 4 * (t : ℝ) ^ 4)).trans ?_
  rw [mul_add]
  exact add_le_add ((with_offset he hm ht hs hM hb).trans (le_abs_self _))
    (((mul_le_mul_of_nonneg_right he' (abs_nonneg _)).trans
      (common_bound he hm ht hM hb)).trans (le_abs_self _))

end
end Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
