/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
import Aperanton.AnOuterCoefficientOfTheLatticeProjection4D
import Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D

/-!
# A separated Wilson cube pair at every scale of a power window

A nonzero entry of the global two-form projection supplies a positive
lower bound for the sum of squares at some displacement in each
annulus. Transfer it to the Wilson covariance with the uniform chart
estimate. The lower bound is of order β^(-2) t^(-8), with t the
inner radius. It is independent of both the side and the center of
the pair.
-/

namespace Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D

open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (fourthPrice)
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
  (markPrice)
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D (productPrice)
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D (wickError)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.AnOuterCoefficientOfTheLatticeProjection4D
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M m t : ℕ} [NeZero M] {β : ℝ}

theorem pair_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    (t : ℝ) ^ 18 * cubePairCost β (reach t) (outer t) ≤ cubePairCost 1 6 1 := by
  have hf : Scale t (-36) (fourthPrice β) (fourthPrice 1) := by
    unfold fourthPrice
    rw [div_eq_mul_inv _ (β ^ 2),div_eq_mul_inv _ ((1 : ℝ) ^ 2),← inv_pow,← inv_pow,inv_one]
    exact (((Scale.inv ht hb).pow 2).left _ (by positivity)).up _ (by decide)
  have hw : Scale t (-36) (wickError β (reach t) (outer t)) (wickError 1 6 1) :=
    (((contact_scale ht hb).left 3 (by norm_num)).add (hf.left _ mark_nn)).div 4 (by norm_num)
  have h : Scale t (-18) (cubePairCost β (reach t) (outer t)) (cubePairCost 1 6 1) :=
    (Scale.root (e := -18) hw).add (((((Scale.root (e := -18) (free_scale ht hb)).mul
      (Scale.fixed ht (show 0 ≤ Real.sqrt productPrice + 2 by positivity))).up
          (-18) (by decide)).left 3
        (by norm_num)).div 8 (by norm_num))
  have hh := h.bound
  rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

theorem all_pairs (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) (z : Site4D (cube4 M))
    {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 18 *
      |β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x) - pairKernel x| ≤ cubePairCost 1 6 1 / 4 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := cube_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 18)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (pair_scale (by omega) hb) (by norm_num)

def pairFloor : ℝ := (3072 * shellPrice ^ 2)⁻¹

theorem pairFloor_pos : 0 < pairFloor := by
  have h := shellPrice_pos
  unfold pairFloor
  positivity

theorem kernel_lower (ht : 1 ≤ t) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      2 * pairFloor ≤ (t : ℝ) ^ 8 * pairKernel x := by
  obtain ⟨⟨x,l⟩,hx,hy,hp⟩ := outer_face ht
  refine ⟨x,hx,hy,?_⟩
  have h := pairKernel_entry x (planeTile plane01) (planeTile l)
  rw [plane_entry] at h
  have hq := pow_le_pow_left₀ zero_le_one hp 2
  rw [one_pow,mul_pow,sq_abs] at hq
  have hc := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (shellPrice * (t : ℝ) ^ 4) ^ 2 by positivity)
  have hd := shellPrice_pos
  unfold pairFloor
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  unfold centre at hq
  linarith only [hc,hq]

def start : ℕ := max 2 ⌈(cubePairCost 1 6 1 / 4) / pairFloor⌉₊

theorem start_ge : 2 ≤ start := le_max_left _ _

theorem pays (ht : start ≤ t) : cubePairCost 1 6 1 / 4 ≤ (t : ℝ) ^ 10 * pairFloor := by
  have hh : (cubePairCost 1 6 1 / 4) / pairFloor ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))
  have h : 1 ≤ (t : ℝ) := by exact_mod_cast ((show 1 ≤ 2 by decide).trans (start_ge.trans ht))
  exact (div_le_iff₀ pairFloor_pos).mp (hh.trans (le_self_pow₀ h (by decide)))

theorem separated (he : M = 2 * m) (hm : 2 ≤ m) (ht : start ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) :
    ∃ x : SiteZ4, t + 1 < infNormZ4 x ∧ infNormZ4 x ≤ 2 * t + 5 ∧
      ∀ z : Site4D (cube4 M),
        pairFloor ≤ (t : ℝ) ^ 8 * (β ^ 2 * cubeCubeCov G₂ χ β z (atSite z x)) := by
  have hh := start_ge.trans ht
  obtain ⟨x,hx,hy,hp⟩ := kernel_lower (by omega : 1 ≤ t)
  refine ⟨x,hx,hy,fun z ↦ ?_⟩
  have h := (all_pairs he hm hh hM hb z (x := x) (by omega)).trans (pays ht)
  rw [show (t : ℝ) ^ 18 = (t : ℝ) ^ 10 * (t : ℝ) ^ 8 by ring,mul_assoc] at h
  have he' := le_of_mul_le_mul_left h (by positivity : 0 < (t : ℝ) ^ 10)
  rw [← abs_of_nonneg (show 0 ≤ (t : ℝ) ^ 8 by positivity),← abs_mul,mul_sub] at he'
  linarith only [hp,(abs_le.mp he').1]

end
end Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D
