/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
import Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D

/-!
# A displaced cube against the Wilson residual of an enclosing ball

Fit the ball of radius s about a displaced cube inside the ball of
radius t about the origin. In the pairing with the outer conditional
mean one may first condition the displaced cube on its own exterior.
The two-ball bound then costs a product of two second moments to the
one-half power. No separation between the two centres is required.

At t⁴⁰ ≤ β apply the source-weighted interior refresh to the displaced
cube. The resulting estimate is on the whole sum of marked residual
squares, with signs retained.

-/

namespace Aperanton.TwoOverlappingWilsonBallsAndTheDisplacedCubeSource4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw raw_full shell shell_eq shell_continuous raw_nonneg)
open Aperanton.NestedBallConditionalTowerLaw4D (ballCondExpect_congr_exterior)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D (source_at_sum)
open Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D
  (fourthSource fourth_mark pairing_error errorBound)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
  (average_fourth fourthBound)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (power_window uniformConstant uniformConstant_pos)
open Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
  (reach chart_sizes error_scale power_eight)
open Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (tile)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ}

variable {s t : ℕ} {y : Site4D (cube4 M)}

def atCube (β : ℝ) (y : S) (U : Ω) := β * (cube y U - mean β (cube y))

def atShell (β : ℝ) (s : ℕ) (y : S) (U : Ω) :=
  average β s y (cube y) U - mean β (cube y)

theorem atShell_cont (β : ℝ) (s : ℕ) (y : S) : Continuous (atShell β s y) :=
  (avg_cont _ _ _ (cube y).continuous).sub continuous_const

theorem atShell_shift (β : ℝ) (s : ℕ) (y : S) (U : Ω) :
    atShell β s y (shiftConfig y U) = shell M β s U := by
  have hh := ballCondExpect_shift_site G₂ χ β (r := s) 0 y (plaqCubeCellField χ)
    (plaqCubeCellField_shift χ) U
  rw [zero_add] at hh
  rw [atShell,mean,full β (cube y).continuous,shell_eq]
  exact congrArg₂ (· - ·) hh
    (ymExpect4D_site_const (G := G₂) χ β (plaqCubeCellField χ) (plaqCubeCellField_shift χ) y)

theorem shifted_shell_cost (β : ℝ) (s : ℕ) (y : S) :
    SqCost β (raw β (Set.univ : Set Ω) s) (atShell β s y) := by
  refine ⟨atShell_cont ..,le_of_eq ?_⟩
  rw [full β (show Continuous (fun U ↦ atShell β s y U ^ 2) from (atShell_cont β s y).pow 2),
    ← ymExpect4D_shiftConfig (G := G₂) χ β y (fun U ↦ atShell β s y U ^ 2)]
  simp_rw [atShell_shift]
  exact raw_full M β s

theorem atCube_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (y : S) :
    SqCost β (markPrice / 4) (atCube β y) := by
  have h := (SqCost.sum Finset.univ (X := fun p ↦ mark β (tile y p))
    (fun p _ ↦ mark_cost he hm hb _)).smul (-(48 : ℝ)⁻¹)
  rw [Finset.card_univ,card_cubeFace4D] at h
  rw [show atCube β y = _ from funext (source_at_sum β y)]
  exact h.mono (le_of_eq (by push_cast; ring))

theorem atCube_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (y : S) :
    (∫ U, atCube β y U ^ 4 ∂law M β) ≤ fourthSource := by
  have h := average_fourth hb (fun _ : CubeFace4D ↦ (48 : ℝ)⁻¹) (fun _ ↦ by norm_num)
    (fun p ↦ mark β (tile y p)) (fun p ↦ mark_cont _ _) (fun p ↦ fourth_mark he hm hb _)
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul] at h
  simp only [← Finset.mul_sum] at h
  simp only [atCube,source_at_sum,neg_mul,Even.neg_pow (by norm_num : Even 4)]
  refine h.trans ?_
  have hp : 0 ≤ fourthSource := by unfold fourthSource fourthBound; positivity
  norm_num
  linarith only [hp]

theorem displaced_shell_pair (β : ℝ) (hy : torusInfDist M 0 y + s ≤ t) :
    dot β (atCube β y) (fun U ↦ β * shell M β t U) =
      dot β (fun U ↦ β * atShell β s y U) (fun U ↦ β * shell M β t U) := by
  let X := cube y
  let H := shell M β t
  have hH := shell_continuous M β t
  have hext (U V : Ω) (h : Agree s y U V) : H U = H V := by
    have h' : Agree t 0 U V := by
      intro e he
      refine h e fun h₀ ↦ he ((torusInfDist_triangle 0 y e.1).trans ?_)
      exact (Nat.add_le_add_left h₀ _).trans hy
    unfold H
    rw [shell_eq,shell_eq,ballCondExpect_congr_exterior G₂ χ β (0 : S)
      (plaqCubeCellField χ 0) h']
  have hdlr : dot β H X = dot β H (average β s y X) := by
    unfold dot
    rw [full β (show Continuous (fun U ↦ H U * X U) from hH.mul X.continuous),
      full β (show Continuous (fun U ↦ H U * average β s y X U) from
        hH.mul (avg_cont _ _ _ X.continuous))]
    exact ymExpect4D_mul_ballCondExpect_eq G₂ (continuous_charPlaq G₂ su2FundRep)
      β (r := s) y hH X.continuous hext
  have hd : dot β H (fun U ↦ X U - mean β X) = dot β H (atShell β s y) := by
    rw [dot_sub_right hH X.continuous continuous_const,hdlr,
      ← dot_sub_right hH (avg_cont _ _ _ X.continuous) continuous_const]
    rfl
  have hz (Y : Ω → ℝ) : dot β (fun U ↦ β * Y U) (fun U ↦ β * H U) =
      β ^ 2 * dot β H Y := by
    rw [dot,dot,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by ring)
  exact (hz (fun U ↦ X U - mean β X)).trans
    ((congrArg (β ^ 2 * ·) hd).trans (hz (atShell β s y)).symm)

theorem inside_pair (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hy : torusInfDist M 0 y + s ≤ t) (hM : t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) *
      |dot β (atCube β y) (fun U ↦ β * shell M β t U)| ≤ uniformConstant := by
  have hst : s ≤ t := by omega
  have ht : 1 ≤ t := hs.trans hst
  have h₁ := power_window he hm hs ((Nat.pow_le_pow_left hst 4).trans hM)
    ((pow_le_pow_left₀ (Nat.cast_nonneg s) (by exact_mod_cast hst : (s : ℝ) ≤ t) 40).trans hb)
  have h₂ := power_window he hm ht hM hb
  have hc : SqCost β (raw β (Set.univ : Set Ω) t) (shell M β t) :=
    ⟨shell_continuous .., le_of_eq (by
      rw [full β (show Continuous (fun U ↦ shell M β t U ^ 2) from
        (shell_continuous M β t).pow 2),raw_full])⟩
  rw [displaced_shell_pair β hy]
  have hd := dot_bound ((shifted_shell_cost β s y).smul β) (hc.smul β)
  refine le_of_sq_le_sq ?_ uniformConstant_pos.le
  rw [mul_pow,sq_abs, sq uniformConstant]
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ h₂
    (mul_nonneg (by positivity) (hc.smul β).nonneg) uniformConstant_pos.le)
  ring

def displacedCross (β : ℝ) (r t : ℕ) (y : S) (q p : CubeFace4D) (j : Fin 3) :=
  dot β (mark β (tile y q)) (fun U ↦ β * residualField t (chart r 0) 0 j p U ^ 2)

def displacedSum (β : ℝ) (r t : ℕ) (y : S) :=
  (48 * 192 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ j, displacedCross β r t y q p j

theorem displaced_model (β : ℝ) (r t : ℕ) (y : S) :
    let X := model t (chart r 0) (0 : S)
    dot β (atCube β y) (fun U ↦ β * (X U - mean β X)) = displacedSum β r t y := by
  intro X
  let v := chart r (0 : S)
  let Z (q p : CubeFace4D) (j : Fin 3) (U : Ω) :=
    mark β (tile y q) U * (β * residualField t v 0 j p U ^ 2)
  have hi (q p j) (_ : j ∈ Finset.univ) : Integrable (Z q p j) (law M β) :=
    integrable β ((mark_cont β _).mul (continuous_const.mul
      ((residualField t v 0 j p).continuous.pow _)))
  have hg (q) (_ : q ∈ Finset.univ) : Integrable
      (fun U ↦ ∑ p, ∑ j, Z q p j U) (law M β) :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ (hi q p)
  have h (U : Ω) : atCube β y U * (β * X U) =
      (48 * 192 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ j, Z q p j U := by
    rw [atCube,source_at_sum]
    simp only [X,model,residualPower,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      ContinuousMap.pow_apply,Z,v,smul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    ring
  have hz : mean β (atCube β y) = 0 := by
    unfold atCube mean
    rw [integral_const_mul,integral_sub (integrable β (cube y).continuous)
      (integrable_const _)]
    simp
  have hx : Continuous (fun U ↦ β * X U) := continuous_const.mul X.continuous
  have hc : Continuous (atCube β y) :=
    continuous_const.mul ((cube y).continuous.sub continuous_const)
  simp only [mul_sub β]
  rw [dot_sub_right hc hx continuous_const]
  unfold dot
  simp_rw [h]
  rw [integral_mul_const,show ∫ U, atCube β y U ∂law M β = 0 from hz,zero_mul,sub_zero,
    integral_const_mul,integral_finsetSum _ hg]
  unfold displacedSum
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (hi q p))]
  exact Finset.sum_congr rfl (fun p _ ↦ integral_finsetSum _ (hi q p))

def insidePrice := uniformConstant + errorBound 1 1 6 1 1

theorem interior_residual (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hs : 1 ≤ s) (hy : torusInfDist M 0 y + s ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * |displacedSum β (reach t) t y| ≤ insidePrice := by
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h := pairing_error he hm hp hw hk hr hc (show t + 1 ≤ 2 * (4*t) by omega)
    (show 0 < (t : ℝ) ^ 8 by positivity) (atCube_cost he hm hp y) (atCube_fourth he hm hp y)
  dsimp only at h
  rw [displaced_model] at h
  let a := dot β (atCube β y) (fun U ↦ β * shell M β t U)
  let b := displacedSum β (reach t) t y
  have hh : |b| ≤ |a| + |a-b| := by
    simpa only [sub_sub_cancel] using (abs_sub a (a-b))
  have hst : s ≤ t := by omega
  refine (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ (s : ℝ) ^ 4 * (t : ℝ) ^ 4)).trans ?_
  rw [mul_add]
  exact add_le_add (inside_pair he hm hs hy (by omega) hb)
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans
      (power_eight (error_scale (by omega) le_rfl hb) hst))

end
end Aperanton.TwoOverlappingWilsonBallsAndTheDisplacedCubeSource4D
