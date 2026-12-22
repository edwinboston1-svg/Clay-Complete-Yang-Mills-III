/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D

/-!
# Uniform Wilson shell energy on a power window

Choose the inner and outer averaging radii and the width of the axial
chart as explicit functions of the exterior radius t. Bound t^8 beta^2
times the squared norm of the centered conditional cube by one constant
for all positive t with t^4 ≤ M and t^40 ≤ beta on every even side
M at least four. Include small radii by the single plaquette estimates.

Transfer the estimate to the sparse law by excision. On the actual
faithful two-loop sequence with any admissible vanishing correction,
bound the running row uniformly for all sufficiently late indices and
every dyadic shell in that range. The constant does not depend on the
sparse radius, the fine index or the shell index.
-/

namespace Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D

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

/-! ## Scaling the two errors in the Wilson law -/

variable {d t : ℕ}

theorem lapPrice_nn (hb : 0 < β) (R : ℕ) : 0 ≤ lapPrice β R := by
  have ht := thirdBound_nn
  have hc := bianchiCost_nn R
  unfold lapPrice cubicPrice rowPrice cycleCost changePrice residualPrice productPrice
    secondPrice fluxBound
  positivity

theorem lapPrice_bound (hr : 1 ≤ r) (hb : 1 ≤ β) :
    β * lapPrice β (width r) ≤ (r : ℝ) ^ 2 * lapPrice 1 6 := by
  have hp : 0 < β := by linarith only [hb]
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 1 ≤ β * (r : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h)
  have hs : 0 ≤ secondPrice := by unfold secondPrice; positivity
  have hq : 0 ≤ productPrice := by unfold productPrice; positivity
  have hz : 0 ≤ residualPrice := by unfold residualPrice; positivity
  have ha : β * (secondPrice / β ^ 2) ≤ (r : ℝ) ^ 2 * secondPrice := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < β ^ 2)]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hp.le hs)]
  have hx : β * rowPrice β (width r) ≤ (r : ℝ) ^ 2 * rowPrice 1 6 := by
    unfold rowPrice
    rw [← mul_assoc,mul_comm β 2,mul_assoc,mul_add,mul_div_cancel₀ _ hp.ne']
    norm_num
    linarith only [flux_scale hr,ha]
  have hy : changePrice (width r) ≤ (r : ℝ) ^ 2 * changePrice 6 := by
    have hf := flux_scale hr
    unfold changePrice
    unfold fluxBound at hf
    linarith only [hf]
  have hj : β * cubicPrice β (width r) ≤ (r : ℝ) ^ 2 * cubicPrice 1 6 := by
    unfold cubicPrice
    rw [mul_left_comm,mul_add,← mul_assoc β _ residualPrice,mul_div_cancel₀ _ hp.ne',div_one]
    linarith only [mul_le_mul_of_nonneg_left hx hq,mul_le_mul_of_nonneg_right hy hz]
  have hc : β * cycleCost β (width r) ≤ (r : ℝ) ^ 2 * cycleCost 1 6 := by
    unfold cycleCost
    rw [mul_div_cancel₀ _ hp.ne',div_one]
    linarith only [mul_le_mul_of_nonneg_right (bianchi_scale hr) thirdBound_nn]
  unfold lapPrice
  linarith only [hj,mul_le_mul_of_nonneg_left hc hq]

theorem shellCost_bound (hr : 1 ≤ r) (hd : d ≤ r) (hb : 1 ≤ β) :
    β * shellCost β r d ≤ (r : ℝ) ^ 6 * spatialConstant := by
  have h : 0 < (r : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r : ℝ) ^ 8)
  linarith only [scaled_cost hr hd hb]

/-! ## Balancing the inner and outer radii -/

def far (d : ℕ) := 4 * d ^ 4
def chartRadius (d : ℕ) := 12 * d ^ 4

theorem geometry (hd : 1 ≤ d) :
    4 * d ≤ far d ∧ 2 * d + 2 * far d + 1 < chartRadius d ∧ 8 * d ≤ chartRadius d := by
  have hh : d ≤ d ^ 4 := Nat.le_self_pow (by decide) d
  unfold far chartRadius
  omega

theorem line_scale (hd : 1 ≤ d) (hb : 157216 * (d : ℝ) ^ 40 ≤ β) :
    32 * (lineLength (far d) : ℝ) ^ 3 ≤ β := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : (lineLength (far d) : ℝ) ≤ 17 * (d : ℝ) ^ 4 := by
    unfold lineLength far
    push_cast
    linarith only [one_le_pow₀ h (n := 4)]
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3
  linarith only [hs,hb,pow_le_pow_right₀ h (show 12 ≤ 40 by decide)]

theorem scaled_outerError (hd : 1 ≤ d) (hb : (d : ℝ) ^ 40 ≤ β) :
    (d : ℝ) ^ 8 * outerError β (chartRadius d) (far d) ≤
      768 * Real.sqrt (lapPrice 1 6) := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu := (one_le_pow₀ h).trans hb
  have hr : 1 ≤ chartRadius d := by unfold chartRadius; exact Nat.succ_le_of_lt (by positivity)
  have hp := lapPrice_nn (show 0 < β by linarith) (width (chartRadius d))
  have hh := (mul_le_mul_of_nonneg_right hb hp).trans (lapPrice_bound hr hu)
  unfold outerError
  have hq := lapPrice_nn (show (0 : ℝ) < 1 by norm_num) 6
  have hh' : (d : ℝ) ^ 32 * lapPrice β (width (chartRadius d)) ≤ 144 * lapPrice 1 6 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (d : ℝ) ^ 8)
    rw [show (chartRadius d : ℝ) = 12 * (d : ℝ) ^ 4 by simp [chartRadius]] at hh
    linarith only [hh]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (sq_nonneg _) hp),mul_pow,Real.sq_sqrt hq]
  unfold far
  push_cast
  linarith only [hh']

theorem scaled_shellCost (hd : 1 ≤ d) (hb : (d : ℝ) ^ 40 ≤ β) :
    (d : ℝ) ^ 8 * shellCost β (chartRadius d) d ≤ 12 ^ 6 * spatialConstant := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu := (one_le_pow₀ h).trans hb
  have hx := (geometry hd).2.2
  have hh := shellCost_bound (by omega : 1 ≤ chartRadius d) (by omega : d ≤ chartRadius d) hu
  have hp : 0 < β := by linarith
  have h₁ : (d : ℝ) ^ 32 ≤ β :=
    (pow_le_pow_right₀ h (show 32 ≤ 40 by decide)).trans hb
  have hy := mul_le_mul_of_nonneg_right h₁ spatialConstant_nn
  rw [show (chartRadius d : ℝ) = 12 * (d : ℝ) ^ 4 by simp [chartRadius]] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg d) 8),hy]

def mainConstant :=
  2 * (12 ^ 6 * spatialConstant) + (9 / 32) *
    (lineConstant / 8 + 144 * 64 ^ 2 + 768 * Real.sqrt (lapPrice 1 6))

theorem mainConstant_nn : 0 ≤ mainConstant := by
  have hl := lineConstant_pos
  have hs := spatialConstant_nn
  unfold mainConstant
  positivity

theorem scaled_average (hd : 1 ≤ d) (hb : (d : ℝ) ^ 40 ≤ β) :
    (d : ℝ) ^ 8 * averageCost β (chartRadius d) d (far d) ≤
      lineConstant / 8 + 144 * 64 ^ 2 + 768 * Real.sqrt (lapPrice 1 6) := by
  have hp : (d : ℝ) ≠ 0 := by positivity
  have hl : (d : ℝ) ^ 8 * (2 * (lineConstant / (far d : ℝ) ^ 2)) = lineConstant / 8 := by
    unfold far
    push_cast
    field_simp
    ring
  have hq : (d : ℝ) ^ 8 * (144 * (64 / (d : ℝ) ^ 4) ^ 2) = 144 * 64 ^ 2 := by
    field_simp
  unfold averageCost
  linarith only [hl,hq,scaled_outerError hd hb]

theorem band (he : M = 2 * m) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hM : width (chartRadius d) ≤ M) (hb : 157216 * (d : ℝ) ^ 40 ≤ β)
    (hl : 4 * d ≤ t) (hu : t ≤ 8 * d) :
    (t : ℝ) ^ 8 * (β ^ 2 * raw β (Set.univ : Set Ω) t) ≤ 8 ^ 8 * mainConstant := by
  have hβ : (d : ℝ) ^ 40 ≤ β :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 157216)).trans hb
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hk,hr,ht⟩ := geometry hd
  have hh := raw_by_lines he hm hp hM hd hk hr (line_scale hd hb) (by omega) (hu.trans ht)
  have hh' : (d : ℝ) ^ 8 * (β ^ 2 * raw β (Set.univ : Set Ω) t) ≤ mainConstant := by
    unfold mainConstant
    linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg d) 8),
      scaled_shellCost hd hβ,scaled_average hd hβ]
  have hr0 : 0 ≤ raw β (Set.univ : Set Ω) t := raw_nonneg β MeasurableSet.univ t
  have hc : (t : ℝ) ≤ 8 * d := by exact_mod_cast hu
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 8)
    (mul_nonneg (sq_nonneg _) hr0)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh' (by positivity)

/-! ## Uniformity for all positive integer radii on the power window -/

theorem initial (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (t : ℕ) :
    β ^ 2 * raw β (Set.univ : Set Ω) t ≤ 16 / Real.exp 1 ^ 2 := by
  have hS : MeasurableSet (Set.univ : Set Ω) := MeasurableSet.univ
  have ht : prob χ β (Set.univ : Set Ω) = 1 := prob_univ cont β
  have h := initial_second he hm hb hS (show 0 < prob χ β (Set.univ : Set Ω) by rw [ht]; norm_num)
  have h₁ := energy_decreasing cont β t hS
    (centred_measurable _ _ _ (continuous_plaqCubeCellField cont 0).measurable)
    (centred_bound cont β hS (continuous_plaqCubeCellField cont 0).measurable unit_bound)
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg β)).trans ?_
  conv_lhs => rw [← mul_one (β ^ 2 * _),← ht]
  exact h

def uniformConstant := max (3 ^ 8 * (16 / Real.exp 1 ^ 2)) (8 ^ 8 * mainConstant)

theorem uniformConstant_pos : 0 < uniformConstant :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem power_window (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hM : t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β) :
    (t : ℝ) ^ 8 * (β ^ 2 * raw β (Set.univ : Set Ω) t) ≤ uniformConstant := by
  have hp := lt_of_lt_of_le (by positivity) hb
  by_cases hs : t ≤ 3
  · have hx : (t : ℝ) ≤ 3 := by exact_mod_cast hs
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 8) (initial he hm hp t)
      (mul_nonneg (sq_nonneg _) (raw_nonneg β MeasurableSet.univ t)) (by positivity)
  let d := t / 4
  have hd : 1 ≤ d := by unfold d; omega
  have hl : 4 * d ≤ t := by unfold d; omega
  have hu : t ≤ 8 * d := by unfold d; omega
  have hw : width (chartRadius d) ≤ M := by
    refine le_trans ?_ hM
    have hh := Nat.pow_le_pow_left hl 4
    rw [mul_pow] at hh
    have hx := Nat.le_self_pow (show 4 ≠ 0 by decide) d
    unfold width chartRadius
    omega
  have hc : 157216 * (d : ℝ) ^ 40 ≤ β := by
    have hx : 4 * (d : ℝ) ≤ t := by exact_mod_cast hl
    have hy := (pow_le_pow_left₀ (by positivity) hx 40).trans hb
    rw [mul_pow] at hy
    exact (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans hy
  exact (band he hm hd hw hc hl hu).trans (le_max_right _ _)

/-! ## The same range on the restricted law -/

theorem sparse_window (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hM : t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β)
    {E : Set Ω} (hE : IsOpen E) (hp : 1 / 2 ≤ prob χ β E)
    (hq : prob χ β Eᶜ ≤ Real.exp (-(1024 * β))) :
    (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) ≤ 2 * (uniformConstant + 4) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu : (t : ℝ) ^ 8 ≤ β :=
    (pow_le_pow_right₀ ht' (show 8 ≤ 40 by decide)).trans hb
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hu
  have hex : β ^ 3 * Real.exp (-(1024 * β)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hl : β ≤ Real.exp β := by linarith only [Real.add_one_le_exp β]
    refine (pow_le_pow_left₀ hβ.le hl 3).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith only [hβ])
  have hh := raw_excision β hE (by linarith only [hp]) ht
  have hg : prob χ β E * raw β E t - raw β (Set.univ : Set Ω) t ≤
      4 * Real.exp (-(1024 * β)) := by
    linarith only [(abs_le.mp hh).1,hq]
  have hz : 0 ≤ raw β E t := raw_nonneg β hE.measurableSet t
  have hd := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) 8) (sq_nonneg β))
  have ha := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg β) (Real.exp_pos (-(1024 * β))).le)
  have hx := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) by positivity)
  linarith only [hx,ha,hd,hex,power_window he hm ht hM hb]

section Schedule

open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (halfSide half_side sparse_tail coupling_control linear_cap)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (targetSet target_open target_mass cubeSource signal_factor schedule_lower)

theorem actual_rows (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    {b : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 40 ≤ b j →
        RestrictedWilsonShellEnergyAndTheRunningCoupling4D.row M ε b j R k ≤
          (20 * A) ^ 2 * (2 * (uniformConstant + 4)) := by
  have hp (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  have hv (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  filter_upwards [target_mass M he,sparse_tail M he,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with j hm hs hj hA'
  intro R hr k hk
  have hd : 2 ≤ halfSide M j := by
    have ha := half_side M j
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hh : 2 ≤ (halfSide M j : ℝ) := by
      push_cast at ha
      nlinarith only [ha,hj']
    exact_mod_cast hh
  have hside : b j ≤ ((2 * halfSide M j : ℕ) : ℝ) := by
    apply (hu j).trans
    refine le_trans ?_ (half_side M j)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbox : (2 ^ k : ℕ) ^ 4 ≤ 2 * halfSide M j := by
    have hh := (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k))
      (show 4 ≤ 40 by decide)).trans (hk.trans hside)
    exact_mod_cast hh
  have ht : ((↑(2 ^ k : ℕ) : ℝ) ^ 40) ≤ b j := by simpa using hk
  let E := targetSet M ε j R
  have hx := sparse_window rfl hd (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := k)) hbox ht
    (target_open M ε j R) (hm _ (hv j) _ hr) (hs _ (hv j) _ hr)
  have hw := pow_le_pow_left₀ (hp (j - k)).le (coupling_control hA hl hu (Nat.sub_le j k)) 2
  have hf : RestrictedWilsonShellEnergyAndTheRunningCoupling4D.row M ε b j R k =
      b (j - k) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * raw (b j) E (2 ^ k)) :=
    congrArg (b (j - k) ^ 2 * ·) (signal_factor cont (b j) _ E (cubeSource M j))
  rw [hf]
  have hn := raw_nonneg (b j) (target_open M ε j R).measurableSet (2 ^ k)
  have hn' : 0 ≤ raw (b j) E (2 ^ k) := hn
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (sq_nonneg (20 * A)))
  change (20 * A * b j) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * raw (b j) E (2 ^ k)) ≤
    (20 * A) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * (b j ^ 2 * raw (b j) E (2 ^ k)))
  exact le_of_eq (by ring)

theorem faithful_rows (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 40 ≤ b j →
        RestrictedWilsonShellEnergyAndTheRunningCoupling4D.row M ε b j R k ≤ C := by
  intro b
  obtain ⟨A,hA,hcap⟩ := linear_cap hb hu ht
  exact ⟨_,actual_rows M he hA (schedule_lower hb hu) hcap⟩

end Schedule

end
end Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
