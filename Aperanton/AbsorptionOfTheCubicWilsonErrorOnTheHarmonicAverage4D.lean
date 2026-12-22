/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D
import Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D

/-!
# Absorb the fourth moment on the right of the cubic equation

Apply the equation to the weights of the discrete mean value formula.
Use injectivity of the lifted face chart to bound their largest value.
The square of the error contains the fourth moment of the measured
average. Absorb its contribution before taking the bound on the outer
average. For a chart of radius r with an outer average at K the residual
term is bounded by a constant times K⁴r²/β.
-/

namespace Aperanton.AbsorptionOfTheCubicWilsonErrorOnTheHarmonicAverage4D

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
open Aperanton.TheCubicWilsonEquationWithTheFourthMomentOfTheAverage4D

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

variable {d K : ℕ}

omit [NeZero M] in
theorem peak (hM : width r ≤ M) (hd : 1 ≤ d) (hr : 2 * d ≤ r)
    (z : S) (p : CubeFace4D) (q : P) : weight z p d q ≤ 64 / (d : ℝ)^4 := by
  by_cases hq : weight z p d q = 0
  · rw [hq]; positivity
  unfold TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.weight at hq
  obtain ⟨x,hx,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have he : moved z p x = q := by
    by_contra hn
    exact ha (ite_eq_right hn)
  rw [←he,weight_value hM hd hr _ _ (((mem_boxZ4_iff _ _).mp hx).trans hr)]
  exact weights_bound hd x

theorem exact_cost (β : ℝ) (r d : ℕ) (z : S) (p : CubeFace4D) (j : Fin 3) :
    SqCost β (fourth β (averaged r d z j p))
      (energy β (frame (chart r z)) j (weight z p d)) := by
  let X := averaged r d z j p
  have h : energy β (frame (chart r z)) j (weight z p d) =
      fun U ↦ β * X U ^ 2 := funext fun U ↦ by rw [energy,weight_average]
  rw [h]
  refine ⟨continuous_const.mul (X.continuous.pow 2),le_of_eq ?_⟩
  simp only [mul_pow,←pow_mul,integral_const_mul]
  rfl

theorem mean_equation (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    (inner d (response β r d z j p) - distant d K (response β r d z j p) -
      6 * scaleMean β (chart r z) j (weight z p d) * (normSq d / 2)) ^ 2 ≤
      ((K : ℝ) ^ 2 / 2) ^ 2 * remainderPrice β (width r)
        (fourth β (averaged r d z j p)) (64 / (d : ℝ)^4) := by
  refine mean_value hd h (l := p.1.2.1.1) (k := p.1.2.1.2) ?_
  intro x hx y hy
  have htt : infNormZ4 (x + y) + 1 < r := by
    have := norm_add x y
    rw [mem_boxZ4_iff] at hx hy
    omega
  rw [← plane_expression (by omega : 2 ≤ M) hM hd (by omega) z p htt]
  exact lap_with_fourth he hm hb j (weight_local hM hd (by omega) z p)
    _ _ _ _ (local_stencil hM z p htt)
    (peak hM hd (by omega) z p) (exact_cost β r d z p j)

theorem split_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    8 * Real.sqrt (x * y) ≤ x / 2 + 32 * y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hx hy)]
  linarith only [sq_nonneg (x - 64 * y)]

theorem remove_fourth {A B n b c k : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (h : A ≤ 2 * B + 144 * n ^ 2 +
      8 * Real.sqrt ((k ^ 2 / 2) ^ 2 * (125888 * ((A + b ^ 2 + c) * c)))) :
    A ≤ 4 * B + 288 * n ^ 2 + b ^ 2 + 2014209 * k ^ 4 * c := by
  have h₁ : 0 ≤ A + b ^ 2 + c := by positivity
  have h₂ : 0 ≤ (k ^ 2 / 2) ^ 2 * (125888 * c) := by positivity
  have h₃ := split_root h₁ h₂
  rw [show (A + b ^ 2 + c) * ((k ^ 2 / 2) ^ 2 * (125888 * c)) =
    (k ^ 2 / 2) ^ 2 * (125888 * ((A + b ^ 2 + c) * c)) by ring] at h₃
  have ht : c ≤ k ^ 4 * c := le_mul_of_one_le_left hc (one_le_pow₀ hk)
  linarith only [h,h₃,ht]

theorem powered_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    fourth β (averaged r d z j p) ≤
      4 * fourth β (outer r d K z j p) + 288 * normSq d ^ 2 + (64 / (d:ℝ)^4)^2 +
        2014209 * (K:ℝ)^4 * coefficient β (width r) := by
  have hh := mean_equation he hm hb hM hd h hr z j p
  rw [inner_eq,distant_eq] at hh
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  exact remove_fourth (fourth_nonneg _ _) (coefficient_nn hb _) hk
    (absorb (mean_le β r d z j p) (mixed_le β _ _) hh)

theorem scaled_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 1 ≤ β)
    (hM : width r ≤ M) (hd : 1 ≤ d) (h : 4 * d ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (z : S) (j : Fin 3) (p : CubeFace4D) :
    fourth β (averaged r d z j p) ≤
      4 * fourth β (outer r d K z j p) + 289 * (64 / (d : ℝ)^4)^2 +
        2014209 * (K:ℝ)^4 * ((r : ℝ)^2 * coefficient 1 6 / β) := by
  have hp : 0 < β := zero_lt_one.trans_le hb
  have hn : 0 ≤ normSq d := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hf := pow_le_pow_left₀ hn (normSq_bounds hd).2 2
  have hu := (le_div_iff₀' hp).mpr (coefficient_bound (by omega : 1 ≤ r) hb)
  have hh := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2014209 * (K : ℝ)^4)
  linarith only [hf,hh,powered_fourth he hm hp hM hd h hr z j p]

end
end Aperanton.AbsorptionOfTheCubicWilsonErrorOnTheHarmonicAverage4D
