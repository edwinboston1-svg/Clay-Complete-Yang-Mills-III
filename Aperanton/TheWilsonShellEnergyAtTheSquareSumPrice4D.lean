/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
import Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D

/-!
# The Wilson shell energy at the square-sum price

`wilson_shell_energy` of `TheLatticeHarmonicKernelInTheWilsonShellEnergy4D` bounds the distance
from `β ^ 2 * raw β univ t` to the kernel energy by
`√(markPrice / 4 * predictionPrice β r t) + (3 / 16) * comparePrice β r t K`, and
`predictionPrice` holds the two-insertion price `twoPrice` with the square of the number of faces
of the box. With `projected_shell_w` the same chain runs at `twoPriceW`, which holds that number
once.

* `predictionPriceW β r t = 2 * (modelPriceW β r t + refreshPrice β r t)`, and
  `prediction_gap`: the two prediction prices differ by
  `(9 / 16) * (card (faces (t + 1)) - 1) * twoPriceW β r t`.
* `predict_w`, `energy_pair_w`: the prediction of the scaled shell by the centred model, and the
  square of `β ^ 2 * raw β univ t - sumCross M β r t`, at `predictionPriceW`.
* `wilson_shell_energy_w`: `|β ^ 2 * raw β univ t - kernelEnergy t| ≤ totalPriceW β r t K`, with
  `totalPriceW β r t K =
  √(markPrice / 4 * predictionPriceW β r t) + (3 / 16) * comparePrice β r t K`.
-/

namespace Aperanton.TheWilsonShellEnergyAtTheSquareSumPrice4D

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
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw)
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells (representation kernel_nonneg)
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Face Forms)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (liftFace)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (edges insideSpace boxProj box_norm box_mem)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (amplitude bounded_combination)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (shell)
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.TwoWilsonConfigurationsWithACommonExterior4D
open Aperanton.TheExteriorOfAFourDimensionalLinkBox (corner by_coord)
open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D (common_sum readSum)
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw_full shell_continuous shell_eq)
open Aperanton.NestedBallConditionalTowerLaw4D (ballCondExpect_congr_exterior)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
  (cross sumCross predictionPrice refreshPrice refresh_cost source_cost source_cont raw_source
    dot_model)
open Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
  (kernelEnergy sum_kernel_energy comparePrice)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (basis basis_bound basis_norm globalProj global_norm global_eq global_mem harmonic)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (planeTile free_pair freeError tile_moved)
open scoped RealInnerProductSpace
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

variable {t K d : ℕ} {p q : Face} {F : Forms}

/-! ## The prediction at the square-sum price -/

def predictionPriceW (β : ℝ) (r t : ℕ) := 2 * (modelPriceW β r t + refreshPrice β r t)

theorem prediction_gap (β : ℝ) (r t : ℕ) :
    predictionPrice β r t - predictionPriceW β r t =
      (9 / 16) * (((faces (t + 1)).card : ℝ) - 1) * twoPriceW β r t := by
  unfold predictionPrice predictionPriceW modelPrice modelPriceW
  rw [twoPrice_eq]
  ring

theorem predict_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 3 ≤ r) :
    let X := model t (chart r 0) (0 : S)
    SqCost β (predictionPriceW β r t)
      (fun W ↦ β * shell M β t W - β * (X W - mean β X)) := by
  intro X
  have hx := projected_shell_w he hm hb hM (show t + 1 ≤ r by omega)
  have hy := refresh_cost he hm hb hM hr 0
  have h := hx.sub hy
  simp only [sub_sub_sub_cancel_right] at h
  exact h

theorem energy_pair_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 3 ≤ r) :
    (β ^ 2 * raw β (Set.univ : Set Ω) t - sumCross M β r t) ^ 2 ≤
      markPrice / 4 * predictionPriceW β r t := by
  let X := model t (chart r 0) (0 : S)
  have h := dot_bound (source_cost he hm hb) (predict_w he hm hb hM hr)
  have h₁ : Continuous (fun W ↦ β * shell M β t W) :=
    continuous_const.mul (shell_continuous _ _ _)
  have h₂ : Continuous (fun W ↦ β * (X W - mean β X)) :=
    continuous_const.mul (X.continuous.sub continuous_const)
  rw [dot_sub_right (source_cont _ _) h₁ h₂,raw_source,dot_model β r t] at h
  exact h

/-! ## The shell energy -/

def totalPriceW (β : ℝ) (r t K : ℕ) :=
  Real.sqrt (markPrice / 4 * predictionPriceW β r t) + (3 / 16) * comparePrice β r t K

theorem wilson_shell_energy_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (hs : t + 1 ≤ 2 * d) :
    |β ^ 2 * raw β (Set.univ : Set Ω) t - kernelEnergy t| ≤ totalPriceW β r t K := by
  have h := energy_pair_w he hm hb hM (show t + 3 ≤ r by omega)
  exact (abs_sub_le _ (sumCross M β r t) _).trans (add_le_add
    ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h))
    (sum_kernel_energy he hm hb hM hK hr ht hs))

end
end Aperanton.TheWilsonShellEnergyAtTheSquareSumPrice4D
