/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D
import Aperanton.AWeightedCentralProjectionInTheConditionalWilsonCube4D
import Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D
import Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D

/-!
# The harmonic diagonal in the mean Wilson residual power

Smooth both variables of the signed pair. Estimate the averaged
readings by the fourth moments on full three-dimensional slices,
using a different normal for each plane. Subtraction of twice
the global projection leaves a uniform entrywise error.

Against two copies of the same central residual the projection
contributes exactly the diagonal of the harmonic kernel. The price
of the error is the square of the logarithmic absolute sum.

-/

namespace Aperanton.TheHarmonicDiagonalInTheMeanWilsonResidualPower4D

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
  (cross sumCross energy_pair predictionPrice)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (basis basis_bound basis_norm globalProj global_norm global_eq global_mem harmonic)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (planeTile free_pair freeError tile_moved)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
  (marked contraction R probe linearResponse remainderSum kernel kernelEnergy kernel_bound
    expand_remainder)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (difference difference_div difference_skew signed_pair)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (column_dot basis_dot val_forward Plane)
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D
  (shift count weighted_bound)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (stencilWeight stencilWeight_dot stencilWeight_sq difference_lap projectionPrice free_tail)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (val_plane)
open Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D
  (count3 sliced_displaced allPlanes)
open Aperanton.AWeightedCentralProjectionInTheConditionalWilsonCube4D
  (mass residual_bound)
open Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D
  (pairMean pairMean_identity twice twice_free twice_shift smoothLoss read_slide)
open Aperanton.TheCommonTermEstimateOnTheFortiethPowerWilsonWindow4D
  (entry_growth entryPrice)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (harmonic_norm_eq)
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

variable {K d t : ℕ} {p q : Face}
theorem fourth_pair (hb : 0 < β) {a : ℝ} {X Y : C(Link4D (cube4 M) → G₂, ℝ)}
    (hx : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β X ≤ a)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤ a) :
    |pairMean M β (X * Y)| ≤ Real.sqrt a := by
  have h (Z : C(Ω, ℝ))
      (hz : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Z ≤ a) :
      pairMean M β (Z ^ 2) ≤ Real.sqrt a := by
    have hg : SqCost β a (fun U ↦ β * Z U ^ 2) := by
      refine ⟨continuous_const.mul (Z.continuous.pow 2),?_⟩
      simp only [mul_pow,← pow_mul,integral_const_mul]
      exact hz
    have hh := cost_mean hg
    exact le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt hg.nonneg).symm) (Real.sqrt_nonneg _)
  have hn (Z : C(Link4D (cube4 M) → G₂, ℝ)) : 0 ≤ pairMean M β (Z ^ 2) :=
    integral_nonneg fun U ↦ mul_nonneg hb.le (sq_nonneg (Z U))
  have ha := hn (X + Y)
  have hs := hn (X - Y)
  rw [add_sq,show 2 * X * Y = X * Y + X * Y by ring,map_add,map_add,map_add] at ha
  rw [sub_sq,show 2 * X * Y = X * Y + X * Y by ring,map_add,map_sub,map_add] at hs
  exact abs_le.mpr ⟨by linarith only [ha,h X hx,h Y hy],by linarith only [hs,h X hx,h Y hy]⟩


theorem twice_planes (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q.1 ∈ boxZ4 (2 * d)) (hp : p.1 ∈ boxZ4 (2 * d)) :
    |twice K q p (R β (chart r z) z j)| ≤ Real.sqrt (allPlanes β r K) := by
  let v := chart r z
  let X (p : Face) := displaced r K z j (planeTile p.2) p.1
  have e : pairMean M β (X q * X p) = twice K q p (R β v z j) := by
    simp only [X,displaced,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
      twice,smear,read_slide]
    rfl
  rw [←e]
  exact fourth_pair hb (sliced_displaced he hm hb hM hK hr ht z j _ hq)
    (sliced_displaced he hm hb hM hK hr ht z j _ hp)

def pairError (β : ℝ) (r K : ℕ) :=
  2 * smoothLoss β r K + (Real.sqrt (allPlanes β r K) + 2 * (64 / (K : ℝ) ^ 4))

theorem sliced_shift (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (hq : q.1 ∈ boxZ4 (2 * d)) (hp : p.1 ∈ boxZ4 (2 * d)) :
    |shift β (chart r z) z j q p| ≤ pairError β r K := by
  let v := chart r z
  let D := twice K q p (shift β v z j)
  have e : D = twice K q p (R β v z j) -
      2 * twice K q p (fun u w ↦ globalProj (basis u) w) := by
    simp only [D,twice,shift,smear,mul_sub,Finset.sum_sub_distrib,mul_left_comm _ (2 : ℝ),
      Finset.mul_sum]
  have h : |shift β v z j q p| ≤ |shift β v z j q p - D| + |D| := by
    simpa only [sub_zero] using abs_sub_le (shift β v z j q p) D 0
  refine h.trans
    (add_le_add (twice_shift he hm hb hM hK (by omega) z j hq hp) ?_)
  rw [e]
  refine (abs_sub _ _).trans (add_le_add (twice_planes he hm hb hM hK hr ht z j hq hp) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (twice_free hK q p) (by norm_num)

theorem mass_positive (t : ℕ) : 0 < mass t := by
  unfold mass LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D.logarithmic
  unfold LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D.faceBudget
  unfold LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D.shellBound
  positivity

theorem diagonal_identity (t : ℕ) (p : Face) :
    ⟪remnant t p,globalProj (remnant t p)⟫ = kernel t p p := by
  rw [←global_eq (global_mem _),remnant_global,real_inner_self_eq_norm_sq]
  rw [harmonic_norm_eq,basis_dot]
  rfl

theorem sharp_square (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d)
    (z : S) (j : Fin 3) (hp : infNormZ4 p.1 ≤ 1) :
    |pairMean M β (combo t (chart r z) z j (remnant t p) ^ 2) - 2 * kernel t p p| ≤
      mass t ^ 2 * pairError β r K := by
  let v := chart r z
  have loc (q : Face) (hq : q ∈ faces (t+1)) : q.1 ∈ boxZ4 (2 * d) :=
    (mem_boxZ4_iff _ _).mpr ((face_mem.mp hq).trans hs)
  have h₀ : 0 ≤ pairError β r K := by unfold pairError smoothLoss; positivity
  have h₁ (q) (hq : q ∈ faces (t+1)) :
      |∑ w ∈ faces (t+1), remnant t p w * shift β v z j q w| ≤ mass t * pairError β r K := by
    have h := residual_bound hp (t := t) (g := shift β v z j q)
      (fun u hu ↦ sliced_shift he hm hb hM hK hr ht z j (loc q hq) (loc u hu))
    rwa [abs_of_nonneg h₀] at h
  have h₂ := residual_bound hp h₁
  rw [←pairMean_identity β v z j (remnant_in _ (face_mem.mpr (hp.trans (by omega)))),
    diagonal_identity,abs_of_nonneg (mul_nonneg (mass_positive t).le h₀),←mul_assoc,←sq] at h₂
  exact h₂

def residualPrice (β : ℝ) (r K t : ℕ) :=
  2 * (entryPrice / (t : ℝ) ^ 4) + mass t ^ 2 * pairError β r K

theorem mean_power (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d)
    (ht' : 1 ≤ t) (z : S) :
    (∫ U, β * (-model t (chart r z) z U) ∂law M β) ≤ (3/8) * residualPrice β r K t := by
  let v := chart r z
  let Zmean := pairMean M β
  have h (p : CubeFace4D) (j : Fin 3) :
      Zmean (residualField t v z j p ^ 2) ≤ residualPrice β r K t := by
      have h := sharp_square (p := index p) he hm hb hM hK hr ht hs z j (offset_bound p)
      have h₁ : kernel t (index p) (index p) ≤ entryPrice / (t : ℝ)^4 :=
        (le_abs_self _).trans ((le_div_iff₀ (by positivity)).mpr
          ((mul_comm _ _).trans_le (entry_growth t p p)))
      unfold residualPrice residualField Zmean v
      linarith only [(abs_le.mp h).2,h₁]
  have hh (p : CubeFace4D) : Zmean (residualPower t v z p) ≤ 3 * residualPrice β r K t := by
    rw [residualPower,map_sum]
    refine (Finset.sum_le_sum (fun j _ ↦ h p j)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  change Zmean (-model t v z) ≤ _
  rw [model,neg_smul,neg_neg,map_smul,smul_eq_mul,map_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ ↦ hh p))
    (by norm_num : (0 : ℝ) ≤ 192⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  push_cast
  ring

end
end Aperanton.TheHarmonicDiagonalInTheMeanWilsonResidualPower4D
