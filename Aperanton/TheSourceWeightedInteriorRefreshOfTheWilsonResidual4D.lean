/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D
import Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
import Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D

/-!
# The source-weighted interior refresh of a residual Wilson power

Integrate the absolute change with the centered cube at the first
configuration. The two terms involving the full residual powers
have the same expectation by the tower identity. Control these
expectations by the twice-smoothed pair estimate.

The resulting inequality compares the actual conditional second
moment to the unconditioned sum of marked residual powers with a
free positive scale for the refresh error.

-/

namespace Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D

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
open Aperanton.DoubleSmoothingOfTheSignedWilsonPair4D (pairMean squarePrice combo_bound)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
  (fourthBound fourth_defect average_fourth edgePrice edge_moment toll weighted_change)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
  (source source_sum source_cont source_cost raw_source dot_model same_exterior)
open Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D
  (modelPriceW projected_shell_w)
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

variable {K d t : ℕ}

def fourthSource := 8 * (fourthBound + secondPrice ^ 2)

theorem fourth_mark (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q : P) :
    (∫ U, mark β q U ^ 4 ∂law M β) ≤ fourthSource := by
  let X (U) := β * defect q U
  let c := mean β X
  have hc : c ^ 2 ≤ secondPrice := cost_mean (basic_defect he hm hb q)
  have hc' : c ^ 4 ≤ secondPrice ^ 2 :=
    (show c ^ 4 = (c ^ 2) ^ 2 by ring).trans_le (pow_le_pow_left₀ (sq_nonneg _) hc 2)
  have h (U) : mark β q U ^ 4 ≤ 8 * (X U ^ 4 + c ^ 4) := by
    change (X U - c) ^ 4 ≤ _
    have h₁ : (X U - c) ^ 2 ≤ 2 * (X U ^ 2 + c ^ 2) := by
      linarith only [sq_nonneg (X U + c)]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) h₁ 2,sq_nonneg (X U ^ 2 - c ^ 2)]
  have hi := integrable β ((continuous_const.mul (defect_cont q) :
    Continuous X).pow 4)
  refine (integral_mono (integrable β ((mark_cont β q).pow 4))
    ((hi.add (integrable_const (μ := law M β) (c ^ 4))).const_mul 8) h).trans ?_
  rw [integral_const_mul,integral_add' hi (integrable_const _),integral_const,probReal_univ,
    one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add (fourth_defect he hm hb q) hc') (by norm_num)

theorem fourth_source (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) :
    (∫ U, source M β U ^ 4 ∂law M β) ≤ fourthSource := by
  have h := average_fourth hb (fun _ : CubeFace4D ↦ (48 : ℝ)⁻¹) (fun _ ↦ by norm_num)
    (fun p ↦ mark β (tile (0 : S) p)) (fun p ↦ mark_cont _ _) (fun p ↦ fourth_mark he hm hb _)
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul] at h
  simp only [← Finset.mul_sum] at h
  simp only [source_sum,neg_mul,Even.neg_pow (by norm_num : Even 4)]
  refine h.trans ?_
  have hp : 0 ≤ fourthSource := by unfold fourthSource fourthBound; positivity
  norm_num
  linarith only [hp]

theorem model_mean (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d) (z : S) :
    (∫ U, β * (-model t (chart r z) z U) ∂law M β) ≤ (3/8) * squarePrice β r K t := by
  let v := chart r z
  let Zmean := pairMean M β
  have h (p : CubeFace4D) (j : Fin 3) :
      Zmean (residualField t v z j p ^ 2) ≤ squarePrice β r K t :=
    combo_bound he hm hb hM hK hr ht hs z j (remnant_in _ (index_mem t p)) (remnant_norm _ _)
  have hh (p : CubeFace4D) : Zmean (residualPower t v z p) ≤ 3 * squarePrice β r K t := by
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

variable {X Y G J : (Link4D (cube4 M) → SU2Group) → ℝ}

theorem weighted_point (β : ℝ) (t : ℕ) (z : S) (Z : ℝ)
    (hx : Continuous X) (hy : Continuous Y)
    (h : ∀ U V, Agree t z U V →
      |Z * J U * (β * (X U - X V))| ≤ G U + Y U + Y V) (W : Ω) :
    |Z * J W * (β * (X W - average β t z X W))| ≤
      G W + Y W + average β t z Y W := by
  let μ := ballCondGibbsMeasure G₂ χ β M t z W
  obtain ⟨hp,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M t z W
  have : IsProbabilityMeasure μ := hp
  have ha : Integrable X μ :=
    hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable Y μ :=
    hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (fun U ↦ Z * J W * (β * (X W - X U))) μ :=
    (((integrable_const (X W)).sub ha).const_mul _).const_mul _
  have hd : Integrable (fun U ↦ G W + Y W + Y U) μ :=
    (integrable_const _).add hb
  have H : ∀ᵐ U ∂μ, |Z * J W * (β * (X W - X U))| ≤ G W + Y W + Y U := by
    filter_upwards [same_exterior β t z W] with U hu
    exact h W U hu
  have hs := abs_integral_le_integral_abs.trans (integral_mono_ae hl.abs hd H)
  have hh (F) (hf : Continuous F) : (∫ U, F U ∂μ) = average β t z F W := hi F hf
  rw [integral_const_mul,integral_const_mul,integral_sub (integrable_const _) ha,
    integral_add (integrable_const _) hb,hh X hx,hh Y hy] at hs
  simpa only [integral_const,probReal_univ,one_smul] using hs

theorem weighted_refresh (β : ℝ) (t : ℕ) (z : S) (Z : ℝ)
    (hx : Continuous X) (hy : Continuous Y) (hg : Continuous G) (hj : Continuous J)
    (h : ∀ U V, Agree t z U V →
      |Z * J U * (β * (X U - X V))| ≤ G U + Y U + Y V) :
    |Z * dot β J (fun W ↦ β * (X W - average β t z X W))| ≤
      (∫ U, G U ∂law M β) + 2 * (∫ U, Y U ∂law M β) := by
  have h₁ : Continuous (fun W ↦ Z * J W * (β * (X W - average β t z X W))) :=
    (continuous_const.mul hj).mul (continuous_const.mul (hx.sub (avg_cont _ _ _ hx)))
  have h₂ : Continuous (fun W ↦ G W + Y W + average β t z Y W) :=
    (hg.add hy).add (avg_cont _ _ _ hy)
  have hh := abs_integral_le_integral_abs.trans (integral_mono (integrable β h₁.abs)
    (integrable β h₂) (weighted_point β t z Z hx hy h))
  simp only [mul_assoc Z (J _),integral_const_mul] at hh
  have hc : Continuous (fun U ↦ G U + Y U) := hg.add hy
  rw [integral_add (integrable β hc) (integrable β (avg_cont β t z hy)),
    integral_add (integrable β hg) (integrable β hy),average_full β t z hy,add_assoc,←two_mul] at hh
  exact hh

def refreshBound (β Z : ℝ) (r K t : ℕ) :=
  fourthSource + 2 * ((3/8) * squarePrice β r K t +
    toll β Z t * (edgePrice r t / β ^ 4))

theorem weighted_refresh_model (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d) (Z : ℝ)
    (hj : Continuous J) (h4 : (∫ U, J U ^ 4 ∂law M β) ≤ fourthSource) :
    let X := model t (chart r 0) (0 : S)
    |Z * dot β J (fun W ↦ β * (X W - average β t 0 X W))| ≤
      refreshBound β Z r K t := by
  intro X
  have ht' : t + 3 ≤ r := by omega
  obtain ⟨Y,hc,hn,hp,hy⟩ := edge_moment he hm hb hM ht' 0
  let G (U) := J U ^ 4
  let A (U) := β * (-X U)
  let B (U) := toll β Z t * Y U
  have ha : Continuous A := continuous_const.mul X.continuous.neg
  have hB : Continuous B := continuous_const.mul hc
  have h (U V : Ω) (hu : Agree t 0 U V) :
      |Z * J U * (β * (X U - X V))| ≤ G U + (A U + B U) + (A V + B V) := by
    refine (weighted_change hM ht' 0 hu hb Z (J U) hn hy).trans_eq ?_
    unfold G A B X
    ring
  refine (weighted_refresh β t 0 Z X.continuous (ha.add hB)
    (hj.pow 4) hj h).trans ?_
  rw [integral_add' (integrable β ha) (integrable β hB)]
  refine add_le_add h4 (mul_le_mul_of_nonneg_left
    (add_le_add (model_mean he hm hb hM hK hr ht hs 0) ?_) (by norm_num))
  have hp' : (∫ U, Y U ∂law M β) ≤ edgePrice r t / β ^ 4 :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hp)
  unfold B
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp' (by unfold toll; positivity)

def errorBound (β Z : ℝ) (r K t : ℕ) :=
  Real.sqrt (markPrice / 4 * modelPriceW β r t) + refreshBound β Z r K t / Z

theorem pairing_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d) {Z : ℝ} (hZ : 0 < Z)
    (h2 : SqCost β (markPrice / 4) J) (h4 : (∫ U, J U ^ 4 ∂law M β) ≤ fourthSource) :
    let X := model t (chart r 0) (0 : S)
    |dot β J (fun W ↦ β * shell M β t W) - dot β J (fun U ↦ β * (X U - mean β X))| ≤
      errorBound β Z r K t := by
  intro X
  have hj := h2.1
  let A (W : Ω) := contrast β t 0 W X
  let B (W : Ω) := β * (X W - average β t 0 X W)
  have ha : Continuous A := contrast_cont β t 0 X
  have hb' : Continuous B := continuous_const.mul (X.continuous.sub (avg_cont β t 0 X.continuous))
  have ha' : Continuous (fun W ↦ β * shell M β t W) :=
    continuous_const.mul (shell_continuous M β t)
  have h₁ : |dot β J (fun W ↦ β * shell M β t W) - dot β J A| ≤
      Real.sqrt (markPrice / 4 * modelPriceW β r t) := by
    have h := dot_bound h2 (projected_shell_w he hm hb hM
      (show t + 1 ≤ r by omega))
    rw [dot_sub_right hj ha' ha] at h
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)
  have h₂ : |dot β J B| ≤ refreshBound β Z r K t / Z := by
    have h := weighted_refresh_model he hm hb hM hK hr ht hs Z hj h4
    change |Z * dot β J B| ≤ _ at h
    rw [abs_mul,abs_of_pos hZ] at h
    exact (le_div_iff₀ hZ).mpr ((mul_comm _ _).trans_le h)
  have h₃ : dot β J A - dot β J (fun U ↦ β * (X U - mean β X)) = -dot β J B := by
    have hx : Continuous (fun U ↦ β * (X U - mean β X)) :=
      continuous_const.mul (X.continuous.sub continuous_const)
    rw [←dot_sub_right hj ha hx]
    have e : (fun W ↦ A W - β * (X W - mean β X)) = (fun W ↦ -B W) := by
      funext W
      unfold A B mean
      rw [contrast_apply]
      ring
    rw [e]
    simp only [dot,mul_neg,integral_neg]
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
  rw [h₃,abs_neg]
  exact h₂

theorem energy_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d) {Z : ℝ} (hZ : 0 < Z) :
    |β ^ 2 * raw β (Set.univ : Set Ω) t - sumCross M β r t| ≤
      errorBound β Z r K t := by
  rw [←raw_source,←dot_model β r t]
  exact pairing_error he hm hb hM hK hr ht hs hZ (source_cost he hm hb) (fourth_source he hm hb)

end
end Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D
