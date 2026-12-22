/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExteriorApproximationForTheWilsonResidualPower4D

/-!
# One residual power against the original Wilson cube

The residual power changes little under an independent refresh of the
interior. Integrate the exterior estimate with the Wilson conditional
law and then the full law. Together with the interior projection bound
this controls the centered scaled cube prediction by a function on
the unconditioned configuration. Pairing against the original cube
recovers the second moment with no second conditional integral.
-/

namespace Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D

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

variable {t : ℕ} {X Y : (Link4D (cube4 M) → SU2Group) → ℝ}

theorem same_exterior (β : ℝ) (t : ℕ) (z : S) (W : Ω) :
    ∀ᵐ U ∂ballCondGibbsMeasure G₂ χ β M t z W, Agree t z W U := by
  let e (u : Subtype (ballLinkPred M t z) → G₂) := patchBallLinks M t z u W
  have he : Continuous e := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : ballLinkPred M t z i
    · simp only [e,patchBallLinks,dite_eq_left h]
      exact continuous_apply _
    simp only [e,patchBallLinks,dite_eq_right h]
    exact continuous_const
  have hm := (isCompact_range he).measurableSet
  unfold ballCondGibbsMeasure
  filter_upwards [ae_map_mem_range hm he.aemeasurable] with U hU
  obtain ⟨u,rfl⟩ := hU
  intro i hi
  simp [e,patchBallLinks,hi]

theorem refresh_point (β : ℝ) (t : ℕ) (z : S)
    (hx : Continuous X) (hy : Continuous Y) (c : ℝ)
    (h : ∀ U V, Agree t z U V → (X U - X V) ^ 2 ≤ c * (Y U + Y V)) (W : Ω) :
    (X W - average β t z X W) ^ 2 ≤ c * (Y W + average β t z Y W) := by
  let μ := ballCondGibbsMeasure G₂ χ β M t z W
  obtain ⟨hp,hi⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M t z W
  have : IsProbabilityMeasure μ := hp
  let d := X W - average β t z X W
  have ha : Integrable X μ :=
    hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable Y μ :=
    hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Integrable (fun U ↦ 2 * d * (X W - X U)) μ :=
    ((integrable_const (X W)).sub ha).const_mul _
  have hg : Integrable (fun U ↦ d ^ 2 + c * (Y W + Y U)) μ :=
    (integrable_const _).add (((integrable_const (Y W)).add hb).const_mul _)
  have H : ∀ᵐ U ∂μ, 2 * d * (X W - X U) ≤ d ^ 2 + c * (Y W + Y U) := by
    filter_upwards [same_exterior β t z W] with U hu
    linarith only [h W U hu,sq_nonneg (d - (X W - X U))]
  have hs := integral_mono_ae hl hg H
  have h₁ : Integrable (fun U ↦ c * (Y W + Y U)) μ :=
    ((integrable_const (Y W)).add hb).const_mul _
  have hh (F) (hf : Continuous F) : (∫ U, F U ∂μ) = average β t z F W := hi F hf
  rw [integral_const_mul,integral_sub (integrable_const _) ha,
    integral_add (integrable_const _) h₁,integral_const_mul,integral_add (integrable_const _) hb,
    hh X hx,hh Y hy] at hs
  simp only [integral_const,probReal_univ,one_smul] at hs
  unfold d at hs
  linarith only [hs]

theorem refresh (β : ℝ) (t : ℕ) (z : S)
    (hx : Continuous X) (hy : Continuous Y) (c : ℝ)
    (h : ∀ U V, Agree t z U V → (X U - X V) ^ 2 ≤ c * (Y U + Y V)) :
    (∫ W, (X W - average β t z X W) ^ 2 ∂law M β) ≤ 2 * c * (∫ U, Y U ∂law M β) := by
  have h₁ : Continuous (fun W ↦ (X W - average β t z X W) ^ 2) :=
    (hx.sub (avg_cont _ _ _ hx)).pow _
  have h₂ : Continuous (fun W ↦ c * (Y W + average β t z Y W)) :=
    continuous_const.mul (hy.add (avg_cont _ _ _ hy))
  refine (integral_mono (integrable β h₁) (integrable β h₂)
    (refresh_point β t z hx hy c h)).trans_eq ?_
  rw [integral_const_mul,integral_add (integrable β hy)
    (integrable β (avg_cont β t z hy)),average_full β t z hy]
  ring

def refreshPrice (β : ℝ) (r t : ℕ) :=
  powerPrice (t + 1) ^ 2 * (weightBudget r t ^ 3 * thirdBound) / (8 * β)

theorem refresh_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S) :
    let X := model t (chart r z) z
    SqCost β (refreshPrice β r t)
      (fun W ↦ β * (X W - mean β X) - contrast β t z W X) := by
  intro X
  obtain ⟨w,hw,hm',hp⟩ := exists_weights hM hr z
  let c := powerPrice (t + 1) ^ 2 / 16
  have hX : Continuous (X : Ω → ℝ) := X.continuous
  have hY : Continuous (fun U ↦ costField w U ^ 3) := (costField_cont w).pow _
  have h := refresh β t z hX hY c (fun _ _ hu ↦ model_square_change hM hr z hw hp hu)
  have hd := cost_moment he hm hb hw hm'
  have heq (W : Ω) : β * (X W - mean β X) - contrast β t z W X =
      β * (X W - average β t z X W) := by
    rw [mean,contrast_apply]
    ring
  simp_rw [heq]
  refine ⟨continuous_const.mul (hX.sub (avg_cont _ _ _ hX)),?_⟩
  simp only [mul_pow,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg β)).trans ?_
  rw [refreshPrice,le_div_iff₀ (by positivity : 0 < 8 * β)]
  unfold c
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (powerPrice (t + 1)))]

def predictionPrice (β : ℝ) (r t : ℕ) := 2 * (modelPrice β r t + refreshPrice β r t)

theorem predict (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 3 ≤ r) :
    let X := model t (chart r 0) (0 : S)
    SqCost β (predictionPrice β r t)
      (fun W ↦ β * shell M β t W - β * (X W - mean β X)) := by
  intro X
  have hx := projected_shell he hm hb hM (show t + 1 ≤ r by omega)
  have hy := refresh_cost he hm hb hM hr 0
  have h := hx.sub hy
  simp only [sub_sub_sub_cancel_right] at h
  exact h

/-! ## Pairing with the unconditioned cube -/

def source (M : ℕ) [NeZero M] (β : ℝ) (U : Link4D (cube4 M) → G₂) :=
  β * (cube 0 U - mean β (cube (0 : Site4D (cube4 M))))

theorem source_cont (M : ℕ) [NeZero M] (β : ℝ) : Continuous (source M β) :=
  continuous_const.mul ((cube (0 : Site4D (cube4 M))).continuous.sub continuous_const)

omit [NeZero M] in
theorem cube_marks (z : S) (U : Ω) :
    cube z U = 1 - (48 : ℝ)⁻¹ * ∑ p, defect (tile z p) U := by
  have h := congrArg (fun f : C(Ω, ℝ) ↦ f U) (cube_formula 0 z)
  simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,
    ContinuousMap.sum_apply,smul_eq_mul,original_formula,← Finset.mul_sum] at h
  rw [h]
  unfold defect face
  ring

theorem source_at_sum (β : ℝ) (z : S) (U : Ω) :
    β * (cube z U - mean β (cube z)) = -(48 : ℝ)⁻¹ * ∑ p, mark β (tile z p) U := by
  let Y (p : CubeFace4D) := defect (tile z p)
  have hi (p) (_ : p ∈ Finset.univ) : Integrable (Y p) (law M β) :=
    integrable β (defect_cont _)
  have hn : Integrable (fun W ↦ (48 : ℝ)⁻¹ * ∑ p, Y p W) (law M β) :=
    (integrable_finsetSum _ hi).const_mul _
  have hm : mean β (cube z) = 1 - (48 : ℝ)⁻¹ * ∑ p, mean β (Y p) := by
    rw [mean]
    simp_rw [cube_marks]
    rw [integral_sub (integrable_const _) hn,integral_const_mul,integral_finsetSum _ hi]
    simp only [integral_const,probReal_univ,one_smul,mean]
  rw [hm,cube_marks]
  simp only [mark,mean,Y,integral_const_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem source_sum (β : ℝ) (U : Ω) :
    source M β U = -(48 : ℝ)⁻¹ * ∑ p, mark β (tile 0 p) U :=
  source_at_sum β 0 U

theorem source_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) :
    SqCost β (markPrice / 4) (source M β) := by
  have h := (SqCost.sum Finset.univ (X := fun p ↦ mark β (tile (0 : S) p))
    (fun p _ ↦ mark_cost he hm hb _)).smul (-(48 : ℝ)⁻¹)
  rw [Finset.card_univ,card_cubeFace4D] at h
  rw [funext (source_sum (M := M) β)]
  exact h.mono (le_of_eq (by push_cast; ring))

theorem raw_source (β : ℝ) (t : ℕ) :
    dot β (source M β) (fun W ↦ β * shell M β t W) =
      β ^ 2 * raw β (Set.univ : Set Ω) t := by
  let X := cube (0 : S)
  let H := shell M β t
  have hH := shell_continuous M β t
  have hext (U V : Ω) (h : Agree t 0 U V) : H U = H V := by
    unfold H
    rw [shell_eq,shell_eq,ballCondExpect_congr_exterior G₂ χ β (0 : S)
      (plaqCubeCellField χ 0) h]
  have hdlr : dot β H X = dot β H (average β t 0 X) := by
    unfold dot
    rw [full β (show Continuous (fun U ↦ H U * X U) from hH.mul X.continuous),
      full β (show Continuous (fun U ↦ H U * average β t 0 X U) from
        hH.mul (avg_cont _ _ _ X.continuous))]
    exact ymExpect4D_mul_ballCondExpect_eq G₂ (continuous_charPlaq G₂ su2FundRep)
      β (r := t) 0 hH X.continuous hext
  have hs (W : Ω) : H W = average β t 0 X W - mean β X := by
    rw [mean,full β X.continuous]
    exact shell_eq β t W
  have hd : dot β H (fun U ↦ X U - mean β X) = dot β H H := by
    rw [dot_sub_right hH X.continuous continuous_const,hdlr,
      ← dot_sub_right hH (avg_cont _ _ _ X.continuous) continuous_const]
    exact congrArg (dot β H) (funext hs).symm
  have hr : dot β H H = raw β (Set.univ : Set Ω) t := by
    unfold dot
    simp_rw [← sq]
    rw [full β (show Continuous (fun U ↦ H U ^ 2) from hH.pow 2)]
    exact raw_full _ _ _
  rw [← hr,← hd,dot,dot,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change β * (X U - mean β X) * (β * H U) = β ^ 2 * (H U * (X U - mean β X))
  ring

def cross (β : ℝ) (t : ℕ) (v z : S) (p q : CubeFace4D) (j : Fin 3) :=
  dot β (mark β (tile z q)) (fun U ↦ β * residualField t v z j p U ^ 2)

def sumCross (M : ℕ) [NeZero M] (β : ℝ) (r t : ℕ) :=
  ((48 * 192 : ℝ)⁻¹) * ∑ q, ∑ p, ∑ j,
    cross β t (chart r 0) (0 : Site4D (cube4 M)) p q j

theorem dot_model (β : ℝ) (r t : ℕ) :
    let X := model t (chart r 0) (0 : S)
    dot β (source M β) (fun U ↦ β * (X U - mean β X)) = sumCross M β r t := by
  intro X
  let v := chart r (0 : S)
  let Z (q p : CubeFace4D) (j : Fin 3) (U : Ω) :=
    mark β (tile 0 q) U * (β * residualField t v 0 j p U ^ 2)
  have hi (q p j) (_ : j ∈ Finset.univ) : Integrable (Z q p j) (law M β) :=
    integrable β ((mark_cont β _).mul (continuous_const.mul
      ((residualField t v 0 j p).continuous.pow _)))
  have hg (q) (_ : q ∈ Finset.univ) : Integrable
      (fun U ↦ ∑ p, ∑ j, Z q p j U) (law M β) :=
    integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ (hi q p)
  have h (U : Ω) : source M β U * (β * X U) =
      (48 * 192 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ j, Z q p j U := by
    rw [source_sum]
    simp only [X,model,residualPower,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      ContinuousMap.pow_apply,Z,v,smul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    ring
  have hz : mean β (source M β) = 0 := by
    unfold source mean
    rw [integral_const_mul,integral_sub (integrable β (cube (0 : S)).continuous)
      (integrable_const _)]
    simp
  have hx : Continuous (fun U ↦ β * X U) := continuous_const.mul X.continuous
  simp only [mul_sub β]
  rw [dot_sub_right (source_cont _ _) hx continuous_const]
  unfold dot
  simp_rw [h]
  rw [integral_mul_const,show ∫ U, source M β U ∂law M β = 0 from hz,zero_mul,sub_zero,
    integral_const_mul,integral_finsetSum _ hg]
  unfold sumCross
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (hi q p))]
  exact Finset.sum_congr rfl (fun p _ ↦ integral_finsetSum _ (hi q p))

theorem energy_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 3 ≤ r) :
    (β ^ 2 * raw β (Set.univ : Set Ω) t - sumCross M β r t) ^ 2 ≤
      markPrice / 4 * predictionPrice β r t := by
  let X := model t (chart r 0) (0 : S)
  have h := dot_bound (source_cost he hm hb) (predict he hm hb hM hr)
  have h₁ : Continuous (fun W ↦ β * shell M β t W) :=
    continuous_const.mul (shell_continuous _ _ _)
  have h₂ : Continuous (fun W ↦ β * (X W - mean β X)) :=
    continuous_const.mul (X.continuous.sub continuous_const)
  rw [dot_sub_right (source_cont _ _) h₁ h₂,raw_source,dot_model β r t] at h
  exact h

end
end Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
