/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheHarmonicDiagonalInTheMeanWilsonResidualPower4D
import Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D

/-!
# The change of the central residual with the exterior fixed

Use the absolute mass of the central residual in the estimate for
two configurations agreeing off the ball. The truncated curl pairs
to zero exactly. The error has one factor of the absolute mass,
one factor of length, and the square of the link bound.

Keep a positive weight on the actual second moments of the signed
residuals in the fourth power estimate. Its reciprocal squared
appears at the link error. The weight can grow with the radius
because the means are controlled by the harmonic diagonal.
-/

namespace Aperanton.AWeightedExteriorComparisonForTheCentralWilsonResidual4D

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
  (fourthBound fourth_defect average_fourth edgePrice edge_moment)
open Aperanton.ExteriorPowerAndTheSecondMomentOfTheConditionalWilsonCube4D
  (source source_sum source_cont source_cost raw_source dot_model same_exterior)
open Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D
  (modelPriceW projected_shell_w)
open Aperanton.ExteriorCurlControlAtTheSquareRootOfTheFaceCount4D
  (power_diff model_nonpos absorb_product)
open Aperanton.TheSourceWeightedInteriorRefreshOfTheWilsonResidual4D
  (fourthSource fourth_source weighted_refresh)
open Aperanton.AWeightedCentralProjectionInTheConditionalWilsonCube4D
  (mass residual_bound centralModelPrice shell_error)
open Aperanton.TheHarmonicDiagonalInTheMeanWilsonResidualPower4D
  (residualPrice mean_power)
open Aperanton.SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D (count3)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (Pot replace replace_curl)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (column_mem)
open Aperanton.LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D (residual_sum)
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

variable {t d K : ℕ} {p : Face} {D E : ℝ}

variable {s : ℕ} {F : Forms} {w : ℝ}

theorem erase_outside (h : InBox s F) (hf : ∑ q ∈ faces s, |F q| ≤ w) (hi : F ∈ (insideSpace t)ᗮ)
    (g : Face → ℝ) (A : Pot) (u : SiteZ4 → ℝ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hg : ∀ p ∈ faces s, |g p - fieldStrengthZ4 A p.2.1.1 p.2.1.2 p.1| ≤ D)
    (ha : ∀ e ∈ edges (s + 1), t < infNormZ4 e.1 → |A e.1 e.2 - fwdDiffZ4 e.2 u e.1| ≤ E) :
    |∑ p ∈ faces s, F p * g p| ≤ w * (D + 4 * E) := by
  let B := replace A u
  let C : Pot := fun x i ↦ if infNormZ4 x ≤ t then B x i else 0
  let f (p : Face) := fieldStrengthZ4 C p.2.1.1 p.2.1.2 p.1
  have hz : (∑ p ∈ faces s, F p * f p) = 0 := by
    unfold f
    rw [test_curl h C]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hx : infNormZ4 e.1 ≤ t
    · rw [hi _ (column_mem ((mem_boxZ4_iff _ _).mpr hx) e.2),mul_zero]
    · rw [show C e.1 e.2 = 0 from ite_eq_right hx,zero_mul]
  have he' (x) (hx : infNormZ4 x ≤ s + 1) (i : Fin 4) : |B x i - C x i| ≤ E := by
    unfold C
    split_ifs with ht
    · rwa [sub_self,abs_zero]
    · rw [sub_zero]
      exact ha (x,i) (edge_mem.mpr hx) (lt_of_not_ge ht)
  have hx (p) (hp : p ∈ faces s) : |g p - f p| ≤ D + 4 * E := by
    have hy : infNormZ4 p.1 ≤ s := face_mem.mp hp
    have h₁ := hg p hp
    rw [←replace_curl A u] at h₁
    have hc (i j : Fin 4) :
        |fwdDiffZ4 i (fun x ↦ B x j) p.1 - fwdDiffZ4 i (fun x ↦ C x j) p.1| ≤ E + E := by
      unfold fwdDiffZ4
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (he' _
        ((infNormZ4_shift_le _ _).1.trans (Nat.succ_le_succ hy)) j)
        (he' _ (Nat.le_succ_of_le hy) j))
    refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
    change |fieldStrengthZ4 B p.2.1.1 p.2.1.2 p.1 - fieldStrengthZ4 C p.2.1.1 p.2.1.2 p.1| ≤ _
    unfold fieldStrengthZ4
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (hc _ _) (hc _ _)).trans_eq (by ring))
  have h₁ (p) (hp : p ∈ faces s) : |F p * (g p - f p)| ≤ |F p| * (D + 4 * E) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx p hp) (abs_nonneg _)
  have h₂ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)
  simp only [mul_sub,Finset.sum_sub_distrib,hz,sub_zero] at h₂
  rw [←Finset.sum_mul] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right hf (by positivity))

variable {A B : Connection} {H : SiteZ4 → G₂}

def coefficient (w : ℝ) (s : ℕ) :=
  w * (24 + 4 * edgeFactor (s + 2))

theorem new_difference (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (hf : InBox s F) (hn : ∑ q ∈ faces s, |F q| ≤ w) (hi : F ∈ (insideSpace t)ᗮ) (j : Fin 3) :
    |signedSum s F A j - signedSum s F B j| ≤ coefficient w s * E ^ 2 := by
  have h := erase_outside hf hn hi (fun p ↦
    coordinate j (TwoWilsonConfigurationsWithACommonExterior4D.hol A p) -
      coordinate j (TwoWilsonConfigurationsWithACommonExterior4D.hol B p))
    (relative A B j) (fun x ↦ -coordinate j (H x))
    (show 0 ≤ 24 * E ^ 2 by positivity)
    (show 0 ≤ edgeFactor (s + 2) * E ^ 2 by unfold edgeFactor; positivity)
    (face_difference ha hb j) (exterior_linear hs he ha hb hm j)
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  refine h.trans_eq ?_
  unfold coefficient
  ring

theorem retain_power (hs : t < s + 2) (he : 0 ≤ E)
    (ha : Short (s + 2) E A) (hb : Short (s + 2) E B) (hm : Matches t (s + 2) A B H)
    (hf : InBox s F) (hn : ∑ q ∈ faces s, |F q| ≤ w) (hi : F ∈ (insideSpace t)ᗮ) :
    (sumPower s F A - sumPower s F B) ^ 2 ≤
      6 * (coefficient w s * E ^ 2) ^ 2 * (sumPower s F A + sumPower s F B) := by
  let X := signedSum s F A
  let Y := signedSum s F B
  have h (j : Fin 3) : (X j ^ 2 - Y j ^ 2) ^ 2 ≤
      (2 * (coefficient w s * E ^ 2) ^ 2) * (X j ^ 2 + Y j ^ 2) := by
    have h₁ : (X j - Y j) ^ 2 ≤ (coefficient w s * E ^ 2) ^ 2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (new_difference hs he ha hb hm hf hn hi j) 2
    have h₂ : (X j + Y j) ^ 2 ≤ 2 * (X j ^ 2 + Y j ^ 2) := by
      linarith only [sq_nonneg (X j - Y j)]
    rw [sq_sub_sq, mul_comm, mul_pow]
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hx := power_diff (X := fun j ↦ X j ^ 2) (Y := fun j ↦ Y j ^ 2)
    (Z := fun j ↦ X j ^ 2 + Y j ^ 2) h
  rw [Fintype.card_fin,Finset.sum_add_distrib] at hx
  refine hx.trans_eq ?_
  unfold sumPower X Y
  push_cast
  ring

variable {U V : Link4D (cube4 M) → SU2Group}

theorem retain_model (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    (hu : Agree t z U V) (he : 0 ≤ E)
    (ha : Short (t + 3) E (links (chart r z) z U 1))
    (hb : Short (t + 3) E (links (chart r z) z V (aligner t (chart r z) z U V))) :
    (model t (chart r z) z U - model t (chart r z) z V) ^ 2 ≤
      (coefficient (mass t) (t+1) * E ^ 2) ^ 2 *
        (-model t (chart r z) z U + -model t (chart r z) z V) := by
  let v := chart r z
  let g := aligner t v z U V
  let X (p : CubeFace4D) := residualPower t v z p U
  let Y (p : CubeFace4D) := residualPower t v z p V
  have h (p : CubeFace4D) : (X p - Y p) ^ 2 ≤
      6 * (coefficient (mass t) (t+1) * E ^ 2) ^ 2 * (X p + Y p) := by
    unfold X Y
    rw [←links_power v z U 1,←links_power v z V g]
    exact retain_power (s := t + 1) (by omega) he ha hb (aligned_links hM hr v z hu)
      (remnant_in t (index_mem t p)) (residual_sum t (p := index p) (offset_bound p))
      (remnant_orthogonal _ _)
  have h₀ := power_diff (X := X) (Y := Y) (Z := fun p ↦ X p + Y p) h
  rw [card_cubeFace4D,Finset.sum_add_distrib] at h₀
  have h₁ : 0 ≤ (∑ p, X p) + ∑ p, Y p := by
    simp only [X,Y,residualPower,ContinuousMap.sum_apply,ContinuousMap.pow_apply]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [model,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
  unfold X Y v at h₀ h₁
  push_cast at h₀
  linarith only [h₀,mul_nonneg (sq_nonneg (coefficient (mass t) (t+1) * E ^ 2)) h₁]

def toll (β Z q : ℝ) (t : ℕ) :=
  Z ^ 4 * β ^ 2 * coefficient (mass t) (t+1) ^ 4 / q ^ 2

theorem weighted_change (hM : width r ≤ M) (hr : t + 3 ≤ r) (z : S)
    (hu : Agree t z U V) (hb : 0 < β) (Z u : ℝ) {q : ℝ} (hq : 0 < q) {Y : Ω → ℝ} (hn : ∀ W, 0 ≤ Y W)
    (hY : ∀ W g, ∀ x, infNormZ4 x ≤ t + 3 → ∀ i,
      len (links (chart r z) z W g x i) ^ 8 ≤ Y W) :
    |Z * u * (β * (model t (chart r z) z U - model t (chart r z) z V))| ≤
      u ^ 4 + q * (β * (-model t (chart r z) z U + -model t (chart r z) z V)) +
        toll β Z q t * (Y U + Y V) := by
  let v := chart r z
  let E := Real.sqrt (Real.sqrt (Real.sqrt (Y U + Y V)))
  have he : 0 ≤ E := Real.sqrt_nonneg _
  have heq : E ^ 8 = Y U + Y V := by
    unfold E
    rw [show 8 = 2 * 2 * 2 from rfl,pow_mul,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (add_nonneg (hn U) (hn V))]
  have hs (W : Ω) (g : G₂) (h : Y W ≤ Y U + Y V) : Short (t + 3) E (links v z W g) := by
    intro x hx i
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) he
      (((hY W g x hx i).trans h).trans_eq heq.symm)
  have h := retain_model hM hr z hu he (hs U 1 (le_add_of_nonneg_right (hn V)))
    (hs V _ (le_add_of_nonneg_left (hn U)))
  let A := β * (coefficient (mass t) (t+1) * E ^ 2) ^ 2 / q
  let X := β * (-model t v z U + -model t v z V)
  have hx : 0 ≤ X := mul_nonneg hb.le
    (add_nonneg (neg_nonneg.mpr (model_nonpos _ _ _ _)) (neg_nonneg.mpr (model_nonpos _ _ _ _)))
  have hh : (β * (model t v z U - model t v z V)) ^ 2 ≤ A * (q * X) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg β)).trans_eq (by
      unfold A X v
      field_simp)
  refine (absorb_product (u := u) (Z := Z) (mul_nonneg hq.le hx)
    (by unfold A; positivity) hh).trans_eq ?_
  rw [←heq]
  unfold A X v toll
  ring

variable {J : (Link4D (cube4 M) → SU2Group) → ℝ}


def refreshBound (β Z q : ℝ) (r K t : ℕ) :=
  fourthSource + 2 * (q * ((3/8) * residualPrice β r K t) +
    toll β Z q t * (edgePrice r t / β ^ 4))

theorem weighted_refresh_model (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d)
    (hpos : 1 ≤ t) {q : ℝ} (hq : 0 < q) (Z : ℝ)
    (hj : Continuous J) (h4 : (∫ U, J U ^ 4 ∂law M β) ≤ fourthSource) :
    let X := model t (chart r 0) (0 : S)
    |Z * dot β J (fun W ↦ β * (X W - average β t 0 X W))| ≤
      refreshBound β Z q r K t := by
  intro X
  have ht' : t + 3 ≤ r := by omega
  obtain ⟨Y,hc,hn,hp,hy⟩ := edge_moment he hm hb hM ht' 0
  let G (U) := J U ^ 4
  let A (U) := q * (β * (-X U))
  let B (U) := toll β Z q t * Y U
  have ha : Continuous A := continuous_const.mul (continuous_const.mul X.continuous.neg)
  have hB : Continuous B := continuous_const.mul hc
  have h (U V : Ω) (hu : Agree t 0 U V) :
      |Z * J U * (β * (X U - X V))| ≤ G U + (A U + B U) + (A V + B V) := by
    refine (weighted_change hM ht' 0 hu hb Z (J U) hq hn hy).trans_eq ?_
    unfold G A B X
    ring
  refine (weighted_refresh β t 0 Z X.continuous (ha.add hB)
    (hj.pow 4) hj h).trans ?_
  rw [integral_add' (integrable β ha) (integrable β hB)]
  refine add_le_add h4 (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) (by norm_num))
  · unfold A
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_power he hm hb hM hK hr ht hs hpos 0) hq.le
  have hp' : (∫ U, Y U ∂law M β) ≤ edgePrice r t / β ^ 4 :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hp)
  unfold B
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp' (by unfold toll; positivity)

def errorBound (β Z q : ℝ) (r K t : ℕ) :=
  Real.sqrt (markPrice / 4 * centralModelPrice β r t) + refreshBound β Z q r K t / Z

theorem pairing_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d)
    (hpos : 1 ≤ t) {q : ℝ} (hq : 0 < q) {Z : ℝ} (hZ : 0 < Z)
    (h2 : SqCost β (markPrice / 4) J) (h4 : (∫ U, J U ^ 4 ∂law M β) ≤ fourthSource) :
    let X := model t (chart r 0) (0 : S)
    |dot β J (fun W ↦ β * shell M β t W) - dot β J (fun U ↦ β * (X U - mean β X))| ≤
      errorBound β Z q r K t := by
  intro X
  have hj := h2.1
  let A (W : Ω) := contrast β t 0 W X
  let B (W : Ω) := β * (X W - average β t 0 X W)
  have ha : Continuous A := contrast_cont β t 0 X
  have hb' : Continuous B := continuous_const.mul (X.continuous.sub (avg_cont β t 0 X.continuous))
  have ha' : Continuous (fun W ↦ β * shell M β t W) :=
    continuous_const.mul (shell_continuous M β t)
  have h₁ : |dot β J (fun W ↦ β * shell M β t W) - dot β J A| ≤
      Real.sqrt (markPrice / 4 * centralModelPrice β r t) := by
    have h := dot_bound h2 (shell_error he hm hb hM
      (show t + 1 ≤ r by omega))
    rw [dot_sub_right hj ha' ha] at h
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)
  have h₂ : |dot β J B| ≤ refreshBound β Z q r K t / Z := by
    have h := weighted_refresh_model he hm hb hM hK hr ht hs hpos hq Z hj h4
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
    (hM : width r ≤ M) (hK : 1 ≤ K) (hr : 2 * d + 14 * K + 1 ≤ r)
    (ht : 32 * (count3 K : ℝ) ^ 3 ≤ β) (hs : t + 1 ≤ 2 * d)
    (hpos : 1 ≤ t) {q : ℝ} (hq : 0 < q) {Z : ℝ} (hZ : 0 < Z) :
    |β ^ 2 * raw β (Set.univ : Set Ω) t - sumCross M β r t| ≤
      errorBound β Z q r K t := by
  rw [←raw_source,←dot_model β r t]
  exact pairing_error he hm hb hM hK hr ht hs hpos hq hZ
    (source_cost he hm hb) (fourth_source he hm hb)

end
end Aperanton.AWeightedExteriorComparisonForTheCentralWilsonResidual4D
