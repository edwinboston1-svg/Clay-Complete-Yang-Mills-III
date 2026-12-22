/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D
import Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D

/-!
# Conditional removal of a central Wilson curl

Write the interior projection of a central face as a linear combination
of divergence tests. Its total absolute coefficient grows at most
linearly. For the other factor use the logarithmic absolute sum of the
residual. This controls the conditional square error without either a
face count or a count of inside links.

Apply the same bounds to the mean of the residual power against
the original cube. In this pairing the central terms left after
removing the curls are common to all radii in one chart.
-/

namespace Aperanton.AWeightedCentralProjectionInTheConditionalWilsonCube4D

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
  (basis basis_apply basis_bound basis_norm globalProj global_norm global_eq global_mem harmonic)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (planeTile free_pair freeError tile_moved)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D
  (marked contraction R probe linearResponse remainderSum kernel kernelEnergy kernel_bound
    expand_remainder)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
  (difference difference_div difference_skew signed_pair)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (column_dot basis_dot val_forward Plane)
open Aperanton.LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D
  (fieldSum field_add residual_sum logarithmic central_combination)
open Aperanton.TheCommonInteriorTermsOfTwoWilsonShellEnergies4D
  (rem rem_swap rem_value common shift shift_bound offsetTerm)
local notation "linPrice" => LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D.linear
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

variable {t : ℕ} {p q u : Face}
theorem signed_cost {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {X : ι → Ω → ℝ}
    {c : ι → ℝ} (hx : ∀ i ∈ s, SqCost β a (X i)) (hc : ∑ i ∈ s, |c i| ≤ b) :
    SqCost β (b ^ 2 * a) (fun W ↦ ∑ i ∈ s, c i * X i W) := by
  let Y (i : ι) (W : Ω) := if 0 ≤ c i then X i W else -X i W
  have hy (i) (h : i ∈ s) : SqCost β a (Y i) := by
    by_cases e : 0 ≤ c i
    · simpa only [Y,ite_eq_left e] using hx i h
    simpa only [Y,ite_eq_right e] using (hx i h).neg
  have he (i : ι) (W : Ω) : |c i| * Y i W = c i * X i W := by
    by_cases e : 0 ≤ c i
    · simp only [abs_of_nonneg e,Y,ite_eq_left e]
    simp only [abs_of_neg (lt_of_not_ge e),Y,ite_eq_right e,neg_mul_neg]
  have h := TwoSpatialAveragesForTheWilsonShellEnergy4D.weighted_cost s
    (fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) hy
  simp_rw [he] at h
  obtain ⟨i,hi⟩ := hs
  exact h.mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hc 2) (hx i hi).nonneg)

def divergence (β : ℝ) (r t : ℕ) := linPrice t ^ 2 * divCost β (width r)

theorem one_curl (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3) (hq : q ∈ faces (t + 1))
    (hp : infNormZ4 p.1 ≤ 1) :
    SqCost β (divergence β r t) (fun W ↦ contrast β t z W
      (mode (chart r z) z j q * combo t (chart r z) z j (boxProj t (basis p)))) := by
  let v := chart r z
  let H := matrix β t v z j q
  let C := HarmonicProjectionOfFourDimensionalLatticeCurls.column
  obtain ⟨A,ha,hA⟩ := central_combination t hp
  let X (e : SiteZ4 × Fin 4) (W : Ω) := ⟪C e.1 e.2,H W⟫
  have hx (e) (he' : e ∈ edges t) : SqCost β (divCost β (width r)) (X e) := by
    obtain ⟨y,i⟩ := e
    have hy : infNormZ4 y ≤ t := edge_mem.mp he'
    have hq' : inBox4D (width r) ((liftFace z q).1 + v) :=
      fun k ↦ (chart_bounds hM z ((face_mem.mp hq).trans hr) k).2.1
    have hi : inside v (width r) (atSite z y,i) := by
      intro k
      have h := chart_bounds hM z (hy.trans (by omega)) k
      exact ⟨h.1,h.2.1⟩
    have hs : ballLinkPred M t z (atSite z y,i) := (atSite_dist z y).trans hy
    change SqCost β _ (fun W ↦ ⟪C y i,H W⟫)
    simp_rw [C,H,matrix_div β v z j q _ i hy]
    exact div_bound he hm hb z v z j _ i y hq' hi hs
  have h (W) : contrast β t z W (mode v z j q * combo t v z j (boxProj t (basis p))) =
      ∑ e ∈ edges t, A e.1 e.2 * X e W := by
    rw [matrix_test _ _ _ _ _ _ (inside_in (box_mem t _)),hA]
    simp only [sum_inner,real_inner_smul_left,X,H,C]
  unfold v at h
  simp_rw [h]
  have h' : (edges t).Nonempty := by rw [←Finset.card_pos,edges_count]; positivity
  exact signed_cost _ h' hx ha

def centralPairPrice (β : ℝ) (r t : ℕ) := (2 + logarithmic t) ^ 2 * divergence β r t

theorem strengthened (t : ℕ) (hp : infNormZ4 p.1 ≤ 1) :
    fieldSum t (basis p + remnant t p) ≤ 2 + logarithmic t := by
  have hm : p ∈ faces (t+1) := face_mem.mpr (hp.trans (by omega))
  have h : fieldSum t (basis p) = 1 := by
    unfold fieldSum
    rw [Finset.sum_eq_single_of_mem p hm]
    · simp [basis_apply]
    intro q _ hq
    simp [basis_apply,hq]
  refine (field_add _ _ _).trans ((add_le_add h.le (residual_sum t hp)).trans_eq ?_)
  ring

theorem pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3) (hp : infNormZ4 p.1 ≤ 1) :
    SqCost β (centralPairPrice β r t) (fun W ↦
      contrast β t z W (mode (chart r z) z j p ^ 2) -
      contrast β t z W (combo t (chart r z) z j (remnant t p) ^ 2)) := by
  let v := chart r z
  let F := boxProj t (basis p)
  let H := basis p + remnant t p
  let Y (q : Face) (W : Ω) := contrast β t z W (mode v z j q * combo t v z j F)
  have hs : p ∈ faces (t + 1) := face_mem.mpr (hp.trans (by omega))
  have hx (q) (hq : q ∈ faces (t + 1)) : SqCost β (divergence β r t) (Y q) :=
    one_curl he hm hb hM hr z j hq hp
  have eg : mode v z j p ^ 2 - combo t v z j (remnant t p) ^ 2 =
      combo t v z j H * combo t v z j F := by
    unfold F H
    rw [combo_add,remnant,combo_sub,combo_basis _ _ _ hs]
    ring
  have e (W) : contrast β t z W (mode v z j p ^ 2) -
      contrast β t z W (combo t v z j (remnant t p) ^ 2) =
      ∑ q ∈ faces (t + 1), H q * Y q W := by
    rw [← map_sub,eg,show combo t v z j H =
      ∑ q ∈ faces (t + 1), H q • mode v z j q from rfl,Finset.sum_mul]
    simp only [smul_mul_assoc,map_sum,map_smul,smul_eq_mul,Y]
  unfold v at e
  simp_rw [e]
  exact signed_cost _ ⟨p,hs⟩ hx (strengthened t hp)

theorem face (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (p : CubeFace4D) :
    SqCost β (2 * (9 * centralPairPrice β r t + fourthPrice β)) (fun W ↦
      contrast β t z W (original (chart r z) z p) -
      contrast β t z W (residualPower t (chart r z) z p)) := by
  let v := chart r z
  let X (j : Fin 3) (W : Ω) := contrast β t z W (readFace z v j p 0 ^ 2) -
    contrast β t z W (residualField t v z j p ^ 2)
  have hx (j : Fin 3) : SqCost β (centralPairPrice β r t) (X j) := by
    have h := pair (p := index p) he hm hb hM hr z j (offset_bound p)
    rw [mode_index] at h
    exact h
  have hs : SqCost β (9 * centralPairPrice β r t) (fun W ↦ ∑ j, X j W) := by
    have h := SqCost.sum Finset.univ (X := X) (fun j _ ↦ hx j)
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact h.mono (le_of_eq (by norm_num))
  have heq (W) : contrast β t z W (original v z p) -
      contrast β t z W (residualPower t v z p) = (∑ j, X j W) +
      contrast β t z W (defectC (tile z p) ^ 2) := by
    simp only [original,residualPower,X,map_add,map_sum,Finset.sum_sub_distrib]
    ring
  unfold v at heq
  simp_rw [heq]
  exact hs.add (fourth_cost he hm hb t z (tile z p))

def centralModelPrice (β : ℝ) (r t : ℕ) := (9 * centralPairPrice β r t + fourthPrice β) / 32

theorem shell_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) :
    SqCost β (centralModelPrice β r t)
      (fun W ↦ β * shell M β t W - contrast β t 0 W (model t (chart r 0) 0)) := by
  let X (p : CubeFace4D) (W : Ω) := contrast β t 0 W (original (chart r 0) 0 p) -
    contrast β t 0 W (residualPower t (chart r 0) 0 p)
  have h := (SqCost.sum Finset.univ (X := X)
    (fun p _ ↦ face he hm hb hM hr 0 p)).smul (-(192 : ℝ)⁻¹)
  have heq (W : Ω) : β * shell M β t W - contrast β t 0 W (model t (chart r 0) 0) =
      -(192 : ℝ)⁻¹ * ∑ p, X p W := by
    rw [shell_formula β t (chart r 0),model]
    simp only [map_smul,map_sum,smul_eq_mul,X,Finset.sum_sub_distrib,mul_sub]
  simp_rw [heq]
  rw [Finset.card_univ,card_cubeFace4D] at h
  refine h.mono (le_of_eq ?_)
  unfold centralModelPrice
  push_cast
  ring


/-! ## The same primitive applied to the centered cross terms -/

local notation "col" => HarmonicProjectionOfFourDimensionalLatticeCurls.column

def expense (t : ℕ) (a : ℝ) := linPrice t * Real.sqrt a

theorem remove {D : Fin 4 → Fin 4 → SiteZ4 → ℝ} {g : Face → ℝ}
    (h₀ : infNormZ4 p.1 ≤ 1) (hp : p ∈ faces (t + 1))
    (hd : ∀ i k x, D k i x = -D i k x) (hg : ∀ x l, g (x, l) = D l.1.1 l.1.2 x)
    (h : ∀ i y, infNormZ4 y ≤ t → coDerivZ4 D i y ^ 2 ≤ a) :
    |(∑ u ∈ faces (t+1), remnant t p u * g u) - g p| ≤ expense t a := by
  let Y := sample (t+1) (fun e ↦ D e.2.1.1 e.2.1.2 e.1)
  have hs (u : Face) (hu : u ∈ faces (t+1)) : Y u = g u := by
    obtain ⟨x,l⟩ := u
    rw [hg]
    exact (sample_at ..).trans (ite_eq_left hu)
  have hc (i) (y) (hy : infNormZ4 y ≤ t) :
      ⟪col y i,Y⟫ = coDerivZ4 D i y := by
    rw [column_dot]
    unfold coDerivZ4 bwdDiffZ4
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold Y
    rw [sample_val _ hd _ _ (Nat.le_succ_of_le hy),
      sample_val _ hd _ _ ((infNormZ4_shift_le y k).2.trans (Nat.succ_le_succ hy))]
  have he : (∑ u ∈ faces (t+1), remnant t p u * g u) - g p =
      -⟪boxProj t (basis p),Y⟫ := by
    have hx := dot_sum (remnant_in t hp) Y
    rw [Finset.sum_congr rfl (show ∀ u ∈ faces (t+1), remnant t p u * Y u =
      remnant t p u * g u from fun u hu ↦ by rw [hs _ hu])] at hx
    rw [←hx,remnant,inner_sub_left,basis_dot,hs _ hp]
    ring
  obtain ⟨A,hA,hrep⟩ := central_combination t h₀
  have hloc (e : SiteZ4 × Fin 4) (he' : e ∈ edges t) :
      |A e.1 e.2 * ⟪col e.1 e.2,Y⟫| ≤ |A e.1 e.2| * Real.sqrt a := by
    have hy := edge_mem.mp he'
    rw [abs_mul,hc _ _ hy]
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (h _ _ hy))) (abs_nonneg _)
  rw [he,abs_neg,hrep,sum_inner]
  simp only [real_inner_smul_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hloc).trans ?_)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)

theorem signed_reduced (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r) (z : S) (j : Fin 3)
    (h₀ : infNormZ4 p.1 ≤ 1)
    (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) :
    |linearResponse β t (chart r z) z j q (remnant t p) -
        2 * kernel t p q - shift β (chart r z) z j q p| ≤
      expense t (divCost β (width r)) := by
  let v := chart r z
  have hval (x : SiteZ4) (l : Plane) :
      shift β v z j q (x, l) = difference β v z j q l.1.1 l.1.2 x := by
    unfold difference shift
    rw [signed_pair,val_forward _ l.2]
    rfl
  have hdiv (i y) (hy : infNormZ4 y ≤ t) :=
    difference_div he hm hb hM z j ((face_mem.mp hq).trans_lt hr) i
      (hy.trans (Nat.le_of_succ_le hr.le))
  have hh := remove h₀ hp (difference_skew β v z j q) hval hdiv
  unfold shift at hh
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (remnant t p _) (2 : ℝ),
    ← Finset.mul_sum,TheLatticeHarmonicKernelInTheWilsonShellEnergy4D.kernel_sum hp] at hh
  exact hh

theorem one_remainder (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3)
    (h₀ : infNormZ4 p.1 ≤ 1)
    (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) (hu : u ∈ faces (t + 1)) :
    |(∑ f ∈ faces (t+1), remnant t p f * rem β (chart r z) z j q u f) -
      rem β (chart r z) z j q u p| ≤ expense t (divPrice β (width r)) := by
  let v := chart r z
  have hlocal {p : Face} (h : p ∈ faces (t + 1)) :
      inBox4D (width r) ((liftFace z p).1 + v) :=
    fun i ↦ (chart_bounds hM z ((face_mem.mp h).trans hr) i).2.1
  let J := testForm β v j (liftFace z u) (liftFace z q)
  refine remove h₀ hp (values_skew J v z j) (rem_value β v z j q u) ?_
  intro i y hy
  have hi : inside v (width r) (atSite z y,i) := by
    intro k
    have h := chart_bounds hM z (hy.trans (by omega)) k
    exact ⟨h.1,h.2.1⟩
  rw [values_div (by omega : 2 ≤ M)]
  exact remainder_row he hm hb hi j (hlocal hu) (hlocal hq)

def mass (t : ℕ) := 1 + logarithmic t

theorem residual_bound {g : Face → ℝ} (hp : infNormZ4 p.1 ≤ 1)
    (h : ∀ u ∈ faces (t + 1), |g u| ≤ b) :
    |∑ u ∈ faces (t+1), remnant t p u * g u| ≤ mass t * |b| := by
  have hl (u) (hu : u ∈ faces (t+1)) :
      |remnant t p u * g u| ≤ |remnant t p u| * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((h u hu).trans (le_abs_self _)) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hl).trans ?_)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (residual_sum t hp) (abs_nonneg _)

theorem rem_reduced (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3)
    (h₀ : infNormZ4 p.1 ≤ 1) (hq : q ∈ faces (t + 1)) (hp : p ∈ faces (t + 1)) :
    |remainderSum β t (chart r z) z j q (remnant t p) -
      rem β (chart r z) z j q p p| ≤
        (mass t + 1) * expense t (divPrice β (width r)) := by
  let v := chart r z
  let f := remnant t p
  let g (u w) := rem β v z j q u w
  let B := expense t (divPrice β (width r))
  have hh (u) (hu : u ∈ faces (t + 1)) :
      |(∑ w ∈ faces (t+1), f w * g u w) - g p u| ≤ B := by
    unfold g
    rw [rem_swap β v z j q p u]
    exact one_remainder he hm hb hM hr z j h₀ hq hp hu
  have h := residual_bound h₀ hh
  simp only [f,mul_sub,Finset.sum_sub_distrib] at h
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hh p hp)
  rw [abs_of_nonneg h0] at h
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (∑ u ∈ faces (t+1), f u * g p u) _).trans
    (add_le_add h (one_remainder he hm hb hM hr z j h₀ hq hp hp))

def curlCost (β : ℝ) (r t : ℕ) :=
  (mass t + 1) * expense t (divPrice β (width r)) +
    expense t (divCost β (width r)) *
      (mass t * Real.sqrt productPrice + 2 +
        (Real.sqrt productPrice + 2)) / 2

theorem common_cross (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r) (z : S) (j : Fin 3) (p q : CubeFace4D) :
    |cross β t (chart r z) z p q j - 2 * kernel t (index p) (index q) ^ 2 -
      common β (chart r z) z j (index q) (index p)| ≤
        curlCost β r t + 2 * |kernel t (index p) (index q)| *
          |shift β (chart r z) z j (index q) (index p)| := by
  let v := chart r z
  let y := linearResponse β t v z j (index q) (remnant t (index p))
  let x := kernel t (index p) (index q)
  let w := shift β v z j (index q) (index p)
  let u := rem β v z j (index q) (index p) (index p)
  have hm' : liftFace z (index q) = tile z q := by
    rw [← moved_zero]
    simp only [liftFace,index,moved,add_zero]
  have h₁ : |cross β t v z p q j - y ^ 2 / 2 - u| ≤
      (mass t + 1) * expense t (divPrice β (width r)) := by
    have h := rem_reduced he hm hb hM hr.le z j (p := index p) (offset_bound p)
      (index_mem t q) (index_mem t p)
    rw [←expand_remainder,hm'] at h
    exact h
  have h₂ : |y - 2 * x - w| ≤ expense t (divCost β (width r)) :=
    signed_reduced he hm hb hM hr z j (p := index p) (offset_bound p)
      (index_mem t q) (index_mem t p)
  have hy : |y| ≤ mass t * Real.sqrt productPrice := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg productPrice)]
    exact residual_bound (p := index p) (offset_bound p) (g := R β v z j (index q))
      (t := t) fun p _ ↦ (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt
        (corr_sq he hm hb (frame_cont v) j (liftFace z (index q)) (liftFace z p)))
  have hx : |2 * x| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (kernel_bound t _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (mul_one _)
  have hw : |w| ≤ Real.sqrt productPrice + 2 := shift_bound he hm hb v z j _ _
  have h₃ := (abs_add_le (y + 2*x) w).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hy hx)) hw)
  change |cross β t v z p q j - 2 * x ^ 2 - (u + w ^ 2 / 2)| ≤
    curlCost β r t + 2 * |x| * |w|
  rw [show cross β t v z p q j - 2 * x ^ 2 - (u + w ^ 2 / 2) =
    (cross β t v z p q j - y ^ 2 / 2 - u) + (y - 2 * x - w) * (y + 2*x + w) / 2 +
      2 * x * w by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ ?_)) ?_)
  · rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul h₂ h₃ (abs_nonneg _) ((abs_nonneg _).trans h₂)) (by norm_num)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem common_sumCross (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 < r)
    (hs : ∀ (q p : CubeFace4D) (j : Fin 3),
      |kernel t (index p) (index q)| *
        |shift β (chart r 0) (0 : S) j (index q) (index p)| ≤ a) :
    |sumCross M β r t - kernelEnergy t - offsetTerm M β r| ≤
      (3 / 16) * (curlCost β r t + 2 * a) := by
  let X (q p : CubeFace4D) (j : Fin 3) := cross β t (chart r 0) (0 : S) p q j -
    2 * kernel t (index p) (index q) ^ 2 -
    common β (chart r 0) (0 : S) j (index q) (index p)
  let B := curlCost β r t + 2 * a
  have hx (q p j) : |X q p j| ≤ B := by
    refine (common_cross he hm hb hM hr 0 j p q).trans (by
      rw [mul_assoc (2 : ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs q p j) (by norm_num)))
  have h (q p) : |∑ j, X q p j| ≤ 3 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun j _ ↦ hx q p j)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have g (q) : |∑ p, ∑ j, X q p j| ≤ 24 * (3 * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun p _ ↦ h q p)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
    norm_num
  have e : sumCross M β r t - kernelEnergy t - offsetTerm M β r =
      (48 * 192 : ℝ)⁻¹ * ∑ q, ∑ p, ∑ j, X q p j := by
    simp only [X,sumCross,kernelEnergy,offsetTerm,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    push_cast
    ring
  rw [e,abs_mul]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ g q))) (abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,card_cubeFace4D,nsmul_eq_mul]
  unfold B
  norm_num
  ring

end
end Aperanton.AWeightedCentralProjectionInTheConditionalWilsonCube4D
