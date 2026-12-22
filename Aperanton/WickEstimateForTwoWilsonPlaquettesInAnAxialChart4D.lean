/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
import Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D

/-!
# A Wick estimate for Wilson plaquettes in one axial chart

Control the cancelled insertion at a distant average using the fourth
moment on lines. Apply the scalar mean value formula at the inner face.
The Pauli identity then gives the coefficient one eighth for the sum of
squares and a separate, explicit price for the squared deficit.
-/

namespace Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D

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

/-! ## The value at the outer shell -/

variable {K d : ℕ} {v : Site4D (cube4 M)} {p q : Plaquette4D (cube4 M)}

def mixConstant := Real.sqrt (productPrice * lineConstant)

theorem mixCost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p : P) (Y : C(Ω, ℝ)) (hK : 1 ≤ K)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    SqCost β (mixConstant / (K : ℝ)) (normal β (frame v) j p Y) := by
  let G (U) := β * Y U ^ 2
  have hg : SqCost β (lineConstant / (K : ℝ) ^ 2) G := by
    refine ⟨continuous_const.mul (Y.continuous.pow 2),?_⟩
    simp only [G,mul_pow,← pow_mul,integral_const_mul]
    exact hy
  have hf := pair_cost he hm hb (frame_cont v) j p p
  have hs := dot_bound hf hg
  have hk : (0 : ℝ) < K := by positivity
  have hp : 0 ≤ productPrice := by unfold productPrice secondPrice; positivity
  have hl := lineConstant_pos
  have hd : dot β (pair β (frame v) j p p) G ≤ mixConstant / (K : ℝ) := by
    refine le_of_sq_le_sq (hs.trans_eq ?_) (by unfold mixConstant; positivity)
    rw [div_pow,mixConstant,Real.sq_sqrt (mul_nonneg hp hl.le)]
    ring
  have h (U) : normal β (frame v) j p Y U ^ 2 = pair β (frame v) j p p U * G U := by
    unfold G pair normal
    ring
  refine ⟨normal_cont β (frame_cont v) j p Y.continuous,?_⟩
  simp_rw [h]
  exact hd

def tailConstant := 2 * (markPrice + productPrice / 4) * mixConstant

theorem test_tail (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p q : P) (Y : C(Ω, ℝ)) (hK : 1 ≤ K)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    testForm β v j p q Y ^ 2 ≤ tailConstant / K := by
  have hx (t : P) := mixCost he hm hb v j t Y hK hy
  let a := inserted β (frame v) j p q Y
  let b := corr β (frame v) j p q / 2 * mean β (normal β (frame v) j q Y)
  have ha : a ^ 2 ≤ markPrice * (mixConstant / (K : ℝ)) :=
    dot_bound (mark_cost he hm hb q) (hx p)
  have hc : (corr β (frame v) j p q / 2) ^ 2 ≤ productPrice / 4 := by
    linarith only [corr_sq he hm hb (frame_cont v) j p q]
  have hb' : b ^ 2 ≤ productPrice / 4 * (mixConstant / (K : ℝ)) := by
    unfold b
    rw [mul_pow]
    exact mul_le_mul hc (cost_mean (hx q)) (sq_nonneg _) ((sq_nonneg _).trans hc)
  change (a - b) ^ 2 ≤ _
  unfold tailConstant
  rw [mul_div_assoc]
  linarith only [ha,hb',sq_nonneg (a + b)]

/-! ## Scalar mean value formula with an error in the Laplacian -/

local notation "pot" => Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells.kernel

theorem scalar_smear (hK : 1 ≤ K) (f : SiteZ4 → ℝ) (x : SiteZ4)
    (h : ∀ y ∈ boxZ4 (2 * K), lapZ4 f (x + y) ^ 2 ≤ a) :
    (f x - smear K (fun y ↦ f (x + y))) ^ 2 ≤ smoothingCost K a := by
  have hz : (0 : SiteZ4) ∈ boxZ4 (2 * K) := by
    rw [mem_boxZ4_iff]
    simp [infNormZ4]
  have hn := (sq_nonneg _).trans (h _ hz)
  have e := representation hK (fun y ↦ f (x + y))
  simp only [add_zero,lap_translate] at e
  let b := ∑ y ∈ boxZ4 (2 * K), pot K y
  have hb : 0 ≤ b := Finset.sum_nonneg fun y _ ↦ kernel_nonneg K y
  have he : f x - smear K (fun y ↦ f (x + y)) =
      -(∑ y ∈ boxZ4 (2 * K), pot K y * lapZ4 f (x + y)) := by
    unfold smear
    linarith only [e]
  rw [he,neg_sq]
  refine (weighted_square _ (pot K) (fun y ↦ lapZ4 f (x + y))
    (fun y _ ↦ kernel_nonneg K y)).trans ?_
  calc
    _ ≤ b * (b * a) := by
      gcongr
      unfold b
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (h y hy) (kernel_nonneg K y)
    _ = b ^ 2 * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (kernel_sum hK) _) hn

omit [NeZero M] in
theorem local_box (hM : width r ≤ M) (z : S) (u : CubeFace4D) {x : SiteZ4}
    (hx : x ∈ boxZ4 (2 * d)) (hr : 2 * d + 1 ≤ r) :
    inBox4D (width r) ((moved z u x).1 + chart r z) :=
  fun i ↦ (chart_bounds hM z ((moved_bound u hx).trans hr) i).2.1

def contactPrice (β : ℝ) (r K : ℕ) :=
  2 * (tailConstant / (K : ℝ) + smoothingCost K (wickPrice β (width r)))

theorem contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (u : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d))
    (hp : inBox4D (width r) (p.1 + chart r z))
    (hq : inBox4D (width r) (q.1 + chart r z)) :
    testForm β (chart r z) j p q (readFace z (chart r z) j u x) ^ 2 ≤
      contactPrice β r K := by
  let v := chart r z
  let J := testForm β v j p q
  let f := values J v (origin z u) j u.1.2.1.1 u.1.2.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) : lapZ4 f (x + y) ^ 2 ≤ wickPrice β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hx
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact contact_cancel he hm hb v (origin z u) j _ _ (x + y) hp hq
      (local_stencil hM z u (by omega))
  have hs := scalar_smear hK f x h
  have hy := displaced_fourth he hm hb hM hK hr.le ht z j u hx
  have hl : J (displaced r K z j u x) ^ 2 ≤ tailConstant / K :=
    test_tail he hm hb v j p q _ hK hy
  have e : J (displaced r K z j u x) = smear K (fun y ↦ f (x + y)) := by
    simp only [displaced,map_sum,map_smul,smul_eq_mul,readFace_eq,smear,f,values,v]
  rw [e] at hl
  rw [readFace_eq]
  change f x ^ 2 ≤ _
  unfold contactPrice
  linarith only [hl,hs,sq_nonneg (f x - 2 * smear K (fun y ↦ f (x + y)))]

/-! ## A Wilson energy covariance and the sum of the squared signed pairs -/

def covariance (β : ℝ) (p q : P) := dot β (mark β q) (mark β p)

def wick (β : ℝ) (v : S) (p q : P) :=
  (∑ j, corr β (frame v) j p q ^ 2) / 8

def small (β : ℝ) (p : P) (U : Ω) := β * defect p U ^ 2

theorem small_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p : P) :
    SqCost β (fourthPrice β) (small β p) := by
  refine ⟨continuous_const.mul ((defect_cont p).pow 2),?_⟩
  rw [fourthPrice,le_div_iff₀ (by positivity : 0 < β ^ 2)]
  have hh := su2_plaquette_moment_bound_4D («N» := N) (p := p) p.2.1.1
    (Or.inl rfl) he hm hb 4
  have hc : Continuous (fun U ↦ (β * defect p U) ^ 4) :=
    (continuous_const.mul (defect_cont p)).pow 4
  have ha : (∫ U, (β * defect p U) ^ 4 ∂law M β) ≤ (6 / Real.exp 1) ^ 4 * 9 := by
    rw [full β hc]
    exact hh.trans_eq (by push_cast; ring)
  simp only [small,mul_pow,← pow_mul,integral_const_mul] at ha ⊢
  convert ha using 1
  ring

theorem corr_swap (β : ℝ) (v : S) (j : Fin 3) (p q : P) :
    corr β (frame v) j q p = corr β (frame v) j p q := by
  unfold corr pair
  simp only [mul_comm (field (frame v) j q _)]

theorem covariance_split (β : ℝ) (v : S) (p q : P) :
    4 * covariance β p q = (∑ j, dot β (mark β q) (pair β (frame v) j p p)) +
      dot β (mark β q) (small β p) := by
  let c := mean β (fun V ↦ β * defect p V)
  let f (j : Fin 3) (U : Ω) := mark β q U * pair β (frame v) j p p U
  let g (U : Ω) := mark β q U * small β p U
  have hf (j) : Continuous (f j) :=
    (mark_cont β q).mul (normal_cont β (frame_cont v) j p (field_cont (frame_cont v) j p))
  have hg : Continuous g := (mark_cont β q).mul (continuous_const.mul ((defect_cont p).pow 2))
  have h (U : Ω) : 4 * (mark β q U * mark β p U) =
      ((∑ j, f j U) + g U) - 4 * c * mark β q U := by
    have hs : 4 * defect p U = (∑ j, field (frame v) j p U ^ 2) + defect p U ^ 2 := by
      have h' := split (frame v p U) (plaquetteHolonomy4D U p)
      unfold defect face field
      unfold power at h'
      linarith only [h']
    change 4 * (mark β q U * (β * defect p U - c)) = _
    simp only [f,g,pair,small,← Finset.mul_sum,← sq]
    linear_combination (mark β q U * β) * hs
  unfold covariance dot
  rw [← integral_const_mul]
  simp_rw [h]
  have hi (j) (_ : j ∈ Finset.univ) := integrable β (hf j)
  have hl : Integrable (fun U ↦ (∑ j, f j U) + g U) (law M β) :=
    (integrable_finsetSum _ hi).add (integrable β hg)
  rw [integral_sub hl ((integrable β (mark_cont β q)).const_mul (4 * c)),
    integral_add (integrable_finsetSum _ hi) (integrable β hg),
    integral_finsetSum _ hi,integral_const_mul,show ∫ U, mark β q U ∂law M β = 0 from mark_mean β q,
    mul_zero,sub_zero]

def wickError (β : ℝ) (r K : ℕ) :=
  (3 * contactPrice β r K + markPrice * fourthPrice β) / 4

theorem wick_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (u : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d))
    (hq : inBox4D (width r) (q.1 + chart r z)) :
    (covariance β (moved z u x) q - wick β (chart r z) (moved z u x) q) ^ 2 ≤
      wickError β r K := by
  let v := chart r z
  let p := moved z u x
  let J (j : Fin 3) := testForm β v j p q (readFace z v j u x)
  have hp := local_box hM z u hx (by omega)
  have hj (j : Fin 3) : J j ^ 2 ≤ contactPrice β r K :=
    contact he hm hb hM hK hr ht z j u hx hp hq
  have h (j : Fin 3) : J j = dot β (mark β q) (pair β (frame v) j p p) -
      corr β (frame v) j p q ^ 2 / 2 := by
    change dot β (mark β q) (pair β (frame v) j p p) -
      corr β (frame v) j p q / 2 * corr β (frame v) j q p = _
    rw [corr_swap β v j p q]
    ring
  let D := dot β (mark β q) (small β p)
  have hd : D ^ 2 ≤ markPrice * fourthPrice β := dot_bound (mark_cost he hm hb q)
    (small_cost he hm hb p)
  have hid : 4 * (covariance β p q - wick β v p q) = J 0 + J 1 + J 2 + D := by
    rw [mul_sub,covariance_split β v p q,wick,Fin.sum_univ_three,Fin.sum_univ_three,
        h,h,h]
    unfold D
    ring
  have hs := four_terms (hj 0) (hj 1) (show (-J 2) ^ 2 ≤ _ from (neg_sq _).trans_le (hj 2))
    (show (-D) ^ 2 ≤ _ from (neg_sq _).trans_le hd)
  rw [sub_neg_eq_add,sub_neg_eq_add,← hid,mul_pow] at hs
  change (covariance β p q - wick β v p q) ^ 2 ≤ _
  unfold wickError
  linarith only [hs]

end
end Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
