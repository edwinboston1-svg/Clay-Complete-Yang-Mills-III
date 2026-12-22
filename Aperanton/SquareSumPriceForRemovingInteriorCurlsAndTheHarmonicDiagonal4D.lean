/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
import Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D

/-!
# The square-sum price for removing the interior curls, and the diagonal of the harmonic projection

`mix_interior` of `RemovingInteriorCurlsFromTheConditionalWilsonPair4D` sums over the faces of the
box with each coefficient bounded by itself, and pays the square of the number of faces. Its own
hypothesis `‖H‖ ≤ 2` bounds the sum of the squares of the coefficients, and the Cauchy–Schwarz
inequality against the coefficients pays the number of faces once.

* `weighted_cost`: a sum `∑ c i * X i` with `∑ c i ^ 2 ≤ A` and every `X i` of cost `a` has cost
  `A * (card * a)`.
* `twoPriceW β r t = 4 * (card (faces (t + 1)) * onePrice β r t)`, and
  `twoPrice_eq : twoPrice β r t = card (faces (t + 1)) * twoPriceW β r t`.
* `mix_interior_w`, `projected_pair_w`, `projected_face_w`, `projected_shell_w`: the statements of
  that module with `twoPriceW` in the place of `twoPrice`, and `modelPriceW` in the place of
  `modelPrice`.
* `harmonic_norm_le`, `harmonic_diagonal`: for a face `(x, l)` with `infNormZ4 x + 8 d + 1 < t` and
  `1 ≤ d`, `‖harmonic t (basis (x, l))‖ ≤ 8 / d ^ 2` and its square is at most `64 / d ^ 4`.
* `harmonic_entry`: for two such faces, the entry of the harmonic projection of one at the other
  is at most `64 / d ^ 4` in absolute value.
-/

namespace Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D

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
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (Face Plane Forms val val_plane basis basis_dot
  globalProj global_norm global_div global_mem closed_iff basis_norm column_dot column_apply
  impulse val_skew)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (liftFace)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (edges insideSpace boxProj box_norm box_mem)
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound (amplitude bounded_combination)
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (shell)
open scoped RealInnerProductSpace
open Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
  (harmonic harmonic_mem harmonic_norm_eq harmonic_eq IsHarmonic)
open Aperanton.InteriorEvaluationOfALatticeHarmonicTwoForm4D (local_bounds)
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

variable {t : ℕ} {p q : Face} {F H : Forms}

/-! ## A weighted sum pays the square sum of its coefficients -/

theorem weighted_cost {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} {c : ι → ℝ} {A : ℝ}
    (hx : ∀ i ∈ s, SqCost β a (X i)) (hc : ∑ i ∈ s, c i ^ 2 ≤ A) :
    SqCost β (A * ((s.card : ℝ) * a)) (fun W ↦ ∑ i ∈ s, c i * X i W) := by
  have hcont : Continuous (fun W ↦ ∑ i ∈ s, c i * X i W) :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hx i hi).1
  have hd : Continuous (fun W ↦ ∑ i ∈ s, X i W ^ 2) :=
    continuous_finsetSum _ fun i hi ↦ (hx i hi).1.pow 2
  have ht (W) : (∑ i ∈ s, c i * X i W) ^ 2 ≤ (∑ i ∈ s, c i ^ 2) * ∑ i ∈ s, X i W ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s c (fun i ↦ X i W)
  have hA0 : 0 ≤ ∑ i ∈ s, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨hcont,(integral_mono (integrable β (hcont.pow 2))
    ((integrable β hd).const_mul _) ht).trans ?_⟩
  have hi (i) (h : i ∈ s) : Integrable (fun W ↦ X i W ^ 2) (law M β) :=
    integrable β ((hx i h).1.pow 2)
  rw [integral_const_mul,integral_finsetSum s hi]
  have hsum : ∑ i ∈ s, ∫ W, X i W ^ 2 ∂law M β ≤ (s.card : ℝ) * a := by
    refine (Finset.sum_le_sum fun i hi ↦ (hx i hi).2).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
  have hs0 : 0 ≤ ∑ i ∈ s, ∫ W, X i W ^ 2 ∂law M β :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun W ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hc hs0).trans
    (mul_le_mul_of_nonneg_left hsum (hA0.trans hc))

/-! ## The price of the two insertions with the face count once -/

def twoPriceW (β : ℝ) (r t : ℕ) := 4 * (((faces (t + 1)).card : ℝ) * onePrice β r t)

theorem twoPrice_eq (β : ℝ) (r t : ℕ) :
    twoPrice β r t = ((faces (t + 1)).card : ℝ) * twoPriceW β r t := by
  unfold twoPrice twoPriceW
  ring

theorem mix_interior_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3)
    (hf : F ∈ insideSpace t) (hn : ‖F‖ ≤ 1) (hh : ‖H‖ ≤ 2) :
    SqCost β (twoPriceW β r t) (fun W ↦ contrast β t z W
      (combo t (chart r z) z j H * combo t (chart r z) z j F)) := by
  let v := chart r z
  let Y (p : Face) (W : Ω) := contrast β t z W (mode v z j p * combo t v z j F)
  have hx (p) (hp : p ∈ faces (t + 1)) : SqCost β (onePrice β r t) (Y p) :=
    one_interior he hm hb hM hr z j hp hf hn
  have hsq : ∑ p ∈ faces (t + 1), H p ^ 2 ≤ 4 :=
    (sq_sum_le (t + 1) H).trans
      ((pow_le_pow_left₀ (norm_nonneg H) hh 2).trans_eq (by norm_num))
  have e (W) : contrast β t z W (combo t v z j H * combo t v z j F) =
      ∑ p ∈ faces (t + 1), H p * Y p W := by
    rw [show combo t v z j H = ∑ p ∈ faces (t + 1), H p • mode v z j p from rfl,
      Finset.sum_mul]
    simp only [smul_mul_assoc,map_sum,map_smul,smul_eq_mul,Y]
  unfold v at e
  simp_rw [e]
  exact weighted_cost _ hx hsq

theorem projected_pair_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3) (hp : p ∈ faces (t + 1)) :
    SqCost β (twoPriceW β r t) (fun W ↦
      contrast β t z W (mode (chart r z) z j p ^ 2) -
      contrast β t z W (combo t (chart r z) z j (remnant t p) ^ 2)) := by
  let v := chart r z
  have hi : ‖boxProj t (basis p)‖ ≤ 1 := (box_norm _ _).trans_eq (basis_norm p)
  have ho : ‖basis p + remnant t p‖ ≤ 2 :=
    (norm_add_le _ _).trans ((add_le_add (basis_norm p).le (remnant_norm t p)).trans_eq
      (by norm_num))
  have hx := mix_interior_w he hm hb hM hr z j (box_mem _ _) hi ho
  have e (W : Ω) : contrast β t z W (mode v z j p ^ 2) -
      contrast β t z W (combo t v z j (remnant t p) ^ 2) =
      contrast β t z W (combo t v z j (basis p + remnant t p) *
        combo t v z j (boxProj t (basis p))) := by
    rw [← map_sub,combo_add,remnant,combo_sub,combo_basis _ _ _ hp]
    congr 1
    ring
  unfold v at e
  simp_rw [e]
  exact hx

theorem projected_face_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (p : CubeFace4D) :
    SqCost β (2 * (9 * twoPriceW β r t + fourthPrice β)) (fun W ↦
      contrast β t z W (original (chart r z) z p) -
      contrast β t z W (residualPower t (chart r z) z p)) := by
  let v := chart r z
  let X (j : Fin 3) (W : Ω) := contrast β t z W (readFace z v j p 0 ^ 2) -
    contrast β t z W (residualField t v z j p ^ 2)
  have hx (j : Fin 3) : SqCost β (twoPriceW β r t) (X j) := by
    have h := projected_pair_w he hm hb hM hr z j (index_mem t p)
    rw [mode_index] at h
    exact h
  have hs : SqCost β (9 * twoPriceW β r t) (fun W ↦ ∑ j, X j W) := by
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

def modelPriceW (β : ℝ) (r t : ℕ) := (9 * twoPriceW β r t + fourthPrice β) / 32

theorem projected_shell_w (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) :
    SqCost β (modelPriceW β r t)
      (fun W ↦ β * shell M β t W - contrast β t 0 W (model t (chart r 0) 0)) := by
  let X (p : CubeFace4D) (W : Ω) := contrast β t 0 W (original (chart r 0) 0 p) -
    contrast β t 0 W (residualPower t (chart r 0) 0 p)
  have h := (SqCost.sum Finset.univ (X := X)
    (fun p _ ↦ projected_face_w he hm hb hM hr 0 p)).smul (-(192 : ℝ)⁻¹)
  have heq (W : Ω) : β * shell M β t W - contrast β t 0 W (model t (chart r 0) 0) =
      -(192 : ℝ)⁻¹ * ∑ p, X p W := by
    rw [shell_formula β t (chart r 0),model]
    simp only [map_smul,map_sum,smul_eq_mul,X,Finset.sum_sub_distrib,mul_sub]
  simp_rw [heq]
  rw [Finset.card_univ,card_cubeFace4D] at h
  refine h.mono (le_of_eq ?_)
  unfold modelPriceW
  push_cast
  ring

/-! ## The diagonal of the harmonic projection at a central face -/

theorem harmonic_norm_le {d : ℕ} {x : SiteZ4} (hd : 1 ≤ d)
    (hx : infNormZ4 x + 8 * d + 1 < t) (l : Plane) :
    ‖harmonic t (basis (x,l))‖ ≤ 8 / (d : ℝ) ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have h1 := (local_bounds hd (harmonic_mem t (basis (x,l))) hx l).1
  have h2 : ‖harmonic t (basis (x,l))‖ ^ 2 = harmonic t (basis (x,l)) (x,l) := by
    rw [harmonic_norm_eq,basis_dot]
  rw [← h2,abs_of_nonneg (sq_nonneg _)] at h1
  rw [le_div_iff₀ hd0]
  rcases (norm_nonneg (harmonic t (basis (x,l)))).eq_or_lt with h0 | h0
  · rw [← h0,zero_mul]
    norm_num
  · have h3 : (d : ℝ) ^ 2 * ‖harmonic t (basis (x,l))‖ ≤ 8 :=
      le_of_mul_le_mul_right (by rw [mul_assoc,← sq]; exact h1) h0
    rw [mul_comm]
    exact h3

theorem harmonic_diagonal {d : ℕ} {x : SiteZ4} (hd : 1 ≤ d)
    (hx : infNormZ4 x + 8 * d + 1 < t) (l : Plane) :
    ‖harmonic t (basis (x,l))‖ ^ 2 ≤ 64 / (d : ℝ) ^ 4 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (harmonic_norm_le hd hx l) 2
  refine h.trans_eq ?_
  rw [div_pow,← pow_mul]
  norm_num

theorem harmonic_entry {d : ℕ} {x y : SiteZ4} (hd : 1 ≤ d)
    (hx : infNormZ4 x + 8 * d + 1 < t) (hy : infNormZ4 y + 8 * d + 1 < t) (l k : Plane) :
    |harmonic t (basis (x,l)) (y,k)| ≤ 64 / (d : ℝ) ^ 4 := by
  have he : harmonic t (basis (x,l)) (y,k) =
      ⟪harmonic t (basis (y,k)),harmonic t (basis (x,l))⟫ := by
    rw [harmonic_eq (harmonic_mem t (basis (x,l))) (basis (y,k)),basis_dot]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul (harmonic_norm_le hd hy k) (harmonic_norm_le hd hx l)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [div_mul_div_comm,← pow_add]
  norm_num

end
end Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D
