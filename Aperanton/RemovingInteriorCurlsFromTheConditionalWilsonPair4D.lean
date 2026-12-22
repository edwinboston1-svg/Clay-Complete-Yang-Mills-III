/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
import Aperanton.FiniteCurlTestsOnTheIntegerLattice4D

/-!
# Removing the interior Wilson modes from two plaquette insertions

Use the link divergence estimate of the conditional pair against a
compact primitive for the projection onto the inside links. This
replaces each of the two insertions by the orthogonal residual at an
explicit cost. Sum the estimate in all three Pauli coordinates on all
twenty-four faces of the cube.
-/

namespace Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D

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

/-! ## The conditional covariance matrix restricted to a finite chart -/

variable {t : ℕ} {p q : Face} {F H : Forms}

def mode (v z : S) (j : Fin 3) (p : Face) : C(Ω, ℝ) :=
  ⟨field (frame v) j (liftFace z p),field_cont (frame_cont v) j _⟩

def combo (t : ℕ) (v z : S) (j : Fin 3) (F : Forms) : C(Ω, ℝ) :=
  ∑ p ∈ faces (t + 1), F p • mode v z j p

omit [NeZero M] in
theorem combo_sub (t : ℕ) (v z : S) (j : Fin 3) (F H : Forms) :
    combo t v z j (F - H) = combo t v z j F - combo t v z j H := by
  simp only [combo,lp.coeFn_sub,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

omit [NeZero M] in
theorem combo_basis (v z : S) (j : Fin 3) (hp : p ∈ faces (t + 1)) :
    combo t v z j (basis p) = mode v z j p := by
  simp only [combo,HarmonicProjectionOfFourDimensionalLatticeCurls.basis_apply,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',ite_eq_left hp]

def matrix (β : ℝ) (t : ℕ) (v z : S) (j : Fin 3) (q : Face) (W : Ω) :=
  sample (t + 1) (fun p ↦ contrast β t z W (mode v z j q * mode v z j p))

theorem matrix_value (β : ℝ) (v z : S) (j : Fin 3) (q : Face) (W : Ω)
    (i l : Fin 4) {x : SiteZ4} (hx : infNormZ4 x ≤ t + 1) :
    val (matrix β t v z j q W) i l x =
      twoPoint β t z v z j (liftFace z q) W i l x := by
  let D := twoPoint β t z v z j (liftFace z q) W
  have he (p : Face) : mode v z j q * mode v z j p =
      observable v j (liftFace z q) p.2.1.1 p.2.1.2 (atSite z p.1) := by
    ext U
    exact congrArg (field (frame v) j (liftFace z q) U * ·)
      (component_face v j (liftFace z p) U).symm
  unfold matrix
  simp_rw [he]
  exact sample_val (t + 1) (v := D) (twoPoint_skew _ _ _ _ _ _ _ _) i l hx

theorem matrix_div (β : ℝ) (v z : S) (j : Fin 3) (q : Face) (W : Ω)
    (i : Fin 4) {y : SiteZ4} (hy : infNormZ4 y ≤ t) :
    ⟪HarmonicProjectionOfFourDimensionalLatticeCurls.column y i,matrix β t v z j q W⟫ =
      coDerivZ4 (twoPoint β t z v z j (liftFace z q) W) i y := by
  rw [column_dot]
  unfold coDerivZ4 bwdDiffZ4
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrix_value _ _ _ _ _ _ _ _ (Nat.le_succ_of_le hy),
    matrix_value _ _ _ _ _ _ _ _ ((infNormZ4_shift_le y k).2.trans (Nat.succ_le_succ hy))]

theorem matrix_test (β : ℝ) (v z : S) (j : Fin 3) (q : Face) (W : Ω)
    (hf : InBox (t + 1) F) :
    contrast β t z W (mode v z j q * combo t v z j F) = ⟪F,matrix β t v z j q W⟫ := by
  rw [dot_sum hf]
  simp only [combo,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [matrix,sample_at,ite_eq_left hp]

def onePrice (β : ℝ) (r t : ℕ) := ((edges t).card : ℝ) ^ 2 *
  (amplitude (t + 1) ^ 2 * divCost β (width r))

theorem one_interior (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3) (hq : q ∈ faces (t + 1))
    (hf : F ∈ insideSpace t) (hn : ‖F‖ ≤ 1) :
    SqCost β (onePrice β r t) (fun W ↦ contrast β t z W
      (mode (chart r z) z j q * combo t (chart r z) z j F)) := by
  let v := chart r z
  let H := matrix β t v z j q
  let C := HarmonicProjectionOfFourDimensionalLatticeCurls.column
  obtain ⟨A,ha,hA⟩ := bounded_combination hf
  let X (e : SiteZ4 × Fin 4) (W : Ω) := A e.1 e.2 * ⟪C e.1 e.2,H W⟫
  have hx (e) (he' : e ∈ edges t) : SqCost β (amplitude (t + 1) ^ 2 * divCost β (width r))
      (X e) := by
    obtain ⟨y,i⟩ := e
    have hy : infNormZ4 y ≤ t := edge_mem.mp he'
    have hp : inBox4D (width r) ((liftFace z q).1 + v) :=
      fun k ↦ (chart_bounds hM z ((face_mem.mp hq).trans hr) k).2.1
    have hi : inside v (width r) (atSite z y,i) := by
      intro k
      have h := chart_bounds hM z (hy.trans (by omega)) k
      exact ⟨h.1,h.2.1⟩
    have hs : ballLinkPred M t z (atSite z y,i) := (atSite_dist z y).trans hy
    have hu := div_bound he hm hb z v z j _ i y hp hi hs
    have hb' : |A y i| ≤ amplitude (t + 1) :=
      (ha y i).trans ((mul_le_mul_of_nonneg_left hn
        (by unfold amplitude; positivity)).trans_eq (mul_one _))
    have hh : A y i ^ 2 ≤ amplitude (t + 1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb' _
    change SqCost β _ (fun W ↦ A y i * ⟪C y i,H W⟫)
    simp_rw [C,H,matrix_div β v z j q _ i hy]
    exact (hu.smul (A y i)).mono (mul_le_mul_of_nonneg_right hh hu.nonneg)
  have h (W) : contrast β t z W (mode v z j q * combo t v z j F) =
      ∑ e ∈ edges t, X e W := by
    rw [matrix_test _ _ _ _ _ _ (inside_in hf),hA]
    simp only [sum_inner,real_inner_smul_left,X,H,C]
  unfold v at h
  simp_rw [h]
  exact SqCost.sum _ hx

def twoPrice (β : ℝ) (r t : ℕ) := ((faces (t + 1)).card : ℝ) ^ 2 * (4 * onePrice β r t)

theorem mix_interior (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3)
    (hf : F ∈ insideSpace t) (hn : ‖F‖ ≤ 1) (hh : ‖H‖ ≤ 2) :
    SqCost β (twoPrice β r t) (fun W ↦ contrast β t z W
      (combo t (chart r z) z j H * combo t (chart r z) z j F)) := by
  let v := chart r z
  let X (p : Face) (W : Ω) := H p * contrast β t z W (mode v z j p * combo t v z j F)
  have hx (p) (hp : p ∈ faces (t + 1)) : SqCost β (4 * onePrice β r t) (X p) := by
    have h := one_interior he hm hb hM hr z j hp hf hn
    have hs : H p ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        ((HarmonicProjectionOfFourDimensionalLatticeCurls.basis_bound
          p H).trans hh) 2).trans_eq (by norm_num)
    exact (h.smul (H p)).mono (mul_le_mul_of_nonneg_right hs h.nonneg)
  have e (W) : contrast β t z W (combo t v z j H * combo t v z j F) =
      ∑ p ∈ faces (t + 1), X p W := by
    rw [show combo t v z j H = ∑ p ∈ faces (t + 1), H p • mode v z j p from rfl,
      Finset.sum_mul]
    simp only [smul_mul_assoc,map_sum,map_smul,smul_eq_mul,X]
  unfold v at e
  simp_rw [e]
  exact SqCost.sum _ hx

omit [NeZero M] in
theorem combo_add (t : ℕ) (v z : S) (j : Fin 3) (F H : Forms) :
    combo t v z j (F + H) = combo t v z j F + combo t v z j H := by
  simp only [combo,lp.coeFn_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem projected_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (j : Fin 3) (hp : p ∈ faces (t + 1)) :
    SqCost β (twoPrice β r t) (fun W ↦
      contrast β t z W (mode (chart r z) z j p ^ 2) -
      contrast β t z W (combo t (chart r z) z j (remnant t p) ^ 2)) := by
  let v := chart r z
  have hi : ‖boxProj t (basis p)‖ ≤ 1 := (box_norm _ _).trans_eq (basis_norm p)
  have ho : ‖basis p + remnant t p‖ ≤ 2 :=
    (norm_add_le _ _).trans ((add_le_add (basis_norm p).le (remnant_norm t p)).trans_eq
      (by norm_num))
  have hx := mix_interior he hm hb hM hr z j (box_mem _ _) hi ho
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

/-! ## The centered cube and its exterior prediction -/

def index (p : CubeFace4D) : Face := (offset p,p.1.2)

theorem index_mem (t : ℕ) (p : CubeFace4D) : index p ∈ faces (t + 1) :=
  face_mem.mpr ((offset_bound p).trans (by omega))

omit [NeZero M] in
theorem mode_index (v z : S) (j : Fin 3) (p : CubeFace4D) :
    mode v z j (index p) = readFace z v j p 0 := by
  apply ContinuousMap.ext
  intro U
  change field (frame v) j (atSite z (offset p),p.1.2) U =
    field (frame v) j (atSite z (offset p + 0),p.1.2) U
  rw [add_zero]

def residualField (t : ℕ) (v z : S) (j : Fin 3) (p : CubeFace4D) :=
  combo t v z j (remnant t (index p))

def residualPower (t : ℕ) (v z : S) (p : CubeFace4D) :=
  ∑ j, residualField t v z j p ^ 2

theorem projected_face (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) (z : S) (p : CubeFace4D) :
    SqCost β (2 * (9 * twoPrice β r t + fourthPrice β)) (fun W ↦
      contrast β t z W (original (chart r z) z p) -
      contrast β t z W (residualPower t (chart r z) z p)) := by
  let v := chart r z
  let X (j : Fin 3) (W : Ω) := contrast β t z W (readFace z v j p 0 ^ 2) -
    contrast β t z W (residualField t v z j p ^ 2)
  have hx (j : Fin 3) : SqCost β (twoPrice β r t) (X j) := by
    have h := projected_pair he hm hb hM hr z j (index_mem t p)
    rw [mode_index] at h
    exact h
  have hs : SqCost β (9 * twoPrice β r t) (fun W ↦ ∑ j, X j W) := by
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

def model (t : ℕ) (v z : S) : C(Ω, ℝ) :=
  -(192 : ℝ)⁻¹ • ∑ p, residualPower t v z p

def modelPrice (β : ℝ) (r t : ℕ) := (9 * twoPrice β r t + fourthPrice β) / 32

theorem projected_shell (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (hr : t + 1 ≤ r) :
    SqCost β (modelPrice β r t)
      (fun W ↦ β * shell M β t W - contrast β t 0 W (model t (chart r 0) 0)) := by
  let X (p : CubeFace4D) (W : Ω) := contrast β t 0 W (original (chart r 0) 0 p) -
    contrast β t 0 W (residualPower t (chart r 0) 0 p)
  have h := (SqCost.sum Finset.univ (X := X)
    (fun p _ ↦ projected_face he hm hb hM hr 0 p)).smul (-(192 : ℝ)⁻¹)
  have heq (W : Ω) : β * shell M β t W - contrast β t 0 W (model t (chart r 0) 0) =
      -(192 : ℝ)⁻¹ * ∑ p, X p W := by
    rw [shell_formula β t (chart r 0),model]
    simp only [map_smul,map_sum,smul_eq_mul,X,Finset.sum_sub_distrib,mul_sub]
  simp_rw [heq]
  rw [Finset.card_univ,card_cubeFace4D] at h
  refine h.mono (le_of_eq ?_)
  unfold modelPrice
  push_cast
  ring

end
end Aperanton.RemovingInteriorCurlsFromTheConditionalWilsonPair4D
