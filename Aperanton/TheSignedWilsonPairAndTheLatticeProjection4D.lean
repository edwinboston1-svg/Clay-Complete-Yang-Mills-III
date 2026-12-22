/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
import Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

/-!
# A signed Wilson pair and the projection onto closed lattice forms

Subtract twice the kernel of the projection on the infinite lattice. At
every link, the divergence of this kernel is exactly the signed incidence
of the inserted plaquette. The two terms therefore have the same leading
source. Bound the Laplacian of their difference by the local Wilson
estimates and use the line estimate at the outer boundary.
-/

namespace Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D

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

variable {d K : ℕ}

def planeTile (l : Plane) : CubeFace4D := ⟨(fun _ ↦ false,l),rfl,rfl⟩

theorem tile_offset (l : Plane) : offset (planeTile l) = 0 := by
  ext
  simp [offset,planeTile]

def liftFace (z : S) (p : Face) : P := (atSite z p.1,p.2)

omit [NeZero M] in
theorem tile_moved (z : S) (l : Plane) (x : SiteZ4) :
    moved z (planeTile l) x = liftFace z (x,l) := by
  rw [moved,tile_offset,zero_add]
  rfl

omit [NeZero M] in
theorem tile_origin (z : S) (l : Plane) : origin z (planeTile l) = z := by
  rw [origin,tile_offset,atSite_zero]

def pairTest (β : ℝ) (v : S) (j : Fin 3) (p : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun Z := mean β (normal β (frame v) j p Z)
  map_add' X Y := by
    have hn (Z : C(Ω, ℝ)) := normal_cont β (frame_cont v) j p Z.continuous
    have ha (U : Ω) : normal β (frame v) j p ⇑(X + Y) U =
        normal β (frame v) j p X U + normal β (frame v) j p Y U := by
      simp only [normal,ContinuousMap.coe_add,Pi.add_apply,mul_add]
    simp only [mean,ha,integral_add (integrable β (hn X)) (integrable β (hn Y))]
  map_smul' t X := by
    change mean β (normal β (frame v) j p (t • X)) = t * mean β (normal β (frame v) j p X)
    have ha (U : Ω) : normal β (frame v) j p (t • X) U =
        t * normal β (frame v) j p X U := by
      simp only [normal,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [mean,ha,integral_const_mul]

def signed (β : ℝ) (v z : S) (j : Fin 3) (q : Face) :=
  values (pairTest β v j (liftFace z q)) v z j

theorem signed_pair (β : ℝ) (v z : S) (j : Fin 3) (q : Face) (l : Plane) (x : SiteZ4) :
    signed β v z j q l.1.1 l.1.2 x =
      corr β (frame v) j (liftFace z q) (liftFace z (x,l)) := by
  have he := readFace_eq z v j (planeTile l) x
  rw [tile_origin] at he
  unfold signed values
  change pairTest β v j (liftFace z q)
    (element v j (planeTile l).1.2.1.1 (planeTile l).1.2.1.2 (atSite z x)) = _
  rw [← he]
  change mean β (normal β (frame v) j (liftFace z q)
    (field (frame v) j (moved z (planeTile l) x))) = _
  rw [tile_moved]
  rfl

def difference (β : ℝ) (v z : S) (j : Fin 3) (q : Face) (i k : Fin 4) (x : SiteZ4) :=
  signed β v z j q i k x - 2 * val (globalProj (basis q)) i k x

theorem difference_skew (β : ℝ) (v z : S) (j : Fin 3) (q : Face) (i k : Fin 4) (x : SiteZ4) :
    difference β v z j q k i x = -difference β v z j q i k x := by
  unfold difference signed
  rw [values_skew,val_skew _ k i]
  ring

/-! ## Identification of the divergence source in a chart -/

local notation "lastEdge" => Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.fourth

theorem four_edges (hm : 2 ≤ M) (e : L) (p : P) :
    incidence e p =
      ((if sideB p = e then 1 else 0) - (if lastEdge p = e then 1 else 0)) -
      ((if sideC p = e then 1 else 0) - (if first p = e then 1 else 0)) := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := sides_distinct hm p
  obtain ⟨ha,hb,hc,hd⟩ := signs hm p
  by_cases h : first p = e
  · subst e
    simp [ha,hab.symm,hac.symm,had.symm]
  by_cases h' : sideB p = e
  · subst e
    simp [hb,hab,hbc.symm,hbd.symm]
  by_cases h'' : sideC p = e
  · subst e
    simp [hc,hac,hbc,hcd.symm]
  by_cases he : lastEdge p = e
  · subst e
    simp [hd,had,hbd,hcd]
  have hn : p ∉ linkStaplePlaquettes N e := by
    intro hp
    exact (Finset.mem_filter.mp hp).2.elim h (fun H ↦ H.elim h' (fun T ↦ T.elim h'' he))
  simp [incidence,hn,h,h',h'',he]

omit [NeZero M] in
theorem chart_impulse (hM : width r ≤ M) (z : S) {x y : SiteZ4}
    (hx : infNormZ4 x ≤ r) (hy : infNormZ4 y ≤ r) (a b : Fin 4) :
    (if (atSite z x,a) = (atSite z y,b) then (1 : ℝ) else 0) = impulse y b x a := by
  have hi : atSite z x = atSite z y ↔ x = y :=
    ⟨atSite_inj hM z hx hy,fun e ↦ e ▸ rfl⟩
  simp only [impulse,Prod.mk.injEq,hi]

theorem projection_div (hm : 2 ≤ M) (hM : width r ≤ M) (z : S) {q : Face}
    (hq : infNormZ4 q.1 < r) {y : SiteZ4} (hy : infNormZ4 y ≤ r) (b : Fin 4) :
    coDerivZ4 (val (globalProj (basis q))) b y = incidence (atSite z y,b) (liftFace z q) := by
  obtain ⟨x,⟨⟨i,j⟩,h⟩⟩ := q
  change infNormZ4 x < r at hq
  rw [global_div,← column_dot,real_inner_comm,basis_dot,column_apply,four_edges hm]
  simp only [sideB,sideC,first,Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.fourth,
    liftFace,← atSite_shift,
    chart_impulse hM z ((infNormZ4_shift_le x i).1.trans hq) hy,
    chart_impulse hM z ((infNormZ4_shift_le x j).1.trans hq) hy,fieldStrengthZ4,fwdDiffZ4]
  exact congrArg₂ (fun a b : ℝ ↦ a - b)
    (congrArg (fun a ↦ impulse y b (shiftZ4 x i) j - a) (chart_impulse hM z hq.le hy j b).symm)
    (congrArg (fun a ↦ impulse y b (shiftZ4 x j) i - a) (chart_impulse hM z hq.le hy i b).symm)

theorem difference_div (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (z : S) (j : Fin 3) {q : Face} (hq : infNormZ4 q.1 < r)
    (i : Fin 4) {y : SiteZ4} (hy : infNormZ4 y ≤ r) :
    coDerivZ4 (difference β (chart r z) z j q) i y ^ 2 ≤ divCost β (width r) := by
  have hm' : 2 ≤ M := by omega
  let v := chart r z
  have hd : coDerivZ4 (difference β v z j q) i y =
      coDerivZ4 (signed β v z j q) i y -
      2 * coDerivZ4 (val (globalProj (basis q))) i y := by
    unfold coDerivZ4 bwdDiffZ4 difference
    simp only [← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hin : inside v (width r) (atSite z y,i) := by
    intro k
    exact ⟨(chart_bounds hM z hy k).1,(chart_bounds hM z hy k).2.1⟩
  have hp : inBox4D (width r) ((liftFace z q).1 + v) :=
    fun k ↦ (chart_bounds hM z hq.le k).2.1
  rw [hd,signed,values_div hm',projection_div hm' hM z hq hy]
  exact plain_row he hm hb hin j hp

theorem difference_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (z : S) (j : Fin 3) (q : Face)
    (k i l : Fin 4) {y : SiteZ4} (hy : infNormZ4 y ≤ r) :
    bianchiDefectZ4 (difference β (chart r z) z j q) k i l y ^ 2 ≤ cycleCost β (width r) := by
  let v := chart r z
  have hd : bianchiDefectZ4 (difference β v z j q) k i l y =
      bianchiDefectZ4 (signed β v z j q) k i l y -
      2 * bianchiDefectZ4 (val (globalProj (basis q))) k i l y := by
    unfold bianchiDefectZ4 fwdDiffZ4 difference
    ring
  rw [hd,closed_iff.mp (global_mem _),mul_zero,sub_zero,signed,values_cycle]
  let p := liftFace z q
  let F := cycleDiff v j (atSite z y) k i l
  have hy₁ : inBox4D (width r) (atSite z y + v) := fun t ↦ (chart_bounds hM z hy t).2.1
  have hy₂ : ∀ t, ((atSite z y + v) t).val + 1 < M := fun t ↦ (chart_bounds hM z hy t).2.2
  have hf := signed_estimate he hm hb j v (atSite z y) k i l hy₁ hy₂
  have hh := scaled_sq hb (hf.1.mul (field_cont (frame_cont v) j p)) (hf.pair hb v j p)
  change SqCost β (cycleCost β (width r)) (fun U ↦ β * (F U * field (frame v) j p U)) at hh
  simp_rw [mul_comm (F _)] at hh
  exact cost_mean hh

def projectionPrice (β : ℝ) (R : ℕ) := 32 * divCost β R + 128 * cycleCost β R

theorem difference_lap (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hM : width r ≤ M) (z : S) (j : Fin 3) {q : Face} (hq : infNormZ4 q.1 < r)
    (l k : Fin 4) {x : SiteZ4} (hx : infNormZ4 x < r) :
    lapZ4 (difference β (chart r z) z j q l k) x ^ 2 ≤ projectionPrice β (width r) := by
  let D := difference β (chart r z) z j q
  have hf (i t : Fin 4) : fwdDiffZ4 t (coDerivZ4 D i) x ^ 2 ≤ 4 * divCost β (width r) :=
    diff_sq (difference_div he hm hb hM z j hq i ((infNormZ4_shift_le x t).1.trans hx))
      (difference_div he hm hb hM z j hq i hx.le)
  let T (t : Fin 4) := bwdDiffZ4 t (bianchiDefectZ4 D t l k) x
  have ht (t : Fin 4) : T t ^ 2 ≤ 4 * cycleCost β (width r) :=
    diff_sq (difference_cycle he hm hb hM z j q t l k hx.le)
      (difference_cycle he hm hb hM z j q t l k ((infNormZ4_shift_le x t).2.trans hx))
  have hsum : (∑ t, T t) ^ 2 ≤ 64 * cycleCost β (width r) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) T
    have hh' := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ ht t
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh hh'
    push_cast at hh hh'
    linarith only [hh,hh']
  let X := fwdDiffZ4 l (coDerivZ4 D k) x - fwdDiffZ4 k (coDerivZ4 D l) x
  have hx' : X ^ 2 ≤ 16 * divCost β (width r) :=
    (diff_sq (hf k l) (hf l k)).trans_eq (by ring)
  have hi : -lapZ4 (D l k) x = X - ∑ t, T t :=
    weitzenbock_skewTwoFormZ4 D (difference_skew _ _ _ _ _) l k x
  change lapZ4 (D l k) x ^ 2 ≤ _
  rw [← neg_sq,hi,projectionPrice]
  linarith only [hx',hsum,sq_nonneg (X + ∑ t, T t)]

/-! ## Estimates on the distant average -/

def stencilWeight (K : ℕ) (l : Plane) (x : SiteZ4) : Forms :=
  ∑ y ∈ boxZ4 (2 * K), wgt K y • basis (x + y,l)

theorem stencilWeight_dot (K : ℕ) (l : Plane) (x : SiteZ4) (F : Forms) :
    ⟪stencilWeight K l x,F⟫ = smear K (fun y ↦ F (x + y,l)) := by
  simp only [stencilWeight,sum_inner,real_inner_smul_left,basis_dot,smear]

theorem stencilWeight_sq (K : ℕ) (l : Plane) (x : SiteZ4) :
    ‖stencilWeight K l x‖ ^ 2 = normSq K := by
  rw [← real_inner_self_eq_norm_sq,stencilWeight_dot,smear,normSq]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have h : stencilWeight K l x (x + y,l) = wgt K y := by
    rw [← basis_dot,stencilWeight,inner_sum]
    simp only [real_inner_smul_right,basis_dot,
      HarmonicProjectionOfFourDimensionalLatticeCurls.basis_apply,Prod.mk.injEq,
      add_right_inj,and_true,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq _ y,ite_eq_left hy]
  rw [h,sq]

theorem free_tail (hK : 1 ≤ K) (q : Face) (l : Plane) (x : SiteZ4) :
    (smear K (fun y ↦ globalProj (basis q) (x + y,l))) ^ 2 ≤ 64 / (K : ℝ) ^ 4 := by
  rw [← stencilWeight_dot,← sq_abs]
  have h : ‖globalProj (basis q)‖ ≤ 1 := (global_norm _).trans_eq (basis_norm q)
  have hs := (abs_real_inner_le_norm (stencilWeight K l x) (globalProj (basis q))).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_one _))
  exact (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans
    ((stencilWeight_sq K l x).trans_le (normSq_bounds hK).2)

theorem law_tail (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (q : Face) (l : Plane) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) :
    (smear K (fun y ↦ signed β (chart r z) z j q l.1.1 l.1.2 (x + y))) ^ 2 ≤
      mixConstant / K := by
  let v := chart r z
  let J := pairTest β v j (liftFace z q)
  let Y := displaced r K z j (planeTile l) x
  have hy := displaced_fourth he hm hb hM hK hr.le ht z j (planeTile l) hx
  have hl : J Y ^ 2 ≤ mixConstant / K :=
    cost_mean (mixCost he hm hb v j (liftFace z q) Y hK hy)
  have e : J Y = smear K (fun y ↦ signed β v z j q l.1.1 l.1.2 (x + y)) := by
    simp only [Y,displaced,map_sum,map_smul,smul_eq_mul,readFace_eq,tile_origin,smear]
    rfl
  rw [e] at hl
  exact hl

def freeError (β : ℝ) (r K : ℕ) := 4 * (mixConstant / K + 4 * (64 / (K : ℝ) ^ 4)) +
  2 * smoothingCost K (projectionPrice β (width r))

theorem free_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) {q : Face} (hq : infNormZ4 q.1 < r)
    {p : Face} (hp : p.1 ∈ boxZ4 (2 * d)) :
    (corr β (frame (chart r z)) j (liftFace z q) (liftFace z p) -
      2 * globalProj (basis q) p) ^ 2 ≤ freeError β r K := by
  obtain ⟨x,l⟩ := p
  change x ∈ boxZ4 (2 * d) at hp
  let v := chart r z
  let f := difference β v z j q l.1.1 l.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) :
      lapZ4 f (x + y) ^ 2 ≤ projectionPrice β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hp
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact difference_lap he hm hb hM z j hq _ _ (by omega)
  have hs := scalar_smear hK f x h
  let X := smear K (fun y ↦ signed β v z j q l.1.1 l.1.2 (x + y))
  let Y := smear K (fun y ↦ globalProj (basis q) (x + y,l))
  have hx : X ^ 2 ≤ mixConstant / K := law_tail he hm hb hM hK hr ht z j q l hp
  have hy : Y ^ 2 ≤ 64 / (K : ℝ) ^ 4 := free_tail hK q l x
  have e : smear K (fun y ↦ f (x + y)) = X - 2 * Y := by
    simp only [X,Y,f,difference,val_plane,smear,mul_sub,Finset.sum_sub_distrib,
      mul_left_comm _ (2 : ℝ),Finset.mul_sum]
  rw [e] at hs
  rw [← signed_pair,← val_plane]
  change f x ^ 2 ≤ _
  unfold freeError
  linarith only [hx,hy,hs,sq_nonneg (X + 2 * Y),sq_nonneg (f x - 2 * (X - 2 * Y))]

end
end Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D
