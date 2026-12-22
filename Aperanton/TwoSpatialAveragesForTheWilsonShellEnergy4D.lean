/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
import Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells

/-!
# Two spatial averages for the Wilson shell energy

Apply the finite harmonic measure twice to the centered conditional two-point
function. Keep the three Pauli coordinates separately until taking the full
sum of the 24 plaquette deficits. This controls the replacement of the
normalized shell prediction by that of 72 squared signed averages, and
bounds its second moment in terms of unconditional fourth moments.
The chart may extend beyond the ball on whose exterior we condition.

At radii 4, 8, ..., D the sum of the squared errors after multiplying the
predictions by β times the fourth power of the radius is at most a numerical
constant times D^14 / β. The estimate holds for every β at least one and
every even side at least 2D + 4.
-/

namespace Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D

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
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells
  (kernel_nonneg weights_nonneg weights_sum weights_square kernel_mem kernel_sum representation)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_eq shell_continuous raw raw_full)

local notation "wgt" => Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells.weights
local notation "pot" => Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells.kernel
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
/-! ## Positive averages with a squared error budget -/

theorem weighted_square {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * X i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * X i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * X i)
  have he (i) (hi : i ∈ s) : Real.sqrt (w i) * (Real.sqrt (w i) * X i) = w i * X i := by
    rw [← mul_assoc,Real.mul_self_sqrt (hw i hi)]
  have hf (i) (hi : i ∈ s) : (Real.sqrt (w i) * X i) ^ 2 = w i * X i ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl he,Finset.sum_congr rfl (fun i hi ↦ Real.sq_sqrt (hw i hi)),
    Finset.sum_congr rfl hf] at h
  exact h

theorem weighted_cost {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {X : ι → Ω → ℝ} (hx : ∀ i ∈ s, SqCost β a (X i)) :
    SqCost β ((∑ i ∈ s, w i) ^ 2 * a) (fun W ↦ ∑ i ∈ s, w i * X i W) := by
  have hc : Continuous (fun W ↦ ∑ i ∈ s, w i * X i W) :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul (hx i hi).1
  have hd : Continuous (fun W ↦ ∑ i ∈ s, w i * X i W ^ 2) :=
    continuous_finsetSum _ fun i hi ↦ continuous_const.mul ((hx i hi).1.pow 2)
  have ht (W) := weighted_square s w (fun i ↦ X i W) hw
  refine ⟨hc,(integral_mono (integrable β (hc.pow 2))
    ((integrable β hd).const_mul _) ht).trans ?_⟩
  have hi (i) (h : i ∈ s) : Integrable (fun W ↦ w i * X i W ^ 2) (law M β) :=
    (integrable β ((hx i h).1.pow 2)).const_mul (w i)
  rw [integral_const_mul,integral_finsetSum s hi,sq,mul_assoc]
  simp_rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hw)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i h ↦ mul_le_mul_of_nonneg_left (hx i h).2 (hw i h)

def smear (d : ℕ) (f : SiteZ4 → ℝ) := ∑ x ∈ boxZ4 (2 * d), wgt d x * f x

variable {d : ℕ}

theorem smear_cost (hd : 1 ≤ d) {X : SiteZ4 → Ω → ℝ}
    (hx : ∀ x ∈ boxZ4 (2 * d), SqCost β a (X x)) :
    SqCost β a (fun W ↦ smear d (fun x ↦ X x W)) := by
  have ht := weighted_cost _ (wgt d) (fun x _ ↦ weights_nonneg hd x) hx
  rw [weights_sum hd,one_pow,one_mul] at ht
  exact ht

def smoothingCost (d : ℕ) (a : ℝ) := ((d : ℝ) ^ 2 / 2) ^ 2 * a

theorem smoothing (hd : 1 ≤ d) {K : Ω → SiteZ4 → ℝ}
    (h : ∀ x ∈ boxZ4 (2 * d), SqCost β a (fun W ↦ lapZ4 (K W) x)) :
    SqCost β (smoothingCost d a) (fun W ↦ K W 0 - smear d (K W)) := by
  have hw := weighted_cost (boxZ4 (2 * d)) (pot d) (fun x _ ↦ kernel_nonneg d x)
    (X := fun x W ↦ lapZ4 (K W) x) h
  have he (W : Ω) : K W 0 - smear d (K W) =
      -(∑ x ∈ boxZ4 (2 * d), pot d x * lapZ4 (K W) x) := by
    rw [representation hd (K W),smear]
    ring
  have hz : (0 : SiteZ4) ∈ boxZ4 (2 * d) := by
    rw [mem_boxZ4_iff]
    simp [infNormZ4]
  simp_rw [he]
  exact hw.neg.mono (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Finset.sum_nonneg fun x _ ↦ kernel_nonneg d x) (kernel_sum hd) _) (h _ hz).nonneg)

/-! ## Smoothing at the actual base of each of the 24 faces -/

def offset (p : CubeFace4D) : SiteZ4 := fun i ↦ if p.1.1 i then 1 else 0

def moved (z : S) (p : CubeFace4D) (x : SiteZ4) : P :=
  (atSite z (offset p + x),p.1.2)

omit [NeZero M] in
theorem moved_zero (z : S) (p : CubeFace4D) : moved z p 0 = tile z p := by
  refine Prod.ext ?_ rfl
  funext i
  change z i + ((offset p + 0) i : ZMod (N i)) = z i + if p.1.1 i then 1 else 0
  cases h : p.1.1 i <;> simp [offset,h]

theorem moved_bound (p : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) :
    infNormZ4 (offset p + x) ≤ 2 * d + 1 := by
  have ht := (mem_boxZ4_iff _ _).mp hx
  refine Finset.sup_le fun i hi ↦ ?_
  have h : (x i).natAbs ≤ 2 * d :=
    (Finset.le_sup (f := fun i ↦ (x i).natAbs) hi).trans ht
  simp only [Pi.add_apply,offset]
  split <;> omega

theorem lap_translate (f : SiteZ4 → ℝ) (y x : SiteZ4) :
    lapZ4 (fun w ↦ f (y + w)) x = lapZ4 f (y + x) := by
  rw [lapZ4_eq_sum_secondDiff,lapZ4_eq_sum_secondDiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ : y + shiftZ4 x i = shiftZ4 (y + x) i := by
    funext k
    simp [shiftZ4,add_assoc]
  have h₂ : y + unshiftZ4 x i = unshiftZ4 (y + x) i := by
    funext k
    simp [unshiftZ4,add_sub_assoc]
  rw [h₁,h₂]

def readFace (z v : S) (j : Fin 3) (p : CubeFace4D) (x : SiteZ4) : C(Ω, ℝ) :=
  ⟨field (frame v) j (moved z p x),field_cont (frame_cont v) j _⟩

variable {t : ℕ}

def paired (β : ℝ) (r t : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D)
    (W : Ω) (x y : SiteZ4) :=
  contrast β t z W (readFace z (chart r z) j p y * readFace z (chart r z) j p x)

theorem paired_symm (β : ℝ) (r t : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D)
    (W : Ω) (x y : SiteZ4) :
    paired β r t z j p W x y = paired β r t z j p W y x := by
  unfold paired
  rw [mul_comm]

theorem paired_formula (β : ℝ) (r t : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D)
    (W : Ω) (x y : SiteZ4) :
    paired β r t z j p W x y = twoPoint β t z (chart r z) z j (moved z p y) W
      p.1.2.1.1 p.1.2.1.2 (offset p + x) := by
  unfold paired twoPoint
  congr 1
  ext U
  change field _ _ _ U * field (frame (chart r z)) j (moved z p x) U =
    field _ _ _ U * component _ _ _ _ _ U
  rw [← component_face _ _ (moved z p x)]
  rfl

def pairCost (β : ℝ) (r d : ℕ) := smoothingCost d (lapCost β (width r))

theorem smooth_left (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hd : 1 ≤ d) (hr : 2 * d + 1 < t) (ht : t ≤ r) (z : S) (j : Fin 3) (p : CubeFace4D)
    {y : SiteZ4} (hy : y ∈ boxZ4 (2 * d)) :
    SqCost β (pairCost β r d) (fun W ↦ paired β r t z j p W 0 y -
      smear d (fun x ↦ paired β r t z j p W x y)) := by
  apply smoothing hd (K := fun W x ↦ paired β r t z j p W x y)
  intro x hx
  simp_rw [paired_formula,lap_translate]
  have hh : infNormZ4 (offset p + x) < t := (moved_bound p hx).trans_lt hr
  have hi := chart_stencil hM z (hh.trans_le ht)
  have hs : stencil t (width r) z (chart r z) z (offset p + x) := by
    refine ⟨fun l k ↦ ⟨⟨(hi.1 l k).1.1,?_⟩,(hi.1 l k).2.1,?_⟩,hi.2⟩
    · exact (atSite_dist z _).trans hh.le
    exact (atSite_dist z _).trans ((infNormZ4_shift_le _ k).1.trans hh)
  have hy' := (moved_bound p hy).trans (hr.le.trans ht)
  exact lap_bound he hm hb z (chart r z) z j (moved z p y) _ _ _
    (fun i ↦ (chart_bounds hM z hy' i).2.1) hs

/-- A signed spatial average in the common chart. -/
def averaged (r d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) : C(Ω, ℝ) :=
  ∑ x ∈ boxZ4 (2 * d), wgt d x • readFace z (chart r z) j p x

omit [NeZero M] in
theorem averaged_apply (r d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (U : Ω) :
    averaged r d z j p U = smear d (fun x ↦ field (frame (chart r z)) j (moved z p x) U) := by
  simp only [averaged,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    smear,readFace,ContinuousMap.coe_mk]

theorem averaged_square (β : ℝ) (r t d : ℕ) (z : S) (j : Fin 3) (p : CubeFace4D) (W : Ω) :
    contrast β t z W (averaged r d z j p ^ 2) =
      smear d (fun y ↦ smear d (fun x ↦ paired β r t z j p W x y)) := by
  rw [sq,averaged,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
    paired,smear]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem double_smoothing (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hd : 1 ≤ d) (hr : 2 * d + 1 < t) (ht : t ≤ r) (z : S) (j : Fin 3) (p : CubeFace4D) :
    SqCost β (4 * pairCost β r d) (fun W ↦ paired β r t z j p W 0 0 -
      contrast β t z W (averaged r d z j p ^ 2)) := by
  let K := paired β r t z j p
  have hz : (0 : SiteZ4) ∈ boxZ4 (2 * d) := by
    rw [mem_boxZ4_iff]
    simp [infNormZ4]
  have h₁ := smooth_left he hm hb hM hd hr ht z j p hz
  have h₂ := smear_cost hd
    (X := fun y W ↦ K W 0 y - smear d (fun x ↦ K W x y))
    (a := pairCost β r d) (β := β) (fun _ hy ↦ smooth_left he hm hb hM hd hr ht z j p hy)
  have h (W : Ω) : K W 0 0 - contrast β t z W (averaged r d z j p ^ 2) =
      (K W 0 0 - smear d (fun y ↦ K W y 0)) +
      smear d (fun y ↦ K W 0 y - smear d (fun x ↦ K W x y)) := by
    rw [averaged_square]
    have hs (y) : K W y 0 = K W 0 y := paired_symm β r t z j p W y 0
    simp_rw [hs]
    unfold smear K
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  change SqCost β _ (fun W ↦ K W 0 0 - contrast β t z W (averaged r d z j p ^ 2))
  simp_rw [h]
  exact (h₁.add h₂).mono (le_of_eq (by ring))

/-! ## The diagonal term and its exact coefficient -/

def cube (z : S) : C(Ω, ℝ) := ⟨plaqCubeCellField χ z,
  continuous_plaqCubeCellField (continuous_charPlaq G₂ su2FundRep) _⟩

def defectC (q : P) : C(Ω, ℝ) := ⟨defect q,defect_cont q⟩

def original (v z : S) (p : CubeFace4D) : C(Ω, ℝ) :=
  (∑ j : Fin 3, (readFace z v j p 0) ^ 2) + defectC (tile z p) ^ 2

omit [NeZero M] in
theorem original_formula (v z : S) (p : CubeFace4D) (U : Ω) :
    original v z p U = 4 * (2 - χ (plaquetteHolonomy4D U (tile z p))) := by
  rw [original,ContinuousMap.add_apply,ContinuousMap.sum_apply]
  change (∑ j, field (frame v) j (moved z p 0) U ^ 2) + defect (tile z p) U ^ 2 = _
  rw [moved_zero]
  let q := tile z p
  let g := frame v q U
  let u := plaquetteHolonomy4D U q
  change power g u + (2 - χ u) ^ 2 = 4 * (2 - χ u)
  linarith only [PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.split g u]

omit [NeZero M] in
theorem cube_formula (v z : S) :
    cube z = 1 - (192 : ℝ)⁻¹ • ∑ p, original v z p := by
  have h₁ : χ 1 = 2 := by simpa using CarrierSmallBallRate4D.charPlaq_one_dim su2FundRep
  ext U
  simp only [cube,ContinuousMap.coe_mk,plaqCubeCellField,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,
    original_formula,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,card_cubeFace4D,h₁,tile]
  push_cast
  ring

theorem contrast_one (β : ℝ) (r : ℕ) (z : S) (W : Ω) : contrast β r z W 1 = 0 := by
  have hc := continuous_charPlaq G₂ su2FundRep
  obtain ⟨hp,he⟩ := ballCondExpect_eq_integral_gibbs G₂ hc β M r z W
  have ht : Continuous (fun _ : Ω ↦ (1 : ℝ)) := continuous_const
  rw [contrast_apply]
  change β * (ballCondExpect G₂ χ β M r z (fun _ ↦ (1 : ℝ)) W -
    ∫ _U, (1 : ℝ) ∂law M β) = 0
  rw [← he _ ht]
  simp

theorem shell_formula (β : ℝ) (r : ℕ) (v : S) (W : Ω) :
    β * shell M β r W = -(192 : ℝ)⁻¹ * ∑ p, contrast β r 0 W (original v 0 p) := by
  have he : β * shell M β r W = contrast β r 0 W (cube 0) := by
    rw [shell_eq,contrast_apply,full β (cube (0 : S)).continuous]
    rfl
  rw [he,cube_formula v,map_sub,contrast_one,map_smul,map_sum,smul_eq_mul,zero_sub,neg_mul]

theorem contrast_cost (β : ℝ) (r : ℕ) (z : S) (F : C(Ω, ℝ)) :
    SqCost β (β ^ 2 * ∫ U, F U ^ 2 ∂law M β) (fun W ↦ contrast β r z W F) := by
  refine ⟨contrast_cont β r z F,(contrast_sq β r z F 0).trans ?_⟩
  simp only [sub_zero,mul_pow]
  rw [integral_const_mul]
  have h := avg_square β r z F.continuous 0
  simp only [sub_zero] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

def fourthPrice (β : ℝ) := (6 / Real.exp 1) ^ 4 * 9 / β ^ 2

theorem fourth_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (r : ℕ) (z : S) (q : P) :
    SqCost β (fourthPrice β) (fun W ↦ contrast β r z W (defectC q ^ 2)) := by
  refine (contrast_cost β r z (defectC q ^ 2)).mono ?_
  rw [fourthPrice,le_div_iff₀ (by positivity : 0 < β ^ 2)]
  have hh := su2_plaquette_moment_bound_4D («N» := N) (p := q) q.2.1.1
    (Or.inl rfl) he hm hb 4
  have hc : Continuous (fun U ↦ (β * defect q U) ^ 4) :=
    (continuous_const.mul (defect_cont q)).pow 4
  have ha : (∫ U, (β * defect q U) ^ 4 ∂law M β) ≤ (6 / Real.exp 1) ^ 4 * 9 := by
    rw [full β hc]
    exact hh.trans_eq (by push_cast; ring)
  simp_rw [mul_pow] at ha
  rw [integral_const_mul] at ha
  simp only [ContinuousMap.pow_apply,defectC,ContinuousMap.coe_mk,← pow_mul]
  convert ha using 1
  ring

def test (β : ℝ) (r t d : ℕ) (z : S) (p : CubeFace4D) (j : Fin 3) (W : Ω) :=
  contrast β t z W (averaged r d z j p ^ 2)

theorem face_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hd : 1 ≤ d) (hr : 2 * d + 1 < t) (ht : t ≤ r) (z : S) (p : CubeFace4D) :
    SqCost β (2 * (36 * pairCost β r d + fourthPrice β)) (fun W ↦
      contrast β t z W (original (chart r z) z p) - ∑ j, test β r t d z p j W) := by
  let F (j : Fin 3) (W : Ω) := paired β r t z j p W 0 0 - test β r t d z p j W
  have ha : SqCost β (36 * pairCost β r d) (fun W ↦ ∑ j, F j W) := by
    have h := SqCost.sum Finset.univ (X := F)
      (fun j _ ↦ double_smoothing he hm hb hM hd hr ht z j p)
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact h.mono (le_of_eq (by push_cast; ring))
  have heq (W) : contrast β t z W (original (chart r z) z p) - (∑ j, test β r t d z p j W) =
      (∑ j, F j W) + contrast β t z W (defectC (tile z p) ^ 2) := by
    simp only [original,F,paired,sq,map_add,map_sum,Finset.sum_sub_distrib]
    ring
  simp_rw [heq]
  exact ha.add (fourth_cost he hm hb t z (tile z p))

def signal (M : ℕ) [NeZero M] (β : ℝ) (r t d : ℕ) (W : Link4D (cube4 M) → G₂) :=
  -(192 : ℝ)⁻¹ * ∑ p, ∑ j, test β r t d 0 p j W

def shellCost (β : ℝ) (r d : ℕ) := (36 * pairCost β r d + fourthPrice β) / 32

theorem shell_error (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hd : 1 ≤ d) (hr : 2 * d + 1 < t) (ht : t ≤ r) :
    SqCost β (shellCost β r d)
      (fun W ↦ β * shell M β t W - signal M β r t d W) := by
  let F (p : CubeFace4D) (W : Ω) :=
    contrast β t 0 W (original (chart r 0) 0 p) - ∑ j, test β r t d 0 p j W
  have h := (SqCost.sum Finset.univ (X := F)
    (fun p _ ↦ face_error he hm hb hM hd hr ht 0 p)).smul (-(192 : ℝ)⁻¹)
  have heq (W : Ω) : β * shell M β t W - signal M β r t d W =
      -(192 : ℝ)⁻¹ * ∑ p, F p W := by
    rw [shell_formula β t (chart r 0),signal]
    simp only [F,Finset.sum_sub_distrib,mul_sub]
  simp_rw [heq]
  rw [Finset.card_univ,card_cubeFace4D] at h
  refine h.mono (le_of_eq ?_)
  unfold shellCost
  push_cast
  ring

/-! ## From the signed comparison to the shell second moment -/

def fourthSum (M : ℕ) [NeZero M] (β : ℝ) (r d : ℕ) :=
  ∑ p : CubeFace4D, ∑ j : Fin 3, ∫ U, averaged r d (0 : Site4D (cube4 M)) j p U ^ 4 ∂law M β

theorem signal_bound (β : ℝ) (r t d : ℕ) :
    SqCost β (β ^ 2 * fourthSum M β r d / 512) (signal M β r t d) := by
  let T (p : CubeFace4D) (j : Fin 3) := test β r t d (0 : S) p j
  have ht (p j) : Continuous (T p j) := contrast_cont _ _ _ _
  let Y (x : CubeFace4D × Fin 3) := T x.1 x.2
  have hy (x) : Continuous (Y x) := ht _ _
  have hf : Continuous (signal M β r t d) := continuous_const.mul
    (continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun j _ ↦ ht p j)
  have hg : Continuous (fun W ↦ ∑ x, Y x W ^ 2) :=
    continuous_finsetSum _ fun x _ ↦ (hy x).pow 2
  have hsq (W : Ω) : signal M β r t d W ^ 2 ≤ (512 : ℝ)⁻¹ * ∑ x, Y x W ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ -(192 : ℝ)⁻¹)
      (fun x ↦ Y x W)
    have he : (∑ _x : CubeFace4D × Fin 3, (-(192 : ℝ)⁻¹) ^ 2) = (512 : ℝ)⁻¹ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,card_cubeFace4D,
        Fintype.card_fin,nsmul_eq_mul]
      norm_num
    rw [← Finset.mul_sum,he,Fintype.sum_prod_type] at h
    exact h
  refine ⟨hf,(integral_mono (integrable β (hf.pow 2))
    ((integrable β hg).const_mul _) hsq).trans ?_⟩
  have hi (x) (_ : x ∈ Finset.univ) : Integrable (fun W ↦ Y x W ^ 2) (law M β) :=
    integrable β ((hy x).pow 2)
  rw [integral_const_mul,integral_finsetSum _ hi,Fintype.sum_prod_type,div_eq_inv_mul,
    fourthSum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := (contrast_cost β t (0 : S) (averaged r d 0 j p ^ 2)).2
  simp only [ContinuousMap.pow_apply,← pow_mul] at h
  exact h

theorem raw_spatial (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hd : 1 ≤ d) (hr : 2 * d + 1 < t) (ht : t ≤ r) :
    β ^ 2 * raw β (Set.univ : Set Ω) t ≤
      2 * shellCost β r d + β ^ 2 * fourthSum M β r d / 256 := by
  have h := ((shell_error he hm hb hM hd hr ht).add (signal_bound β r t d)).2
  simp only [sub_add_cancel,mul_pow] at h
  have hc : Continuous (fun W ↦ shell M β t W ^ 2) := (shell_continuous _ _ _).pow 2
  rw [integral_const_mul,full β hc,raw_full] at h
  exact h.trans_eq (by ring)

/-! ## Uniform summation of the cost of both replacements -/

theorem flux_scale (hr : 1 ≤ r) :
    fluxBound (width r) ≤ (r : ℝ) ^ 2 * fluxBound 6 := by
  have ht : lengthBound (width r) ≤ (r : ℝ) * lengthBound 6 := by
    have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
    unfold lengthBound width
    push_cast
    linarith only [h]
  have hp : 0 ≤ lengthBound (width r) := by unfold lengthBound; positivity
  have hs := pow_le_pow_left₀ hp ht 2
  unfold fluxBound
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 9216))
    thirdBound_nn).trans_eq ?_
  ring

theorem bianchi_scale (hr : 1 ≤ r) :
    bianchiCost (width r) ≤ (r : ℝ) ^ 2 * bianchiCost 6 := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht : TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width r) ≤
      (r : ℝ) * TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 6 := by
    unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length width
    push_cast
    linarith only [h]
  have hs := pow_le_pow_left₀ (by
    unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
    positivity) ht 2
  unfold bianchiCost unitError
  linarith only [hs,one_le_pow₀ h (n := 2)]

theorem lap_scale (hr : 1 ≤ r) (hb : 1 ≤ β) :
    β * lapCost β (width r) ≤ (r : ℝ) ^ 2 * lapCost 1 6 := by
  have hp : 0 < β := by linarith
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 1 ≤ β * (r : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h)
  have hd : β * divCost β (width r) ≤ (r : ℝ) ^ 2 * divCost 1 6 := by
    let a := 128 / Real.exp 1 ^ 2
    have ha : 0 ≤ a := by unfold a; positivity
    change β * ((2 * β * fluxBound (width r) + a) / β ^ 2) ≤
      (r : ℝ) ^ 2 * ((2 * 1 * fluxBound 6 + a) / 1 ^ 2)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < β ^ 2)]
    norm_num
    have h₁ := mul_le_mul_of_nonneg_left (flux_scale hr) (sq_nonneg β)
    have h₂ := mul_le_mul_of_nonneg_left hu (mul_nonneg hp.le ha)
    linarith only [h₁,h₂]
  have hc : β * cycleCost β (width r) ≤ (r : ℝ) ^ 2 * cycleCost 1 6 := by
    unfold cycleCost
    rw [mul_div_cancel₀ _ hp.ne',div_one]
    linarith only [mul_le_mul_of_nonneg_right (bianchi_scale hr) thirdBound_nn]
  unfold lapCost
  linarith only [hd,hc]

def spatialConstant := shellCost 1 1 1

theorem spatialConstant_nn : 0 ≤ spatialConstant := by
  have h := thirdBound_nn
  have hh := bianchiCost_nn (width 1)
  unfold spatialConstant shellCost pairCost smoothingCost lapCost divCost cycleCost
    fourthPrice fluxBound
  positivity

theorem scaled_cost (hr : 1 ≤ r) (hd : d ≤ r) (hb : 1 ≤ β) :
    β * ((r : ℝ) ^ 8 * shellCost β r d) ≤ (r : ℝ) ^ 14 * spatialConstant := by
  have hp : 0 < β := by linarith
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 1 ≤ β * (r : ℝ) ^ 6 := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h)
  have ha : β * fourthPrice β ≤ (r : ℝ) ^ 6 * fourthPrice 1 := by
    let a := (6 / Real.exp 1) ^ 4 * 9
    have h₁ : 0 ≤ a := by unfold a; positivity
    change β * (a / β ^ 2) ≤ (r : ℝ) ^ 6 * (a / 1 ^ 2)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < β ^ 2)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hp.le h₁)]
  have ht : 0 ≤ lapCost 1 6 := by
    have h₁ := thirdBound_nn
    have h₂ := bianchiCost_nn 6
    unfold lapCost divCost cycleCost fluxBound
    positivity
  have hh : β * pairCost β r d ≤ (r : ℝ) ^ 6 * pairCost 1 1 1 := by
    have h₁ := mul_le_mul_of_nonneg_left (lap_scale hr hb) (pow_nonneg (Nat.cast_nonneg d) 4)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d)
      (show (d : ℝ) ≤ r by exact_mod_cast hd) 4) (mul_nonneg (sq_nonneg (r:ℝ)) ht)
    unfold pairCost smoothingCost
    rw [show width 1 = 6 by rfl]
    push_cast
    linarith only [h₁,h₂]
  unfold spatialConstant shellCost
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    hh (by norm_num : (0:ℝ) ≤ 36)) ha) (pow_nonneg (Nat.cast_nonneg r) 8)]

def radius (k : ℕ) := 4 * 2 ^ k

theorem geom (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (radius k : ℝ) ^ 14 ≤ 2 * (radius n : ℝ) ^ 14 := by
  induction n with
  | zero =>
    norm_num [radius]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : (radius (n+1) : ℝ) = (radius n : ℝ) * 2 := by
      unfold radius
      push_cast
      ring
    rw [he,mul_pow]
    linarith only [ih,pow_nonneg (Nat.cast_nonneg (α := ℝ) (radius n)) 14]

def replacement (M : ℕ) [NeZero M] (β : ℝ) (k : ℕ) :=
  (radius k : ℝ) ^ 8 * ∫ W,
    (β * shell M β (radius k) W - signal M β (radius k) (radius k) (2^k) W) ^ 2 ∂law M β

theorem radius_mono : Monotone radius :=
  fun _ _ h ↦ Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) h)

theorem replacement_sum (he : M = 2 * m) (hm : 2 ≤ m) (hb : 1 ≤ β)
    (n : ℕ) (hM : width (radius n) ≤ M) :
    β * (∑ k ∈ Finset.range (n+1), replacement M β k) ≤
      2 * (radius n : ℝ) ^ 14 * spatialConstant := by
  have hp : 0 < β := by linarith
  have hs (k) (hk : k ∈ Finset.range (n+1)) :
      β * replacement M β k ≤ (radius k : ℝ) ^ 14 * spatialConstant := by
    have ht := radius_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hu : width (radius k) ≤ M := by unfold width at *; omega
    have hd : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by decide)
    have hr : 2 * 2 ^ k + 1 < radius k := by unfold radius; omega
    have hf := (shell_error he hm hp hu hd hr le_rfl).2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
      (pow_nonneg (Nat.cast_nonneg _) 8)) hp.le).trans
        (scaled_cost (by omega : 1 ≤ radius k) (by omega : 2 ^ k ≤ radius k) hb)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (geom n) spatialConstant_nn

/-- Uniform in both torus size and chain length in the indicated window.
The sum charges the change of the normalized prediction, in mean square. -/
theorem uniform_replacement (he : M = 2 * m) (hm : 2 ≤ m)
    (n : ℕ) (hM : width (radius n) ≤ M) (hb : (radius n : ℝ) ^ 14 ≤ β) :
    ∑ k ∈ Finset.range (n+1), replacement M β k ≤ 2 * spatialConstant := by
  have ht : (1 : ℝ) ≤ radius n := by
    have : 0 < radius n := by unfold radius; positivity
    have : 1 ≤ radius n := this
    exact_mod_cast this
  have hp := (one_le_pow₀ ht).trans hb
  apply le_of_mul_le_mul_left _ (show 0 < β by linarith)
  refine (replacement_sum he hm hp n hM).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hb spatialConstant_nn]

end
end Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
