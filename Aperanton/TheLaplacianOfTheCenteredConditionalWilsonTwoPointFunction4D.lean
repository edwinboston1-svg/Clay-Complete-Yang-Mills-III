/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Laplacian of the centered conditional Wilson two-point function

Take the difference of the conditional and unconditional plaquette two-point
functions in a single translated axial frame. Its two exterior derivatives
are the centered conditional flux and the centered signed cube difference.
Use the discrete Weitzenböck identity on the integer lattice and bound both
terms on the same box, including all the translates in the stencil.
-/

namespace Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D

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
/-! ## The signed six-term row -/

theorem row_sum (hm : 2 ≤ M) (e : L) (w : P → ℝ) :
    divergence e w = ∑ a : { ν : Fin 4 // ν ≠ e.2 } × Bool,
      incidence e (plaqThrough e a) * w (plaqThrough e a) := by
  let I := { ν : Fin 4 // ν ≠ e.2 } × Bool
  have hcard : (Finset.univ : Finset I).card = 6 := by
    have h3 : ∀ μ₀ : Fin 4, Fintype.card { ν : Fin 4 // ν ≠ μ₀ } = 3 := by decide
    rw [Finset.card_univ,Fintype.card_prod,h3,Fintype.card_bool]
  have hsub : linkStaplePlaquettes N e ⊆ Finset.univ.image (plaqThrough e) := by
    intro p hp
    obtain ⟨a,ha⟩ := exists_plaqThrough_eq e p (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  have he := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_le.trans
      (hcard.trans (card_linkStaplePlaquettes («N» := N) (fun _ ↦ hm) e).symm).le)
  have hinj : Set.InjOn (plaqThrough e) (Finset.univ : Finset I) :=
    Finset.card_image_iff.mp (by rw [← he,card_linkStaplePlaquettes («N» := N) (fun _ ↦ hm),hcard])
  calc
    divergence e w = ∑ p ∈ linkStaplePlaquettes N e, incidence e p * w p := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
        simp only [incidence,hp,↓reduceIte,zero_mul]
    _ = _ := by rw [he,Finset.sum_image hinj]

theorem signs (hm : 2 ≤ M) (p : P) :
    incidence (first p) p = 1 ∧ incidence (sideB p) p = 1 ∧
    incidence (sideC p) p = -1 ∧ incidence (fourth p) p = -1 := by
  obtain ⟨_,hc,hd,hbc,hbd,_⟩ := sides_distinct hm p
  have h₁ : p ∈ linkStaplePlaquettes N (first p) := first_incident p
  have h₂ : p ∈ linkStaplePlaquettes N (sideB p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inl rfl)⟩
  have h₃ : p ∈ linkStaplePlaquettes N (sideC p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inl rfl))⟩
  have h₄ : p ∈ linkStaplePlaquettes N (fourth p) := fourth_incident p
  simp only [incidence,h₁,h₂,h₃,h₄,hc.symm,hd.symm,hbc.symm,hbd.symm,or_true,true_or,
    or_self,true_and,↓reduceIte]

theorem row_explicit (hm : 2 ≤ M) (x v : S) (j : Fin 3) (l : Fin 4) (U : Ω) :
    row (x,l) (frame v) j U = ∑ k : Fin 4,
      (component v j k l (unshiftSite4D x k) U - component v j k l x U) := by
  let f (k : Fin 4) := component v j k l (unshiftSite4D x k) U - component v j k l x U
  have hsum : (∑ k : Fin 4, f k) = ∑ k : { k : Fin 4 // k ≠ l }, f k.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ k ≠ l) f]
    exact add_eq_left.mpr (Finset.sum_eq_zero fun k _ ↦ by
      have hk : k.val = l := not_not.mp k.property
      simp only [f,hk,component_diag,sub_self])
  unfold row
  rw [row_sum hm,Fintype.sum_prod_type,hsum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨k,hk⟩ _
  change k ≠ l at hk
  simp only [Fintype.sum_bool,plaqThrough,Bool.false_eq_true,↓reduceIte]
  rcases lt_or_gt_of_ne hk with h|h
  · let p : P := (x,⟨(k,l),h⟩)
    let q : P := (unshiftSite4D x k,⟨(k,l),h⟩)
    have h₁ : incidence (x,l) p = -1 := (signs hm p).2.2.2
    have h₂ : incidence (x,l) q = 1 := by
      have he : sideB q = (x,l) := by
        change (shiftSite4D (unshiftSite4D x k) k,l) = (x,l)
        rw [shiftSite4D_unshiftSite4D]
      exact he ▸ (signs hm q).2.1
    rw [planeOf_of_gt h,h₁,h₂,← component_face v j p,← component_face v j q]
    dsimp only [p,q,f]
    ring
  · let p : P := (x,⟨(l,k),h⟩)
    let q : P := (unshiftSite4D x k,⟨(l,k),h⟩)
    have h₁ : incidence (x,l) p = 1 := (signs hm p).1
    have h₂ : incidence (x,l) q = -1 := by
      have he : sideC q = (x,l) := by
        change (shiftSite4D (unshiftSite4D x k) k,l) = (x,l)
        rw [shiftSite4D_unshiftSite4D]
      exact he ▸ (signs hm q).2.2.1
    rw [planeOf_of_lt h,h₁,h₂,← component_face v j p,← component_face v j q]
    dsimp only [p,q,f]
    rw [component_skew v j l k,component_skew v j l k]
    ring

/-! ## Pull the Wilson field back to the integer lattice -/

def atSite (o : S) (y : SiteZ4) : S := fun i ↦ o i + (y i : ZMod (N i))

omit [NeZero M] in
theorem atSite_zero (o : S) : atSite o 0 = o := by
  funext i
  simp [atSite]

omit [NeZero M] in
theorem atSite_shift (o : S) (y : SiteZ4) (l : Fin 4) :
    atSite o (shiftZ4 y l) = shiftSite4D (atSite o y) l := by
  funext i
  by_cases h : i = l
  · subst i
    simp [atSite,shiftZ4,shiftSite4D,add_assoc]
  simp [atSite,shiftZ4,shiftSite4D,h]

omit [NeZero M] in
theorem atSite_unshift (o : S) (y : SiteZ4) (l : Fin 4) :
    atSite o (unshiftZ4 y l) = unshiftSite4D (atSite o y) l := by
  funext i
  by_cases h : i = l
  · subst i
    simp [atSite,unshiftZ4,unshiftSite4D,add_sub_assoc]
  simp [atSite,unshiftZ4,unshiftSite4D,h]

/-! ## A centered linear functional on continuous observables -/

def expectation (μ : Measure Ω) [IsFiniteMeasure μ] : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ U, F U ∂μ
  map_add' F H := integral_add
    (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' t F := integral_const_mul t (fun U ↦ F U)

/-- The same unconditional term is removed on every exterior. -/
def contrast (β : ℝ) (r : ℕ) (z : S) (W : Ω) : C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  letI := (ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M r z W).1
  β • (expectation (ballCondGibbsMeasure G₂ χ β M r z W) - expectation (law M β))

theorem contrast_apply (β : ℝ) (r : ℕ) (z : S) (W : Ω) (F : C(Ω, ℝ)) :
    contrast β r z W F = β * (average β r z F W - ∫ U, F U ∂law M β) := by
  unfold TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.average
  rw [← (ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M r z W).2 F F.continuous]
  rfl

theorem contrast_cont (β : ℝ) (r : ℕ) (z : S) (F : C(Ω, ℝ)) :
    Continuous (fun W ↦ contrast β r z W F) := by
  simp_rw [contrast_apply]
  exact continuous_const.mul ((avg_cont β r z F.continuous).sub continuous_const)

theorem average_full (β : ℝ) (r : ℕ) (z : S) {F : Ω → ℝ} (hF : Continuous F) :
    (∫ W, average β r z F W ∂law M β) = ∫ U, F U ∂law M β := by
  rw [full β (avg_cont β r z hF),full β hF]
  exact NestedBallConditionalTowerLaw4D.ymExpect4D_ballCondExpect_eq G₂
    (continuous_charPlaq G₂ su2FundRep) β z hF

theorem contrast_sq (β : ℝ) (r : ℕ) (z : S) (F : C(Ω, ℝ)) (c : ℝ) :
    (∫ W, contrast β r z W F ^ 2 ∂law M β) ≤
      ∫ W, (β * average β r z F W - c) ^ 2 ∂law M β := by
  let a := β * ∫ U, F U ∂law M β
  let X (W : Ω) := contrast β r z W F
  have hc : Continuous X := contrast_cont β r z F
  have hz : (∫ W, X W ∂law M β) = 0 := by
    unfold X
    simp_rw [contrast_apply]
    rw [integral_const_mul,integral_sub (integrable β (avg_cont β r z F.continuous))
      (integrable_const _),average_full β r z F.continuous]
    simp
  have he : (fun W ↦ (β * average β r z F W - c) ^ 2) =
      fun W ↦ X W ^ 2 + 2 * (a - c) * X W + (a - c) ^ 2 := by
    funext W
    unfold X a
    rw [contrast_apply]
    ring
  have hi : Integrable (fun W ↦ X W ^ 2) (law M β) := integrable β (hc.pow 2)
  have hj := (integrable β hc).const_mul (2 * (a - c))
  have hk : Integrable (fun W ↦ X W ^ 2 + 2 * (a-c) * X W) (law M β) := hi.add hj
  rw [he,integral_add hk (integrable_const _),integral_add hi hj,
    integral_const_mul,hz,mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ## Centered two-point function and its exterior derivatives -/

def observable (v : S) (j : Fin 3) (q : P) (l k : Fin 4) (x : S) : C(Ω, ℝ) :=
  ⟨fun U ↦ field (frame v) j q U * component v j l k x U,
    (field_cont (frame_cont v) j q).mul (component_cont v j l k x)⟩

/-- Fix the second face. Move the base of the first relative to o. -/
def twoPoint (β : ℝ) (r : ℕ) (z v o : S) (j : Fin 3) (q : P) (W : Ω)
    (l k : Fin 4) (y : SiteZ4) : ℝ :=
  contrast β r z W (observable v j q l k (atSite o y))

theorem twoPoint_cont (β : ℝ) (r : ℕ) (z v o : S) (j : Fin 3) (q : P)
    (l k : Fin 4) (y : SiteZ4) :
    Continuous (fun W ↦ twoPoint β r z v o j q W l k y) :=
  contrast_cont β r z _

theorem twoPoint_skew (β : ℝ) (r : ℕ) (z v o : S) (j : Fin 3) (q : P) (W : Ω)
    (l k : Fin 4) (y : SiteZ4) :
    twoPoint β r z v o j q W k l y = -twoPoint β r z v o j q W l k y := by
  unfold twoPoint
  rw [← map_neg]
  congr 1
  ext U
  change _ * component v j k l (atSite o y) U = -(_ * component v j l k (atSite o y) U)
  rw [component_skew v j l k,mul_neg]

def fluxC (v : S) (j : Fin 3) (q : P) (e : L) : C(Ω, ℝ) :=
  ⟨flux e (frame v) j q,flux_cont e (frame_cont v) j q⟩

theorem twoPoint_div (hm : 2 ≤ M) (β : ℝ) (r : ℕ) (z v o : S) (j : Fin 3)
    (q : P) (W : Ω) (l : Fin 4) (y : SiteZ4) :
    coDerivZ4 (twoPoint β r z v o j q W) l y =
      contrast β r z W (fluxC v j q (atSite o y,l)) := by
  unfold coDerivZ4 bwdDiffZ4 twoPoint
  simp_rw [atSite_unshift,← map_sub]
  rw [← map_sum,← map_neg]
  congr 1
  ext U
  simp only [ContinuousMap.neg_apply,ContinuousMap.sum_apply,ContinuousMap.sub_apply]
  change -(∑ k : Fin 4, (field (frame v) j q U * component v j k l (atSite o y) U -
    field (frame v) j q U * component v j k l (unshiftSite4D (atSite o y) k) U)) =
    flux (atSite o y,l) (frame v) j q U
  rw [flux,row_explicit hm,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [NeZero M] in
theorem cycle_cont (j : Fin 3) (v x : S) (l k d : Fin 4) :
    Continuous (cycleDiff v j x l k d) :=
  (((component_cont v j k d _).sub (component_cont v j k d x)).add
    ((component_cont v j d l _).sub (component_cont v j d l x))).add
    ((component_cont v j l k _).sub (component_cont v j l k x))

def cycleC (v : S) (j : Fin 3) (q : P) (x : S) (l k d : Fin 4) : C(Ω, ℝ) :=
  ⟨fun U ↦ cycleDiff v j x l k d U * field (frame v) j q U,
    (cycle_cont j v x l k d).mul (field_cont (frame_cont v) j q)⟩

theorem twoPoint_cycle (β : ℝ) (r : ℕ) (z v o : S) (j : Fin 3)
    (q : P) (W : Ω) (l k d : Fin 4) (y : SiteZ4) :
    bianchiDefectZ4 (twoPoint β r z v o j q W) l k d y =
      contrast β r z W (cycleC v j q (atSite o y) l k d) := by
  unfold bianchiDefectZ4 fwdDiffZ4 twoPoint
  simp_rw [atSite_shift,← map_sub,← map_add]
  congr 1
  ext U
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,observable,
    ContinuousMap.coe_mk,cycleC,cycleDiff]
  ring

/-! ## Mean-square estimates in the full Wilson law -/

variable {F H : (Link4D (cube4 M) → SU2Group) → ℝ}

def SqCost (β a : ℝ) (X : Ω → ℝ) : Prop :=
  Continuous X ∧ (∫ W, X W ^ 2 ∂law M β) ≤ a

theorem SqCost.nonneg (hf : SqCost β a F) : 0 ≤ a :=
  (integral_nonneg (fun W ↦ sq_nonneg (F W))).trans hf.2

theorem SqCost.mono (hf : SqCost β a F) (h : a ≤ b) : SqCost β b F :=
  ⟨hf.1,hf.2.trans h⟩

theorem SqCost.neg (hf : SqCost β a F) : SqCost β a (fun W ↦ -F W) := by
  refine ⟨hf.1.neg,?_⟩
  simp only [neg_sq]
  exact hf.2

theorem SqCost.smul (hf : SqCost β a F) (c : ℝ) :
    SqCost β (c ^ 2 * a) (fun W ↦ c * F W) := by
  refine ⟨continuous_const.mul hf.1,?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 (sq_nonneg c)

theorem SqCost.sub (hf : SqCost β a F) (hh : SqCost β b H) :
    SqCost β (2 * (a + b)) (fun W ↦ F W - H W) := by
  have hc : Continuous (fun W ↦ F W - H W) := hf.1.sub hh.1
  have hi : Integrable (fun W ↦ F W ^ 2) (law M β) := integrable β (hf.1.pow 2)
  have hj : Integrable (fun W ↦ H W ^ 2) (law M β) := integrable β (hh.1.pow 2)
  have h : Integrable (fun W ↦ F W ^ 2 + H W ^ 2) (law M β) := hi.add hj
  have ht (W) : (F W - H W) ^ 2 ≤ 2 * (F W ^ 2 + H W ^ 2) := by
    linarith only [sq_nonneg (F W + H W)]
  refine ⟨hc,(integral_mono (integrable β (hc.pow 2)) (h.const_mul _) ht).trans ?_⟩
  rw [integral_const_mul,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hf.2 hh.2) (by norm_num)

theorem SqCost.add (hf : SqCost β a F) (hh : SqCost β b H) :
    SqCost β (2 * (a + b)) (fun W ↦ F W + H W) := by
  simpa only [sub_neg_eq_add] using hf.sub hh.neg

theorem SqCost.sum {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ}
    (hx : ∀ i ∈ s, SqCost β a (X i)) :
    SqCost β ((s.card : ℝ) ^ 2 * a) (fun W ↦ ∑ i ∈ s, X i W) := by
  have hc : Continuous (fun W ↦ ∑ i ∈ s, X i W) :=
    continuous_finsetSum _ fun i hi ↦ (hx i hi).1
  have hd : Continuous (fun W ↦ ∑ i ∈ s, X i W ^ 2) :=
    continuous_finsetSum _ fun i hi ↦ (hx i hi).1.pow 2
  have ht (W) : (∑ i ∈ s, X i W) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, X i W ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ X i W)
  refine ⟨hc,(integral_mono (integrable β (hc.pow 2))
    ((integrable β hd).const_mul _) ht).trans ?_⟩
  have hi (i) (h : i ∈ s) : Integrable (fun W ↦ X i W ^ 2) (law M β) :=
    integrable β ((hx i h).1.pow 2)
  rw [integral_const_mul,integral_finsetSum s hi]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hx i hi).2)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

/-! ## Local defect estimates after removing the unconditional mean -/

def divCost (β : ℝ) (R : ℕ) := (2 * β * fluxBound R + 128 / Real.exp 1 ^ 2) / β ^ 2

def cycleCost (β : ℝ) (R : ℕ) := 4 * bianchiCost R * thirdBound / β

def lapCost (β : ℝ) (R : ℕ) := 32 * divCost β R + 128 * cycleCost β R

theorem div_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (z v o : S) (j : Fin 3) (q : P) (l : Fin 4) (y : SiteZ4)
    (hq : inBox4D R (q.1 + v)) (hy : inside v R (atSite o y, l))
    (hi : ballLinkPred M r z (atSite o y, l)) :
    SqCost β (divCost β R)
      (fun W ↦ coDerivZ4 (twoPoint β r z v o j q W) l y) := by
  have hM : 2 ≤ M := by omega
  simp_rw [twoPoint_div hM]
  let e : L := (atSite o y,l)
  refine ⟨contrast_cont β r z _,(contrast_sq β r z (fluxC v j q e)
    (2 * incidence e q)).trans ?_⟩
  rw [divCost,le_div_iff₀ (by positivity : 0 < β ^ 2),mul_comm]
  exact flat_bound he hm hb z hi hy j hq

theorem cycle_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (r : ℕ) (z v o : S) (j : Fin 3) (q : P) (l k d : Fin 4) (y : SiteZ4)
    (hy : inBox4D R (atSite o y + v)) (h : ∀ i, ((atSite o y + v) i).val + 1 < M) :
    SqCost β (cycleCost β R)
      (fun W ↦ bianchiDefectZ4 (twoPoint β r z v o j q W) l k d y) := by
  simp_rw [twoPoint_cycle]
  refine ⟨contrast_cont β r z _,(contrast_sq β r z (cycleC v j q (atSite o y) l k d) 0).trans ?_⟩
  simp only [sub_zero]
  rw [cycleCost,le_div_iff₀ hb,mul_comm]
  exact conditional_bianchi he hm hb j v (atSite o y) l k d hy h j q r z

/-- The links available for integration by parts and the coordinates
where the signed product may be read without crossing the chart cut. -/
def stencil (r R : ℕ) (z v o : S) (y : SiteZ4) :=
  (∀ l t : Fin 4, (inside v R (atSite o y,l) ∧ ballLinkPred M r z (atSite o y, l)) ∧
    inside v R (atSite o (shiftZ4 y t),l) ∧ ballLinkPred M r z (atSite o (shiftZ4 y t),l)) ∧
  (∀ t : Fin 4, (inBox4D R (atSite o y + v) ∧ (∀ i, ((atSite o y + v) i).val + 1 < M)) ∧
    inBox4D R (atSite o (unshiftZ4 y t) + v) ∧
    (∀ i, ((atSite o (unshiftZ4 y t) + v) i).val + 1 < M))

/-- Mean square of the exact lattice Laplacian after centering. -/
theorem lap_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    {R : ℕ} (z v o : S) (j : Fin 3) (q : P) (l k : Fin 4) (y : SiteZ4)
    (hq : inBox4D R (q.1 + v)) (hs : stencil r R z v o y) :
    SqCost β (lapCost β R) (fun W ↦ lapZ4 (twoPoint β r z v o j q W l k) y) := by
  let K := twoPoint β r z v o j q
  have hd (a t : Fin 4) : SqCost β (4 * divCost β R)
      (fun W ↦ fwdDiffZ4 t (coDerivZ4 (K W) a) y) := by
    obtain ⟨⟨ha,hh⟩,ht,hu⟩ := hs.1 a t
    exact ((div_bound he hm hb z v o j q a _ hq ht hu).sub
      (div_bound he hm hb z v o j q a _ hq ha hh)).mono (le_of_eq (by ring))
  let E (t : Fin 4) (W : Ω) := bwdDiffZ4 t (bianchiDefectZ4 (K W) t l k) y
  have hc (t : Fin 4) : SqCost β (4 * cycleCost β R) (E t) := by
    obtain ⟨⟨ha,hh⟩,ht,hu⟩ := hs.2 t
    exact ((cycle_bound he hm hb r z v o j q t l k _ ha hh).sub
      (cycle_bound he hm hb r z v o j q t l k _ ht hu)).mono (le_of_eq (by ring))
  have ht := SqCost.sum Finset.univ (X := E) (fun t _ ↦ hc t)
  have hw := (((hd k l).sub (hd l k)).sub ht).neg
  have hid (W : Ω) := congrArg Neg.neg (weitzenbock_skewTwoFormZ4 (K W)
    (twoPoint_skew β r z v o j q W) l k y)
  simp only [neg_neg] at hid
  change SqCost β (lapCost β R) (fun W ↦ lapZ4 (K W l k) y)
  simp_rw [hid]
  refine hw.mono (le_of_eq ?_)
  rw [Finset.card_univ,Fintype.card_fin,lapCost]
  push_cast
  ring

/-! ## One translated chart covering the ball -/

open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist torusInfDist)

def chart (r : ℕ) (z : S) : S := fun i ↦ ((r + 1 : ℕ) : ZMod (N i)) - z i

def width (r : ℕ) := 2 * r + 4

omit [NeZero M] in
theorem dist_integer (u : ZMod M) (x : ℤ) :
    torusCoordDist M u (u + (x : ZMod M)) ≤ x.natAbs := by
  unfold torusCoordDist
  cases x with
  | ofNat a =>
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left,Int.ofNat_eq_natCast,Int.cast_natCast,ZMod.val_natCast]
    exact Nat.mod_le _ _
  | negSucc a =>
    refine (min_le_left _ _).trans ?_
    rw [show u - (u + ((Int.negSucc a : ℤ) : ZMod M)) = ((a+1 : ℕ) : ZMod M) by
      rw [Int.cast_negSucc]
      push_cast
      ring,ZMod.val_natCast]
    exact Nat.mod_le _ _

omit [NeZero M] in
theorem atSite_dist (o : S) (y : SiteZ4) :
    torusInfDist M o (atSite o y) ≤ infNormZ4 y := by
  exact Finset.sup_le fun i hi ↦ (dist_integer (M := M) (o i) (y i)).trans
    (Finset.le_sup (f := fun i ↦ (y i).natAbs) hi)

omit [NeZero M] in
theorem chart_formula (z : S) (r : ℕ) (y : SiteZ4) (i : Fin 4) :
    (atSite z y + chart r z) i = (((r + 1 : ℕ) : ℤ) + y i : ℤ) := by
  change z i + (y i : ZMod (N i)) + (((r + 1 : ℕ) : ZMod (N i)) - z i) = _
  push_cast
  ring

omit [NeZero M] in
theorem chart_bounds (hM : width r ≤ M) (z : S) {y : SiteZ4} (hy : infNormZ4 y ≤ r)
    (i : Fin 4) :
    0 < ((atSite z y + chart r z) i).val ∧ ((atSite z y + chart r z) i).val < width r ∧
      ((atSite z y + chart r z) i).val + 1 < M := by
  have hi : (y i).natAbs ≤ r :=
    (Finset.le_sup (f := fun i ↦ (y i).natAbs) (Finset.mem_univ i)).trans hy
  let a : ℤ := ((r + 1 : ℕ) : ℤ) + y i
  have h : 0 < a ∧ a + 1 < (width r : ℤ) := by unfold width a; omega
  have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg h.1.le
  rw [chart_formula]
  change 0 < (a : ZMod M).val ∧ (a : ZMod M).val < width r ∧ (a : ZMod M).val + 1 < M
  have he : (a : ZMod M).val = a.toNat := by
    have heq : (a : ZMod M) = (a.toNat : ZMod M) := by
      rw [← Int.cast_natCast,ha]
    rw [heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [he]
  omega

omit [NeZero M] in
theorem chart_stencil (hM : width r ≤ M) (z : S) {y : SiteZ4} (hy : infNormZ4 y < r) :
    stencil r (width r) z (chart r z) z y := by
  have hh (l : Fin 4) {u : SiteZ4} (hu : infNormZ4 u ≤ r) :
      inside (chart r z) (width r) (atSite z u,l) ∧ ballLinkPred M r z (atSite z u,l) :=
    ⟨fun i ↦ ⟨(chart_bounds hM z hu i).1,(chart_bounds hM z hu i).2.1⟩,
      (atSite_dist z u).trans hu⟩
  have hb {u : SiteZ4} (hu : infNormZ4 u ≤ r) :
      inBox4D (width r) (atSite z u + chart r z) ∧
        ∀ i, ((atSite z u + chart r z) i).val + 1 < M :=
    ⟨fun i ↦ (chart_bounds hM z hu i).2.1,fun i ↦ (chart_bounds hM z hu i).2.2⟩
  exact ⟨fun l t ↦ ⟨hh l hy.le,hh l ((infNormZ4_shift_le y t).1.trans hy)⟩,
    fun t ↦ ⟨hb hy.le,hb ((infNormZ4_shift_le y t).2.trans hy)⟩⟩

/-- On every interior site of the centered integer box, for every test
face based anywhere in that box, the same chart works simultaneously. -/
theorem lap_on_box (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (z : S) (j : Fin 3) (q : P) (l k : Fin 4) {y u : SiteZ4} (hy : infNormZ4 y < r)
    (hu : infNormZ4 u ≤ r) (hq : q.1 = atSite z u) :
    SqCost β (lapCost β (width r))
      (fun W ↦ lapZ4 (twoPoint β r z (chart r z) z j q W l k) y) := by
  apply lap_bound he hm hb z (chart r z) z j q l k y _ (chart_stencil hM z hy)
  rw [hq]
  exact fun i ↦ (chart_bounds hM z hu i).2.1

end
end Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
