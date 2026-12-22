/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

/-!
# Contact cancellation for a signed Wilson pair with a plaquette energy insertion
-/

namespace Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D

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
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (weighted_cost)
open Aperanton.ConditionalVarianceShellDecomposition4D (torusInfDist_le_side)

open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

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
/-! ## The scaled deficit and the signed two-point function -/

variable {R : ℕ} {v : Site4D (cube4 M)} {e : Link4D (cube4 M)}
  {p q : Plaquette4D (cube4 M)}
  {B C : Plaquette4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → SU2Group}
  {F H : (Link4D (cube4 M) → SU2Group) → ℝ}

def mean (β : ℝ) (F : Ω → ℝ) := ∫ U, F U ∂law M β

def mark (β : ℝ) (q : P) (U : Ω) :=
  β * defect q U - mean β (fun V ↦ β * defect q V)

def corr (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p q : P) :=
  mean β (pair β B j p q)

def normal (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p : P) (Z : Ω → ℝ) (U : Ω) :=
  β * (field B j p U * Z U)

def inserted (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p q : P) (Z : Ω → ℝ) :=
  dot β (mark β q) (normal β B j p Z)

def remainder (β : ℝ) (v : S) (j : Fin 3) (p q : P) (Z : Ω → ℝ) :=
  inserted β (frame v) j p q Z -
    (corr β (frame v) j p q / 2) * mean β (normal β (frame v) j q Z)

theorem mark_cont (β : ℝ) (q : P) : Continuous (mark β q) :=
  (continuous_const.mul (defect_cont q)).sub continuous_const

omit [NeZero M] in
theorem normal_cont (β : ℝ) (hB : ∀ p, Continuous (B p)) (j : Fin 3) (p : P)
    (hf : Continuous F) : Continuous (normal β B j p F) :=
  continuous_const.mul ((field_cont hB j p).mul hf)

theorem row_continuous (hB : ∀ p, Continuous (B p)) (j : Fin 3) (e : L) :
    Continuous (row e B j) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul (field_cont hB j p)

theorem cost_mean (hf : SqCost β a F) : mean β F ^ 2 ≤ a := by
  have hi : SqCost β 1 (fun _ : Ω ↦ 1) := by
    refine ⟨continuous_const,?_⟩
    simp
  simpa only [dot,mul_one,mean] using dot_bound hf hi

theorem cost_const {c : ℝ} (hc : c ^ 2 ≤ a) : SqCost β a (fun _ : Ω ↦ c) := by
  refine ⟨continuous_const,?_⟩
  simpa using hc

theorem mean_sub (hf : Continuous F) (hh : Continuous H) :
    mean β (fun U ↦ F U - H U) = mean β F - mean β H :=
  integral_sub (integrable β hf) (integrable β hh)

theorem mark_mean (β : ℝ) (q : P) : mean β (mark β q) = 0 := by
  have ht : Continuous (fun U ↦ β * defect q U) := continuous_const.mul (defect_cont q)
  unfold mark
  rw [mean_sub ht continuous_const]
  simp [mean]

def markPrice := 2 * (secondPrice + secondPrice)

theorem mark_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q : P) :
    SqCost β markPrice (mark β q) := by
  have hd := basic_defect he hm hb q
  exact hd.sub (cost_const (cost_mean hd))

theorem corr_sq (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (p q : P) :
    corr β B j p q ^ 2 ≤ productPrice :=
  cost_mean (pair_cost he hm hb hB j p q)

/-! ## Differentiating the extra energy insertion, with the sign at every link -/

theorem defect_deriv (hm : 2 ≤ M) {g : Ω → G₂} (hge : Fixed e g)
    (C : P → Ω → G₂) (i : Fin 3) (q : P) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ defect q (move e g i τ U))
      (incidence e q * field (baseFrame e g C) i q (move e g i t U)) t := by
  by_cases h : q ∈ linkStaplePlaquettes N e
  · have hh := (face_deriv hm h hge i U t).const_sub (2 : ℝ)
    rw [neg_neg,kick_field hm h g C] at hh
    exact hh
  have hh (τ : ℝ) : defect q (move e g i τ U) = defect q U := by
    unfold defect face move
    rw [plaquetteHolonomy4D_linkMul_of_not_mem_staple _ _ _ h]
  simp_rw [hh,incidence,ite_eq_right h,zero_mul]
  exact hasDerivAt_const _ _

theorem mark_deriv (hm : 2 ≤ M) (β : ℝ) {g : Ω → G₂} (hge : Fixed e g)
    (C : P → Ω → G₂) (i : Fin 3) (q : P) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ mark β q (move e g i τ U))
      (β * (incidence e q * field (baseFrame e g C) i q (move e g i t U))) t :=
  ((defect_deriv hm hge C i q U t).const_mul β).sub_const _

theorem inserted_identity (hm : 2 ≤ M) (β : ℝ) (v : S) (j : Fin 3) (p q : P)
    {y : P} (hy : Bypass e y) :
    let B := adapted v e y
    inserted β B j p q (row e B j) =
      incidence e p * dot β (mark β q) (face p) + incidence e q * corr β B j p q := by
  intro B
  let g := fixedSite v e y
  let C := fixedFrames v e y
  let f (U : Ω) := mark β q U * field B j p U
  let df (U : Ω) := incidence e p * (mark β q U * face p U) + incidence e q * pair β B j p q U
  have hg : Continuous g := fixedSite_cont _ _ _
  have hge : Fixed e g := site_fixed hm v hy
  have hce : ∀ t, t ∉ linkStaplePlaquettes N e → Fixed e (C t) :=
    fun t _ ↦ frames_fixed hm v hy t
  have hB : ∀ t, Continuous (B t) := adapted_cont v e y
  have hf : Continuous f := (mark_cont β q).mul (field_cont hB j p)
  have hs : Continuous (fun U ↦ mark β q U * face p U) :=
    (mark_cont β q).mul (face_cont p)
  have ht : Continuous (pair β B j p q) := normal_cont β hB j p (field_cont hB j q)
  have hd : Continuous df := (continuous_const.mul hs).add (continuous_const.mul ht)
  have hh (U t) : HasDerivAt (fun τ ↦ f (move e g j τ U)) (df (move e g j t U)) t := by
    refine ((mark_deriv hm β hge C j q U t).mul (field_deriv hm hge hce j p U t)).congr_deriv ?_
    unfold df pair B adapted g C
    ring
  have he : ballLinkPred M M 0 e := torusInfDist_le_side _ _
  have h := moving_ward hm β 0 he 1 hg hge j hf hd hh
  have hu : Continuous (fun U ↦ β * f U * force e g j U) :=
    (continuous_const.mul hf).mul (force_cont e hg j)
  have hv : Continuous (fun U ↦ df U - β * f U * force e g j U) := hd.sub hu
  have ha := ((ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M M 0 1).2 _ hv).trans h
  change mean β (fun U ↦ df U - β * f U * force e g j U) = 0 at ha
  rw [mean_sub hd hu] at ha
  have heq (U : Ω) : β * f U * force e g j U =
      mark β q U * normal β B j p (row e B j) U := by
    rw [force_divergence hm e g C]
    change β * (mark β q U * field B j p U) * row e B j U =
      mark β q U * (β * (field B j p U * row e B j U))
    ring
  simp_rw [heq] at ha
  refine (sub_eq_zero.mp ha).symm.trans ?_
  unfold mean df
  rw [integral_add ((integrable β hs).const_mul _) ((integrable β ht).const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

/-! ## Bounds on the four errors in the divergence of the remainder -/

theorem plain_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (j : Fin 3) (hq : inBox4D R (q.1 + v)) :
    (mean β (normal β (frame v) j q (row e (frame v) j)) - 2 * incidence e q) ^ 2 ≤
      divCost β R := by
  have hE : ballLinkPred M M 0 e := torusInfDist_le_side _ _
  have hh : SqCost β (divCost β R) (flatError β M 0 v e j q) := by
    refine ⟨flatError_cont _ _ _ _ _ _ _,?_⟩
    rw [divCost,le_div_iff₀ (by positivity : 0 < β ^ 2),mul_comm]
    exact flat_bound he hm hb 0 hE hin j hq
  have ha := cost_mean hh
  have hf := flux_cont e (frame_cont v) j q
  have ht := avg_cont β M 0 hf
  unfold flatError at ha
  have ht' : Continuous (fun W ↦ β *
      TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.average β M 0
        (flux e (frame v) j q) W) := continuous_const.mul ht
  rw [mean_sub ht' continuous_const] at ha
  change ((∫ U, β * flux e (frame v) j q U ∂law M β) - _) ^ 2 ≤ _
  simp only [mean,integral_const_mul,average_full β M 0 hf,integral_const,
    probReal_univ,one_smul] at ha
  rw [integral_const_mul]
  exact ha

theorem corr_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (y : P) (j : Fin 3)
    (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v)) :
    (corr β (frame v) j p q - corr β (adapted v e y) j p q) ^ 2 ≤ changePrice R / β := by
  have h := changePair_bound he hm hb (frame_cont v) (adapted_cont v e y)
    j (frame_close hin y p hp) (frame_close hin y q hq)
  have hh := cost_mean (scaled_sq hb (changePair_cont (frame_cont v)
    (adapted_cont v e y) j p q) h)
  have h₁ := pair_cost he hm hb (frame_cont v) j p q
  have h₂ := pair_cost he hm hb (adapted_cont v e y) j p q
  unfold corr
  rw [← mean_sub h₁.1 h₂.1]
  simp_rw [changePair,mul_sub] at hh
  exact hh

theorem inserted_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (y : P) (j : Fin 3) (q : P) (hp : inBox4D R (p.1 + v)) :
    (inserted β (frame v) j p q (row e (frame v) j) -
      inserted β (adapted v e y) j p q (row e (adapted v e y) j)) ^ 2 ≤
        markPrice * (fluxBound R / β) := by
  have h₁ := flux_cont e (frame_cont v) j p
  have h₂ := flux_cont e (adapted_cont v e y) j p
  have ht := scaled_sq hb (h₁.sub h₂) (flux_error he hm hb hin y j hp)
  change SqCost β (fluxBound R / β) (fun U ↦
    β * (flux e (frame v) j p U - flux e (adapted v e y) j p U)) at ht
  simp_rw [mul_sub] at ht
  have hh := dot_bound (mark_cost he hm hb q) ht
  have h₃ : Continuous (fun U ↦ β * flux e (frame v) j p U) := continuous_const.mul h₁
  have h₄ : Continuous (fun U ↦ β * flux e (adapted v e y) j p U) := continuous_const.mul h₂
  rw [dot_sub_right (mark_cont β q) h₃ h₄] at hh
  exact hh

theorem marked_face (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p q : P) :
    dot β (mark β q) (face p) ^ 2 ≤ markPrice * secondPrice / β ^ 2 := by
  have hh := dot_bound (mark_cost he hm hb q) (basic_defect he hm hb p)
  have hp : Continuous (fun U ↦ mark β q U * face p U) :=
    (mark_cont β q).mul (face_cont p)
  have hm' : dot β (mark β q) (fun U ↦ β * defect p U) =
      -β * dot β (mark β q) (face p) := by
    have hf (U : Ω) : mark β q U * (β * defect p U) =
        β * (2 * mark β q U - mark β q U * face p U) := by unfold defect; ring
    unfold dot
    simp_rw [hf]
    rw [integral_const_mul,integral_sub ((integrable β (mark_cont β q)).const_mul 2)
      (integrable β hp),integral_const_mul,show (∫ U, mark β q U ∂law M β) = 0 from mark_mean β q]
    ring
  rw [hm',mul_pow,neg_sq] at hh
  rwa [le_div_iff₀ (by positivity : 0 < β ^ 2),mul_comm]

theorem four_terms {a b c d X Y Z W : ℝ} (ha : a ^ 2 ≤ X) (hb : b ^ 2 ≤ Y)
    (hc : c ^ 2 ≤ Z) (hd : d ^ 2 ≤ W) :
    (a + b - c - d) ^ 2 ≤ 4 * (X + Y + Z + W) := by
  linarith only [ha,hb,hc,hd,sq_nonneg (a - b),sq_nonneg (c - d),
    sq_nonneg (a + b + c + d)]

def divPrice (β : ℝ) (R : ℕ) :=
  4 * (markPrice * (fluxBound R / β) + markPrice * secondPrice / β ^ 2 +
    changePrice R / β + productPrice / 4 * divCost β R)

theorem remainder_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (j : Fin 3)
    (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v)) :
    remainder β v j p q (row e (frame v) j) ^ 2 ≤ divPrice β R := by
  obtain ⟨y,hy⟩ := bypass_exists e
  have h₁ := inserted_change he hm hb hin y j q hp
  have hs (a b : ℝ) (ha : a ^ 2 ≤ b) (p : P) :
      (incidence e p * a) ^ 2 ≤ b := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (incidence_bound e p)).trans ha
  have h₂ := hs _ _ (marked_face he hm hb p q) p
  have h₃ := hs _ _ (corr_change he hm hb hin y j hp hq) q
  let c := corr β (frame v) j p q
  have hc : (c / 2) ^ 2 ≤ productPrice / 4 := by
    have h : c ^ 2 ≤ productPrice := corr_sq he hm hb (frame_cont v) j p q
    linarith only [h]
  let a := mean β (normal β (frame v) j q (row e (frame v) j)) - 2 * incidence e q
  have h₄ : (c / 2 * a) ^ 2 ≤ productPrice / 4 * divCost β R := by
    rw [mul_pow]
    exact mul_le_mul hc (plain_row he hm hb hin j hq) (sq_nonneg a)
      ((sq_nonneg _).trans hc)
  have hh := four_terms h₁ h₂ h₃ h₄
  rw [inserted_identity (by omega) β v j p q hy] at hh
  unfold c a at hh
  unfold remainder divPrice
  convert hh using 2
  ring

def cycPrice (β : ℝ) (R : ℕ) :=
  2 * (markPrice * cycleCost β R + productPrice / 4 * cycleCost β R)

theorem remainder_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p q : P) (x : S) (l k d : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    remainder β v j p q (cycleDiff v j x l k d) ^ 2 ≤ cycPrice β R := by
  let F := cycleDiff v j x l k d
  have hf := signed_estimate he hm hb j v x l k d hx h
  have ht (p : P) : SqCost β (cycleCost β R) (normal β (frame v) j p F) := by
    have hh := scaled_sq hb (hf.1.mul (field_cont (frame_cont v) j p)) (hf.pair hb v j p)
    change SqCost β (cycleCost β R) (fun U ↦ β * (F U * field (frame v) j p U)) at hh
    simp_rw [mul_comm (F _)] at hh
    exact hh
  let c := corr β (frame v) j p q
  have hc : (c / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : c ^ 2 ≤ productPrice := corr_sq he hm hb (frame_cont v) j p q
    linarith only [h']
  let a := inserted β (frame v) j p q F
  let b := c / 2 * mean β (normal β (frame v) j q F)
  have ha : a ^ 2 ≤ markPrice * cycleCost β R := dot_bound (mark_cost he hm hb q) (ht p)
  have hb' : b ^ 2 ≤ productPrice / 4 * cycleCost β R := by
    unfold b
    rw [mul_pow]
    exact mul_le_mul hc (cost_mean (ht q)) (sq_nonneg _) ((sq_nonneg _).trans hc)
  change (a - b) ^ 2 ≤ _
  unfold cycPrice
  linarith only [ha,hb',sq_nonneg (a + b)]

/-! ## A local equation for any linear test of the curvature -/

def dotForm (β : ℝ) (A : C(Ω, ℝ)) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun Z := dot β A Z
  map_add' X Y := by
    have hi (Z : C(Ω, ℝ)) : Integrable (fun U ↦ A U * Z U) (law M β) :=
      integrable β (A.continuous.mul Z.continuous)
    change (∫ U, A U * (X + Y) U ∂law M β) = _
    simp only [ContinuousMap.add_apply,mul_add,integral_add (hi X) (hi Y)]
    rfl
  map_smul' t X := by
    change dot β A (t • X) = t * dot β A X
    rw [dot,dot,← integral_const_mul]
    congr 1
    funext U
    rw [Pi.smul_apply,smul_eq_mul]
    ring

def testForm (β : ℝ) (v : S) (j : Fin 3) (p q : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun Z := remainder β v j p q Z
  map_add' X Y := by
    have hn (p : P) (Z : C(Ω, ℝ)) := normal_cont β (frame_cont v) j p Z.continuous
    have hi (Z : C(Ω, ℝ)) : Integrable
        (fun U ↦ mark β q U * normal β (frame v) j p Z U) (law M β) :=
      integrable β ((mark_cont β q).mul (hn p Z))
    have ha (p : P) (U : Ω) : normal β (frame v) j p (X + Y) U =
        normal β (frame v) j p X U + normal β (frame v) j p Y U := by
      simp only [normal,Pi.add_apply,mul_add]
    change remainder β v j p q (X + Y) = _
    simp only [remainder,inserted,dot,mean,ha,mul_add,integral_add (hi X) (hi Y),
      integral_add (integrable β (hn q X)) (integrable β (hn q Y))]
    ring
  map_smul' t X := by
    change remainder β v j p q (t • X) = t * remainder β v j p q X
    have ha (p : P) (U : Ω) : normal β (frame v) j p (t • X) U =
        t * normal β (frame v) j p X U := by
      simp only [normal,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [remainder,inserted,dot,mean,ha,mul_left_comm (mark β q _) t,
      integral_const_mul]
    ring

def values (J : C(Ω, ℝ) →ₗ[ℝ] ℝ) (v o : S) (j : Fin 3) (l k : Fin 4)
    (x : SiteZ4) := J (element v j l k (atSite o x))

omit [NeZero M] in
theorem values_skew (J : C(Ω, ℝ) →ₗ[ℝ] ℝ) (v o : S) (j : Fin 3)
    (l k : Fin 4) (x : SiteZ4) :
    values J v o j k l x = -values J v o j l k x := by
  rw [values,values,← map_neg]
  congr 1
  ext U
  exact component_skew v j l k _ U

def rowC (v : S) (j : Fin 3) (e : L) : C(Ω, ℝ) :=
  ⟨row e (frame v) j,row_continuous (frame_cont v) j e⟩

def bianchiC (v : S) (j : Fin 3) (x : S) (l k d : Fin 4) : C(Ω, ℝ) :=
  ⟨cycleDiff v j x l k d,cycle_cont j v x l k d⟩

theorem values_div (hm : 2 ≤ M) (J : C(Ω, ℝ) →ₗ[ℝ] ℝ) (v o : S) (j : Fin 3)
    (l : Fin 4) (x : SiteZ4) :
    coDerivZ4 (values J v o j) l x = J (rowC v j (atSite o x,l)) := by
  unfold coDerivZ4 bwdDiffZ4
  simp_rw [values,atSite_unshift,← map_sub]
  rw [← map_sum,← map_neg]
  congr 1
  ext U
  simp only [ContinuousMap.sum_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
    element,rowC,row_explicit hm,← Finset.sum_neg_distrib,neg_sub]

omit [NeZero M] in
theorem values_cycle (J : C(Ω, ℝ) →ₗ[ℝ] ℝ) (v o : S) (j : Fin 3)
    (l k d : Fin 4) (x : SiteZ4) :
    bianchiDefectZ4 (values J v o j) l k d x = J (bianchiC v j (atSite o x) l k d) := by
  unfold bianchiDefectZ4 fwdDiffZ4
  simp_rw [values,atSite_shift,← map_sub,← map_add]
  rfl

theorem zero_source (hM : 2 ≤ M) (J : C(Ω, ℝ) →ₗ[ℝ] ℝ) (v o : S) (j : Fin 3)
    (l k : Fin 4) (x : SiteZ4) {z : S} (hs : stencil r R z v o x)
    (hd : ∀ e, inside v R e → J (rowC v j e) ^ 2 ≤ a)
    (hc : ∀ y i, inBox4D R (y + v) → (∀ t, ((y + v) t).val + 1 < M) →
      J (bianchiC v j y i l k) ^ 2 ≤ b) :
    lapZ4 (values J v o j l k) x ^ 2 ≤ 32 * a + 128 * b := by
  let D := values J v o j
  have hf (i t : Fin 4) : fwdDiffZ4 t (coDerivZ4 D i) x ^ 2 ≤ 4 * a := by
    unfold fwdDiffZ4 D
    rw [values_div hM,values_div hM]
    exact diff_sq (hd _ (hs.1 i t).2.1) (hd _ (hs.1 i t).1.1)
  let T (t : Fin 4) := bwdDiffZ4 t (bianchiDefectZ4 D t l k) x
  have ht (t : Fin 4) : T t ^ 2 ≤ 4 * b := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hs.2 t
    unfold T bwdDiffZ4 D
    rw [values_cycle,values_cycle]
    exact diff_sq (hc _ t h₁ h₂) (hc _ t h₃ h₄)
  have hsum : (∑ t, T t) ^ 2 ≤ 64 * b := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) T
    have hh' := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ ht t
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh hh'
    push_cast at hh hh'
    linarith only [hh,hh']
  let X := fwdDiffZ4 l (coDerivZ4 D k) x - fwdDiffZ4 k (coDerivZ4 D l) x
  have hx : X ^ 2 ≤ 16 * a := (diff_sq (hf k l) (hf l k)).trans_eq (by ring)
  have hi : -lapZ4 (D l k) x = X - ∑ t, T t := by
    rw [weitzenbock_skewTwoFormZ4 D (values_skew J v o j)]
  change lapZ4 (D l k) x ^ 2 ≤ _
  rw [← neg_sq,hi]
  linarith only [hx,hsum,sq_nonneg (X + ∑ t, T t)]

def wickPrice (β : ℝ) (R : ℕ) := 32 * divPrice β R + 128 * cycPrice β R

theorem contact_cancel (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v o : S) (j : Fin 3) (l k : Fin 4) (x : SiteZ4)
    (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v))
    {z : S} (hs : stencil r R z v o x) :
    lapZ4 (values (testForm β v j p q) v o j l k) x ^ 2 ≤ wickPrice β R :=
  zero_source (by omega) _ v o j l k x hs (fun _ hin ↦ remainder_row he hm hb hin j hp hq)
    (fun y i hy h ↦ remainder_cycle he hm hb v j p q y i l k hy h)

end
end Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
