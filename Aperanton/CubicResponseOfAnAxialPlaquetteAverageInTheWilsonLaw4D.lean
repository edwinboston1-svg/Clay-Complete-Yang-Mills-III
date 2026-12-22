/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
import Aperanton.WeightedGramBlocks
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Cubic response of a plaquette average in a common axial frame

Test the Wilson equations with the cube of any normalized, nonnegative
spatial average of a Pauli component. In the link-adapted frame the
identity is exact. In the common frame, bound the change of the quadratic
factor and the change of the force separately in the mean square of
the actual Wilson measure. The resulting divergence has leading term
six times the mean scaled square times the signed incidence of the
weights. Use the signed Bianchi estimate on the same test to give a
pointwise bound on the error in the lattice Poisson equation.
-/

namespace Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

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
/-! ## Normalized averages and their products -/

variable {R : ℕ} {v : Site4D (cube4 M)} {e : Link4D (cube4 M)}
  {w : Plaquette4D (cube4 M) → ℝ}
  {B C : Plaquette4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → SU2Group}
  {F H : (Link4D (cube4 M) → SU2Group) → ℝ}

structure LocalWeights (v : S) (R : ℕ) (w : P → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ w p
  mass : ∑ p, w p = 1
  support : ∀ p, w p ≠ 0 → inBox4D R (p.1 + v)

theorem LocalWeights.average (hw : LocalWeights v R w) {X : P → Ω → ℝ}
    (hx : ∀ p, inBox4D R (p.1 + v) → SqCost β a (X p)) :
    SqCost β a (fun U ↦ ∑ p, w p * X p U) := by
  let s := Finset.univ.filter (fun p ↦ w p ≠ 0)
  have hs (p) (hp : p ∉ s) : w p = 0 := by simpa [s] using hp
  have he : ∑ p ∈ s, w p = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) fun p _ hp ↦ hs p hp).trans hw.mass
  have ht := weighted_cost s w (fun p _ ↦ hw.nonneg p)
    (X := X) (fun p hp ↦ hx p (hw.support p (Finset.mem_filter.mp hp).2))
  have hj (U : Ω) : ∑ p ∈ s, w p * X p U = ∑ p, w p * X p U :=
    Finset.sum_subset (Finset.subset_univ s) fun p _ hp ↦ by rw [hs p hp,zero_mul]
  simp_rw [he,one_pow,one_mul,hj] at ht
  exact ht

def dot (β : ℝ) (F H : Ω → ℝ) := ∫ U, F U * H U ∂law M β

theorem dot_bound (hf : SqCost β a F) (hh : SqCost β b H) : dot β F H ^ 2 ≤ a * b := by
  have h := WeightedGramBlocks.integral_mul_sq_le (law M β) hf.1 hh.1
  simp only [← sq] at h
  exact h.trans (mul_le_mul hf.2 hh.2 (integral_nonneg fun U ↦ sq_nonneg (H U)) hf.nonneg)

theorem dot_sub_left {Y : Ω → ℝ} (hf : Continuous F) (hh : Continuous H)
    (hy : Continuous Y) :
    dot β (fun U ↦ F U - H U) Y = dot β F Y - dot β H Y := by
  have hi : Integrable (fun U ↦ F U * Y U) (law M β) := integrable β (hf.mul hy)
  have hj : Integrable (fun U ↦ H U * Y U) (law M β) := integrable β (hh.mul hy)
  simp only [dot,sub_mul,integral_sub hi hj]

theorem dot_sub_right {Y : Ω → ℝ} (hy : Continuous Y) (hf : Continuous F)
    (hh : Continuous H) :
    dot β Y (fun U ↦ F U - H U) = dot β Y F - dot β Y H := by
  simpa only [dot,mul_comm] using dot_sub_left (β := β) hf hh hy

def secondPrice := 64 / Real.exp 1 ^ 2

def productPrice := 16 * secondPrice

theorem basic_defect (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p : P) :
    SqCost β secondPrice (fun U ↦ β * defect p U) := by
  have hc : Continuous (fun U ↦ β * defect p U) := continuous_const.mul (defect_cont p)
  have hd : Continuous (fun U ↦ (β * defect p U) ^ 2) := hc.pow 2
  refine ⟨hc,?_⟩
  rw [full β hd]
  exact (su2_plaquette_moment_bound_4D («N» := N) (p := p) p.2.1.1 (Or.inl rfl)
    he hm hb 2).trans_eq (by unfold secondPrice; push_cast; ring)

def pair (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p q : P) (U : Ω) :=
  β * (field B j p U * field B j q U)

theorem pair_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (p q : P) :
    SqCost β productPrice (pair β B j p q) := by
  have hc : Continuous (pair β B j p q) :=
    continuous_const.mul ((field_cont hB j p).mul (field_cont hB j q))
  have h (U : Ω) : pair β B j p q U ^ 2 ≤ 16 * (β * defect p U * (β * defect q U)) := by
    unfold pair
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (field_square B j p U)
      (field_square B j q U) (sq_nonneg _) (by have := defect_nn p U; positivity))
      (sq_nonneg β)).trans_eq ?_
    ring
  have hp := basic_defect he hm hb p
  have hq := basic_defect he hm hb q
  have hi : Integrable (fun U ↦ β * defect p U * (β * defect q U)) (law M β) :=
    integrable β (hp.1.mul hq.1)
  refine ⟨hc,(integral_mono (integrable β (hc.pow 2)) (hi.const_mul 16) h).trans ?_⟩
  rw [integral_const_mul,productPrice]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_of_sq_le_sq (by rw [sq secondPrice]; exact dot_bound hp hq) hp.nonneg

/-- A squared field, normalized by the coupling. -/
def energy (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (U : Ω) :=
  β * linear B j w U ^ 2

def pairedRow (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (e : L) (U : Ω) :=
  β * (linear B j w U * row e B j U)

theorem energy_sum (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (U : Ω) :
    energy β B j w U = ∑ p, w p * ∑ q, w q * pair β B j p q U := by
  unfold energy linear pair
  rw [sq,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

theorem pairedRow_sum (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (e : L) (U : Ω) :
    pairedRow β B j w e U = ∑ p, w p * (β * flux e B j p U) := by
  rw [pairedRow,linear,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by unfold flux; ring

theorem energy_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (hw : LocalWeights v R w) :
    SqCost β productPrice (energy β B j w) := by
  rw [funext (energy_sum β B j w)]
  apply hw.average (X := fun p U ↦ ∑ q, w q * pair β B j p q U)
  intro p _
  exact hw.average (X := pair β B j p) (fun q _ ↦ pair_cost he hm hb hB j p q)

theorem pairedRow_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (hw : LocalWeights v R w) (e : L) :
    SqCost β (36 * productPrice) (pairedRow β B j w e) := by
  rw [funext (pairedRow_sum β B j w e)]
  apply hw.average (X := fun p U ↦ β * flux e B j p U)
  intro q _
  let X (p : P) (U : Ω) := incidence e p * pair β B j q p U
  have hx (p) (hp : p ∈ linkStaplePlaquettes N e) : SqCost β productPrice (X p) := by
    have h := (pair_cost he hm hb hB j q p).smul (incidence e p)
    rw [incidence_sq hp,one_mul] at h
    exact h
  have hs := SqCost.sum _ (X := X) hx
  rw [card_linkStaplePlaquettes («N» := N) (fun _ ↦ by change 2 ≤ M; omega)] at hs
  have ht (U : Ω) : β * flux e B j q U = ∑ p ∈ linkStaplePlaquettes N e, X p U := by
    rw [flux,row,divergence,Finset.mul_sum,Finset.mul_sum]
    have hu : ∑ p ∈ linkStaplePlaquettes N e, X p U = ∑ p, X p U :=
      Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
        simp only [X,incidence,hp,↓reduceIte,zero_mul]
    rw [hu]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold X pair; ring
  simp_rw [ht]
  exact hs.mono (le_of_eq (by push_cast; ring))

/-! ## Frame change at the varied link -/

def changePrice (R : ℕ) := 256 * lengthBound R ^ 2 * thirdBound

theorem scaled_sq (hb : 0 < β) (hc : Continuous F)
    (hq : (∫ U, β ^ 3 * F U ^ 2 ∂law M β) ≤ a) :
    SqCost β (a / β) (fun U ↦ β * F U) := by
  refine ⟨continuous_const.mul hc,?_⟩
  simp_rw [mul_pow]
  rw [le_div_iff₀ hb,integral_const_mul]
  rw [integral_const_mul] at hq
  exact le_trans (le_of_eq (by ring)) hq

theorem energy_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e) (p : P) :
    SqCost β (changePrice R / β)
      (fun U ↦ energy β (frame v) j w U - energy β (adapted v e p) j w U) := by
  let D := adapted v e p
  let X (a b : P) (U : Ω) := β * changePair (frame v) D j a b U
  have hx (a b : P) (ha : inBox4D R (a.1 + v)) (hb' : inBox4D R (b.1 + v)) :
      SqCost β (changePrice R / β) (X a b) :=
    scaled_sq hb (changePair_cont (frame_cont v) (adapted_cont v e p) j a b)
      (changePair_bound he hm hb (frame_cont v) (adapted_cont v e p) j
        (frame_close hin p a ha) (frame_close hin p b hb'))
  have hs (U : Ω) : energy β (frame v) j w U - energy β D j w U =
      ∑ a, w a * ∑ b, w b * X a b U := by
    rw [energy_sum,energy_sum]
    simp only [X,changePair,mul_sub,Finset.sum_sub_distrib,pair]
  change SqCost β _ (fun U ↦ energy β (frame v) j w U - energy β D j w U)
  simp_rw [hs]
  apply hw.average (X := fun a U ↦ ∑ b, w b * X a b U)
  exact fun a ha ↦ hw.average (X := X a) (fun b hb' ↦ hx a b ha hb')

theorem row_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e) (p : P) :
    SqCost β (fluxBound R / β)
      (fun U ↦ pairedRow β (frame v) j w e U - pairedRow β (adapted v e p) j w e U) := by
  let D := adapted v e p
  let X (q : P) (U : Ω) := β * (flux e (frame v) j q U - flux e D j q U)
  have hx (q : P) (hq : inBox4D R (q.1 + v)) : SqCost β (fluxBound R / β) (X q) :=
    scaled_sq hb ((flux_cont e (frame_cont v) j q).sub
      (flux_cont e (adapted_cont v e p) j q)) (flux_error he hm hb hin p j hq)
  have hs (U : Ω) : pairedRow β (frame v) j w e U - pairedRow β D j w e U =
      ∑ q, w q * X q U := by
    rw [pairedRow_sum,pairedRow_sum]
    simp only [X,mul_sub,Finset.sum_sub_distrib]
  change SqCost β _ (fun U ↦ pairedRow β (frame v) j w e U - pairedRow β D j w e U)
  simp_rw [hs]
  exact hw.average (X := X) hx

/-! ## Contact and exact cubic identity -/

theorem incidence_bound (e : L) (p : P) : incidence e p ^ 2 ≤ 1 := by
  unfold incidence
  split_ifs <;> norm_num

theorem contact_cost (hw : LocalWeights v R w) (e : L) (β : ℝ) :
    SqCost β 4 (contact e w) := by
  unfold contact
  apply hw.average (X := fun p U ↦ incidence e p * face p U)
  intro p _
  have hc : Continuous (fun U ↦ incidence e p * face p U) :=
    continuous_const.mul (face_cont p)
  refine ⟨hc,?_⟩
  have ht (U : Ω) : (incidence e p * face p U) ^ 2 ≤ 4 := by
    have h : |face p U| ≤ 2 := su2_abs_charPlaq_le_two _
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (incidence_bound e p) (sq_nonneg _)).trans ?_
    rw [one_mul]
    linarith only [sq_abs (face p U),pow_le_pow_left₀ (abs_nonneg (face p U)) h 2]
  refine (integral_mono (integrable β (hc.pow 2)) (integrable_const _) ht).trans_eq ?_
  simp

theorem contact_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hw : LocalWeights v R w) (e : L) :
    SqCost β (secondPrice / β ^ 2) (fun U ↦ contact e w U - 2 * divergence e w) := by
  let X (p : P) (U : Ω) := -incidence e p * defect p U
  have hx (p : P) : SqCost β (secondPrice / β ^ 2) (X p) := by
    have hp := basic_defect he hm hb p
    have hd : SqCost β (secondPrice / β ^ 2) (defect p) := by
      refine ⟨defect_cont p,?_⟩
      have ht := hp.2
      simp_rw [mul_pow] at ht
      rw [integral_const_mul] at ht
      rw [le_div_iff₀ (by positivity : 0 < β ^ 2),mul_comm]
      exact ht
    refine (hd.smul (-incidence e p)).mono ?_
    rw [neg_sq]
    exact mul_le_of_le_one_left hd.nonneg (incidence_bound e p)
  have hs (U : Ω) : contact e w U - 2 * divergence e w = ∑ p, w p * X p U := by
    rw [contact,divergence,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold X defect; ring
  simp_rw [hs]
  exact hw.average (X := X) fun p _ ↦ hx p

def trueRow (β : ℝ) (v : S) (j : Fin 3) (w : P → ℝ) (e : L) (U : Ω) :=
  pairedRow β (frame v) j w e U - 6 * divergence e w

def exactRow (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (w : P → ℝ) (e : L) (U : Ω) :=
  pairedRow β B j w e U - 3 * contact e w U

theorem adapted_vanish (hm : 2 ≤ M) (β : ℝ) (v : S) (j : Fin 3) (w : P → ℝ)
    {p : P} (hp : Bypass e p) :
    dot β (energy β (adapted v e p) j w) (exactRow β (adapted v e p) j w e) = 0 := by
  let B := adapted v e p
  let X := linear B j w
  let Y := row e B j
  have hx : Continuous X := linear_cont (adapted_cont v e p) j w
  have hy : Continuous Y := continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (field_cont (adapted_cont v e p) j q)
  have hc : Continuous (contact e w) := contact_cont e w
  have he : ballLinkPred M M 0 e := torusInfDist_le_side _ _
  have hs : β * (∫ U, X U ^ 3 * Y U ∂law M β) =
      3 * ∫ U, X U ^ 2 * contact e w U ∂law M β := by
    have hh := moments hm β 0 he 1 (fixedSite_cont v e p) (site_fixed hm v hp)
      (fixedFrames_cont v e p) (fun q _ ↦ frames_fixed hm v hp q) j w 2
    norm_num at hh
    exact hh
  have hf : Integrable (fun U ↦ X U ^ 3 * Y U) (law M β) :=
    integrable β ((hx.pow 3).mul hy)
  have hg : Integrable (fun U ↦ X U ^ 2 * contact e w U) (law M β) :=
    integrable β ((hx.pow 2).mul hc)
  have ht (U) : energy β B j w U * exactRow β B j w e U =
      β * (β * (X U ^ 3 * Y U) - 3 * (X U ^ 2 * contact e w U)) := by
    unfold energy exactRow pairedRow X Y
    ring
  change (∫ U, energy β B j w U * exactRow β B j w e U ∂law M β) = 0
  simp_rw [ht]
  rw [integral_const_mul,integral_sub (hf.const_mul _) (hg.const_mul _),
    integral_const_mul,integral_const_mul,hs,sub_self,mul_zero]

/-! ## The equation for one cubic insertion -/

def residualPrice := 2 * (36 * productPrice + 9 * 4)

def rowPrice (β : ℝ) (R : ℕ) := 2 * (fluxBound R / β + 9 * (secondPrice / β ^ 2))

def cubicPrice (β : ℝ) (R : ℕ) :=
  2 * (productPrice * rowPrice β R + changePrice R / β * residualPrice)

theorem residual_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (hw : LocalWeights v R w) (e : L) :
    SqCost β residualPrice (exactRow β B j w e) := by
  have h := (pairedRow_cost he hm hb hB j hw e).sub ((contact_cost hw e β).smul 3)
  exact h.mono (le_of_eq (by unfold residualPrice; ring))

theorem true_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e) (p : P) :
    SqCost β (rowPrice β R) (fun U ↦ trueRow β v j w e U -
      exactRow β (adapted v e p) j w e U) := by
  have h := (row_change he hm hb j hw hin p).add ((contact_change he hm hb hw e).smul 3)
  have ht (U : Ω) : trueRow β v j w e U - exactRow β (adapted v e p) j w e U =
      (pairedRow β (frame v) j w e U - pairedRow β (adapted v e p) j w e U) +
        3 * (contact e w U - 2 * divergence e w) := by
    unfold trueRow exactRow
    ring
  simp_rw [ht]
  exact h.mono (le_of_eq (by unfold rowPrice; ring))

theorem cubic_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e) :
    dot β (energy β (frame v) j w) (trueRow β v j w e) ^ 2 ≤ cubicPrice β R := by
  obtain ⟨p,hp⟩ := bypass_exists e
  let A := energy β (frame v) j w
  let D := energy β (adapted v e p) j w
  let X := trueRow β v j w e
  let Y := exactRow β (adapted v e p) j w e
  have hA : SqCost β productPrice A := energy_cost he hm hb (frame_cont v) j hw
  have hD : SqCost β productPrice D := energy_cost he hm hb (adapted_cont v e p) j hw
  have hY : SqCost β residualPrice Y := residual_cost he hm hb (adapted_cont v e p) j hw e
  have hX : Continuous X :=
    (pairedRow_cost he hm hb (frame_cont v) j hw e).1.sub continuous_const
  have h₁ : dot β A (fun U ↦ X U - Y U) ^ 2 ≤ productPrice * rowPrice β R :=
    dot_bound hA (true_change he hm hb j hw hin p)
  have h₂ : dot β (fun U ↦ A U - D U) Y ^ 2 ≤ changePrice R / β * residualPrice :=
    dot_bound (energy_change he hm hb j hw hin p) hY
  have hz : dot β D Y = 0 := adapted_vanish (by omega) β v j w hp
  rw [dot_sub_right hA.1 hX hY.1] at h₁
  rw [dot_sub_left hA.1 hD.1 hY.1,hz,sub_zero] at h₂
  change dot β A X ^ 2 ≤ _
  unfold cubicPrice
  linarith only [h₁,h₂,sq_nonneg (dot β A X - 2 * dot β A Y)]

def thirdTest (β : ℝ) (v : S) (j : Fin 3) (w : P → ℝ) (Z : Ω → ℝ) :=
  dot β (energy β (frame v) j w) (fun U ↦ β * (linear (frame v) j w U * Z U))

def scaleMean (β : ℝ) (v : S) (j : Fin 3) (w : P → ℝ) :=
  ∫ U, energy β (frame v) j w U ∂law M β

theorem tested_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (hin : inside v R e) :
    (thirdTest β v j w (row e (frame v) j) -
      6 * scaleMean β v j w * divergence e w) ^ 2 ≤ cubicPrice β R := by
  let A := energy β (frame v) j w
  let Y := pairedRow β (frame v) j w e
  have hA := (energy_cost he hm hb (frame_cont v) j hw).1
  have hY := (pairedRow_cost he hm hb (frame_cont v) j hw e).1
  have h := cubic_contact he hm hb j hw hin
  have ht : trueRow β v j w e = fun U ↦ Y U - 6 * divergence e w := rfl
  rw [ht,dot_sub_right hA hY continuous_const] at h
  have hc : dot β A (fun _ ↦ 6 * divergence e w) =
      6 * scaleMean β v j w * divergence e w := by
    unfold dot
    rw [integral_mul_const]
    change scaleMean β v j w * _ = _
    ring
  rw [hc] at h
  exact h

theorem tested_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (x : S) (l k d : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    thirdTest β v j w (cycleDiff v j x l k d) ^ 2 ≤ productPrice * cycleCost β R := by
  let F := cycleDiff v j x l k d
  let X (p : P) (U : Ω) := β * (F U * field (frame v) j p U)
  have hf := signed_estimate he hm hb j v x l k d hx h
  have hx' (p : P) : SqCost β (cycleCost β R) (X p) :=
    scaled_sq hb (hf.1.mul (field_cont (frame_cont v) j p)) (hf.pair hb v j p)
  have ht := hw.average (X := X) fun p _ ↦ hx' p
  have hs (U : Ω) : (∑ p, w p * X p U) = β * (linear (frame v) j w U * F U) := by
    rw [linear,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold X; ring
  simp_rw [hs] at ht
  exact dot_bound (energy_cost he hm hb (frame_cont v) j hw) ht

theorem test_self (β : ℝ) (v : S) (j : Fin 3) (w : P → ℝ) :
    thirdTest β v j w (linear (frame v) j w) =
      β ^ 2 * ∫ U, linear (frame v) j w U ^ 4 ∂law M β := by
  rw [thirdTest,dot,← integral_const_mul]
  congr 1
  funext U
  unfold energy
  ring

/-! ## From the two first-order equations to the Laplacian -/

def cubicForm (β : ℝ) (v : S) (j : Fin 3) (w : P → ℝ) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun Z := thirdTest β v j w Z
  map_add' X Y := by
    let A := energy β (frame v) j w
    let V := linear (frame v) j w
    have hv : Continuous V := linear_cont (frame_cont v) j w
    have ha : Continuous A := continuous_const.mul (hv.pow 2)
    have hi (Z : C(Ω, ℝ)) :
        Integrable (fun U ↦ A U * (β * (V U * Z U))) (law M β) :=
      integrable β (ha.mul (continuous_const.mul (hv.mul Z.continuous)))
    change (∫ U, A U * (β * (V U * (X + Y) U)) ∂law M β) = _
    simp only [ContinuousMap.add_apply,mul_add,integral_add (hi X) (hi Y)]
    rfl
  map_smul' t X := by
    change thirdTest β v j w (t • X) = t * thirdTest β v j w X
    rw [thirdTest,thirdTest,dot,dot,← integral_const_mul]
    congr 1
    funext U
    rw [Pi.smul_apply,smul_eq_mul]
    ring

def tested (β : ℝ) (v o : S) (j : Fin 3) (w : P → ℝ)
    (l k : Fin 4) (x : SiteZ4) :=
  thirdTest β v j w (component v j l k (atSite o x))

def element (v : S) (j : Fin 3) (l k : Fin 4) (x : S) : C(Ω, ℝ) :=
  ⟨component v j l k x,component_cont v j l k x⟩

theorem tested_eq (β : ℝ) (v o : S) (j : Fin 3) (w : P → ℝ)
    (l k : Fin 4) (x : SiteZ4) :
    tested β v o j w l k x = cubicForm β v j w (element v j l k (atSite o x)) := rfl

theorem tested_skew (β : ℝ) (v o : S) (j : Fin 3) (w : P → ℝ)
    (l k : Fin 4) (x : SiteZ4) :
    tested β v o j w k l x = -tested β v o j w l k x := by
  rw [tested_eq,tested_eq,← map_neg]
  congr 1
  ext U
  exact component_skew v j l k _ U

theorem tested_div (hm : 2 ≤ M) (β : ℝ) (v o : S) (j : Fin 3) (w : P → ℝ)
    (l : Fin 4) (x : SiteZ4) :
    coDerivZ4 (tested β v o j w) l x =
      thirdTest β v j w (row (atSite o x,l) (frame v) j) := by
  let e : L := (atSite o x,l)
  have hc : Continuous (row e (frame v) j) :=
    continuous_finsetSum _ fun p _ ↦ continuous_const.mul (field_cont (frame_cont v) j p)
  change _ = cubicForm β v j w ⟨row e (frame v) j,hc⟩
  unfold coDerivZ4 bwdDiffZ4
  simp_rw [tested_eq,atSite_unshift,← map_sub]
  rw [← map_sum,← map_neg]
  congr 1
  ext U
  simp only [ContinuousMap.sum_apply,ContinuousMap.sub_apply,
    ContinuousMap.coe_mk,element,e,row_explicit hm,← Finset.sum_neg_distrib,neg_sub]

theorem tested_bianchi (β : ℝ) (v o : S) (j : Fin 3) (w : P → ℝ)
    (l k d : Fin 4) (x : SiteZ4) :
    bianchiDefectZ4 (tested β v o j w) l k d x =
      thirdTest β v j w (cycleDiff v j (atSite o x) l k d) := by
  change _ = cubicForm β v j w
    ⟨cycleDiff v j (atSite o x) l k d,cycle_cont j v (atSite o x) l k d⟩
  unfold bianchiDefectZ4 fwdDiffZ4
  simp_rw [tested_eq,atSite_shift,← map_sub,← map_add]
  rfl

def divSource (o : S) (w : P → ℝ) (l : Fin 4) (x : SiteZ4) :=
  divergence (atSite o x,l) w

def curlSource (o : S) (w : P → ℝ) (l k : Fin 4) (x : SiteZ4) :=
  fwdDiffZ4 l (divSource o w k) x - fwdDiffZ4 k (divSource o w l) x

def lapPrice (β : ℝ) (R : ℕ) :=
  32 * cubicPrice β R + 128 * (productPrice * cycleCost β R)

theorem diff_sq {x y a : ℝ} (hx : x ^ 2 ≤ a) (hy : y ^ 2 ≤ a) :
    (x - y) ^ 2 ≤ 4 * a := by
  linarith only [hx,hy,sq_nonneg (x+y)]

theorem lap_cubic (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (j : Fin 3) (hw : LocalWeights v R w) (o : S) (l k : Fin 4) (x : SiteZ4)
    {z : S} (hs : stencil r R z v o x) :
    (-lapZ4 (tested β v o j w l k) x -
      6 * scaleMean β v j w * curlSource o w l k x) ^ 2 ≤ lapPrice β R := by
  let D := tested β v o j w
  let c := 6 * scaleMean β v j w
  have hM : 2 ≤ M := by omega
  have ht (a : Fin 4) (y : SiteZ4) (hy : inside v R (atSite o y,a)) :
      (coDerivZ4 D a y - c * divSource o w a y) ^ 2 ≤ cubicPrice β R := by
    unfold D
    rw [tested_div hM]
    exact tested_row he hm hb j hw hy
  have hd (a t : Fin 4) :
      (fwdDiffZ4 t (coDerivZ4 D a) x - c * fwdDiffZ4 t (divSource o w a) x) ^ 2 ≤
        4 * cubicPrice β R := by
    have h := diff_sq (ht a _ (hs.1 a t).2.1) (ht a _ (hs.1 a t).1.1)
    unfold fwdDiffZ4
    exact (le_of_eq (by ring)).trans h
  let T (t : Fin 4) := bwdDiffZ4 t (bianchiDefectZ4 D t l k) x
  let a := productPrice * cycleCost β R
  have hc (t : Fin 4) : T t ^ 2 ≤ 4 * a := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hs.2 t
    unfold T bwdDiffZ4 D
    rw [tested_bianchi,tested_bianchi]
    exact diff_sq (tested_cycle he hm hb j hw _ t l k h₁ h₂)
      (tested_cycle he hm hb j hw _ t l k h₃ h₄)
  have hsum : (∑ t, T t) ^ 2 ≤ 64 * a := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) T
    have hh' := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ hc t
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh hh'
    push_cast at hh hh'
    linarith only [hh,hh']
  have h1 := diff_sq (hd k l) (hd l k)
  let X := (fwdDiffZ4 l (coDerivZ4 D k) x - c * fwdDiffZ4 l (divSource o w k) x) -
    (fwdDiffZ4 k (coDerivZ4 D l) x - c * fwdDiffZ4 k (divSource o w l) x)
  have hx : X ^ 2 ≤ 16 * cubicPrice β R := h1.trans_eq (by ring)
  have hi : -lapZ4 (D l k) x - c * curlSource o w l k x = X - ∑ t, T t := by
    rw [weitzenbock_skewTwoFormZ4 D (tested_skew β v o j w),curlSource]
    unfold X T
    ring
  change (-lapZ4 (D l k) x - c * curlSource o w l k x) ^ 2 ≤
    32 * cubicPrice β R + 128 * a
  rw [hi]
  linarith only [hx,hsum,sq_nonneg (X + ∑ t, T t)]

end
end Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
