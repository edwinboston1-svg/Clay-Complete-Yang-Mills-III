/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D

/-!
# Differentiating the full covariant walk inside the Wilson expectation

Transporting the face depends on every direction of links. A
variation hits both the initial face and the ordered sequence of
transports. Differentiate the backwards links by quaternion
conjugation. Keep both terms of the derivative of the covariant
Laplacian at every step.

Haar integration along each Pauli circle gives the exact tangent
response. One part is a trace on the initial link variations and
the other contains every insertion of a differentiated heat step.
The two orientations enter with the same sign.
-/

namespace Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D hiding tangent
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (Test divAt one derive_field tangent_length)

set_option autoImplicit false
noncomputable section

local notation "bump" => WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

/-- A varying quaternion field together with its three link derivatives. -/
structure Variation (j : Fin 4) (x : Λ) (F : Ω → Y) (B : Fin 3 → Ω → Y) : Prop where
  cont : ∀ y, Continuous (fun U ↦ F U y)
  dot : ∀ a y, Continuous (fun U ↦ B a U y)
  deriv : ∀ a s U y, HasDerivAt (fun z ↦ F (moved j x a z U) y)
    (B a (moved j x a s U) y) s

variable {j : Fin 4} {x : Site4D N}
variable {F H : (Link4D N → SU2Group) → Site4D N → ℍ}
variable {B C : Fin 3 → (Link4D N → SU2Group) → Site4D N → ℍ}

theorem Variation.test (h : Variation j x F B) (y : Λ) :
    Test j x (fun U ↦ F U y) (fun a U ↦ B a U y) :=
  ⟨h.cont y,fun a ↦ h.dot a y,fun a s U ↦ h.deriv a s U y⟩

theorem Variation.bracket (hf : Variation j x F B) (hh : Variation j x H C) (d e : Λ) :
    Variation j x (fun U ↦ comm (F U) d e (H U))
      (fun a U ↦ comm (B a U) d e (H U) + comm (F U) d e (C a U)) where
  cont y :=
    ((hf.cont y).mul (hh.cont _)).sub ((hh.cont y).mul (hf.cont _))
  dot a y :=
    (((hf.dot a y).mul (hh.cont _)).sub ((hh.cont y).mul (hf.dot a _))).add
      (((hf.cont y).mul (hh.dot a _)).sub ((hh.dot a y).mul (hf.cont _)))
  deriv a s U y := by
    have hd := ((hf.deriv a s U y).mul (hh.deriv a s U (y+d))).sub
      ((hh.deriv a s U y).mul (hf.deriv a s U (y+e)))
    refine hd.congr_deriv ?_
    simp only [Pi.add_apply,comm_val]
    abel

def changeLink (j : Fin 4) (x : Λ) (i : Fin 4) (a : Fin 3) (U : Ω) : Y :=
  if i = j then bump j x a U else 0

theorem link_varies (j : Fin 4) (x : Λ) (i : Fin 4) :
    Variation j x (fun U ↦ u U i) (changeLink j x i) where
  cont := u_cont i
  dot a y := by
    by_cases h : i = j
    · simp only [changeLink,ite_eq_left h]
      exact WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source_cont _ _ _ _
    simp only [changeLink,ite_eq_right h]
    exact continuous_const
  deriv a s U y := by
    by_cases h : i = j
    · subst i
      simp only [changeLink,ite_true]
      exact hasDerivAt_pi.mp (derive_field j x a s U) y
    have he (z : ℝ) : u (moved j x a z U) i y = u U i y := by
      rw [u,← off_move j x a z U y i h]
      rfl
    simp only [he,changeLink,ite_eq_right h,Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem back_star (U : Ω) (i : Fin 4) (y : Λ) :
    back U i y = star (u U i (y - unitStep i)) := by
  rw [back,Quaternion.inv_def,Quaternion.normSq_eq_norm_mul_self,length_u,
    one_mul,inv_one,one_smul]

def changeBack (j : Fin 4) (x : Λ) (i : Fin 4) (a : Fin 3) (U : Ω) (y : Λ) :=
  star (changeLink j x i a U (y - unitStep i))

theorem back_varies (j : Fin 4) (x : Λ) (i : Fin 4) :
    Variation j x (fun U ↦ back U i) (changeBack j x i) where
  cont y := inv_cont_u i _
  dot a y := ((link_varies j x i).dot a (y - unitStep i)).star
  deriv a s U y := by
    let : StarModule ℝ ℍ := ⟨fun r q ↦ by rw [Quaternion.star_smul,star_trivial r]⟩
    simp only [back_star]
    exact ((link_varies j x i).deriv a s U _).star

def changeUp (j : Fin 4) (x : Λ) (i : Fin 4) (d : Λ) (a : Fin 3) (U : Ω) :=
  comm (changeLink j x i a U) (unitStep i) d

def changeDown (j : Fin 4) (x : Λ) (i : Fin 4) (d : Λ) (a : Fin 3) (U : Ω) :=
  comm (changeBack j x i a U) (-unitStep i) d

theorem other_up (x : Λ) {i j : Fin 4} (h : i ≠ j) (d : Λ) (a : Fin 3) (U : Ω) :
    changeUp j x i d a U = 0 := by
  ext X y : 2
  simp [changeUp,comm_val,changeLink,h]

theorem other_down (x : Λ) {i j : Fin 4} (h : i ≠ j) (d : Λ) (a : Fin 3) (U : Ω) :
    changeDown j x i d a U = 0 := by
  ext X y : 2
  simp [changeDown,comm_val,changeBack,changeLink,h]

theorem Variation.upward (hf : Variation j x F B) (i : Fin 4) (d : Λ) :
    Variation j x (fun U ↦ up U i d (F U))
      (fun a U ↦ changeUp j x i d a U (F U) + up U i d (B a U)) :=
  (link_varies j x i).bracket hf (unitStep i) d

theorem Variation.downward (hf : Variation j x F B) (i : Fin 4) (d : Λ) :
    Variation j x (fun U ↦ down U i d (F U))
      (fun a U ↦ changeDown j x i d a U (F U) + down U i d (B a U)) :=
  (back_varies j x i).bracket hf (-unitStep i) d

theorem Variation.other (hf : Variation j x F B) {i : Fin 4} (h : i ≠ j) (d : Λ) :
    Variation j x (fun U ↦ down U i d (F U)) (fun a U ↦ down U i d (B a U)) := by
  simpa only [other_down x h,LinearMap.zero_apply,zero_add] using hf.downward i d

theorem Variation.sum (f : Fin 4 → Ω → Y) (b : Fin 4 → Fin 3 → Ω → Y)
    (h : ∀ i, Variation j x (f i) (b i)) :
    Variation j x (fun U ↦ ∑ i, f i U) (fun a U ↦ ∑ i, b i a U) where
  cont y := by
    simp only [Finset.sum_apply]
    exact continuous_finsetSum _ fun i _ ↦ (h i).cont y
  dot a y := by
    simp only [Finset.sum_apply]
    exact continuous_finsetSum _ fun i _ ↦ (h i).dot a y
  deriv a s U y := by
    simp only [Finset.sum_apply]
    exact HasDerivAt.fun_sum fun i _ ↦ (h i).deriv a s U y

def changePart (j : Fin 4) (x : Λ) (i : Fin 4) (d : Λ) (a : Fin 3) (U : Ω) :=
  (changeDown j x i (unitStep i + d) a U).comp (up U i d) +
    (down U i (unitStep i + d)).comp (changeUp j x i d a U)

theorem change_one (j : Fin 4) (x : Λ) (d : Λ) (a : Fin 3) (U : Ω) (X : Y) :
    ∑ i, changePart j x i d a U X = changePart j x j d a U X := by
  rw [sum_eq_single j]
  · intro i _ h
    simp only [changePart,other_down x h,other_up x h,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.zero_apply,map_zero,add_zero]
  · simp

theorem Variation.laplacian (hf : Variation j x F B) (d : Λ) :
    Variation j x (fun U ↦ lap4 U d (F U))
      (fun a U ↦ changePart j x j d a U (F U) + lap4 U d (B a U)) := by
  let f (i : Fin 4) (U : Ω) := down U i (unitStep i + d) (up U i d (F U))
  let b (i : Fin 4) (a : Fin 3) (U : Ω) :=
    changePart j x i d a U (F U) + down U i (unitStep i + d) (up U i d (B a U))
  have h (i : Fin 4) : Variation j x (f i) (b i) := by
    simpa only [f,b,changePart,LinearMap.add_apply,LinearMap.comp_apply,map_add,add_assoc]
      using (hf.upward i d).downward i (unitStep i + d)
  have he := Variation.sum f b h
  simp only [f,b,sum_add_distrib,change_one,← lap4_val] at he
  exact he

def insertion (j : Fin 4) (x d : Λ) (a : Fin 3) (U : Ω) :=
  (-1/16 : ℝ) • changePart j x j d a U

theorem Variation.step (hf : Variation j x F B) (d : Λ) :
    Variation j x (fun U ↦ heatStep U d (F U))
      (fun a U ↦ insertion j x d a U (F U) + heatStep U d (B a U)) := by
  have hl := hf.laplacian d
  have he (a : Fin 3) (U : Ω) (y : Λ) :
      (insertion j x d a U (F U) + heatStep U d (B a U)) y =
      B a U y - (1/16 : ℝ) • (changePart j x j d a U (F U) + lap4 U d (B a U)) y := by
    rw [Pi.add_apply,insertion,LinearMap.smul_apply,Pi.smul_apply,step_at,Pi.add_apply,
      smul_add,neg_div,neg_smul]
    abel
  constructor
  · intro y
    simp only [step_at]
    exact (hf.cont y).sub (lap4_cont hf.cont d y |>.const_smul (1/16 : ℝ))
  · intro a y
    simp_rw [he]
    exact (hf.dot a y).sub ((hl.dot a y).const_smul (1/16 : ℝ))
  · intro a s U y
    rw [he]
    exact (hf.deriv a s U y).sub ((hl.deriv a s U y).const_smul (1/16 : ℝ))

def initial (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :=
  up U i (unitStep j) (bump j x a U)

theorem initial_variation {i j : Fin 4} (h : i ≠ j) (x : Λ) :
    Variation j x (fun U ↦ face U i j) (initial i j x) := by
  have he := (link_varies j x j).upward i (unitStep j)
  have he' : changeLink j x j = bump j x := by
    funext a U
    rw [changeLink,ite_eq_left rfl]
  simp only [other_up x h,LinearMap.zero_apply,zero_add,he'] at he
  exact he

/-- Propagation of a fixed initial variation. -/
def direct (i j : Fin 4) (x : Λ) (m : ℕ) (a : Fin 3) (U : Ω) :=
  evolve U (unitStep i + unitStep j) m (initial i j x a U)

/-- Sum over the places at which the perturbed link enters the walk. -/
def through (i j : Fin 4) (x : Λ) (m : ℕ) (a : Fin 3) (U : Ω) : Y :=
  ∑ k ∈ range m, evolve U (unitStep i + unitStep j) (m-1-k)
    (insertion j x (unitStep i + unitStep j) a U (transported i j k U))

theorem through_zero (i j : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :
    through i j x 0 a U = 0 := by simp [through]

theorem through_succ (i j : Fin 4) (x : Λ) (m : ℕ) (a : Fin 3) (U : Ω) :
    through i j x (m+1) a U =
      insertion j x (unitStep i + unitStep j) a U (transported i j m U) +
        heatStep U (unitStep i + unitStep j) (through i j x m a U) := by
  rw [through,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,evolve_zero,add_comm,
    through,map_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun k hk ↦ ?_)
  have hk' := mem_range.mp hk
  rw [show m-k = m-1-k+1 by omega,evolve_succ]

def total (i j : Fin 4) (x : Λ) (m : ℕ) (a : Fin 3) (U : Ω) :=
  direct i j x m a U + through i j x m a U

theorem transport_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) (m : ℕ) :
    Variation j x (transported i j m) (total i j x m) := by
  induction m with
  | zero =>
    have hf : transported (N := N) i j 0 = fun U ↦ face U i j := by
      funext U
      rw [transported,evolve_zero]
    have he : total i j x 0 = initial i j x := by
      funext a U
      rw [total,direct,evolve_zero,through_zero,add_zero]
    rw [hf,he]
    exact initial_variation h x
  | succ m ih =>
    have hf : transported (N := N) i j (m+1) =
        fun U ↦ heatStep U (unitStep i + unitStep j) (transported i j m U) :=
      funext (transport_step i j m)
    have he : total i j x (m+1) = fun a U ↦
        insertion j x (unitStep i + unitStep j) a U (transported i j m U) +
        heatStep U (unitStep i + unitStep j) (total i j x m a U) := by
      funext a U
      rw [total,direct,evolve_succ,through_succ,total,direct,map_add]
      abel
    rw [hf,he]
    exact ih.step _

variable [∀ i, NeZero (N i)]

def testing (i j : Fin 4) (m : ℕ) (U : Ω) :=
  down U i (unitStep i + unitStep j) (transported i j m U)

def variationAt (i j : Fin 4) (x : Λ) (m : ℕ) (a : Fin 3) (U : Ω) :=
  down U i (unitStep i + unitStep j) (total i j x m a U) x

omit [∀ i, NeZero (N i)] in
theorem testing_varies {i j : Fin 4} (h : i ≠ j) (x : Λ) (m : ℕ) :
    Test j x (fun U ↦ testing i j m U x) (variationAt i j x m) :=
  ((transport_varies h x m).other h (unitStep i + unitStep j)).test x

def fixedTrace (i j : Fin 4) (m : ℕ) (U : Ω) :=
  ∑ x, ∑ a, pairing (initial i j x a U) (direct i j x m a U)

def travelTrace (i j : Fin 4) (m : ℕ) (U : Ω) :=
  ∑ x, ∑ a, pairing (initial i j x a U) (through i j x m a U)

def tested (i j : Fin 4) (m : ℕ) (t : ℝ) (U : Ω) :=
  pairing (noise t U j) (testing i j m U)

theorem trace_split (i j : Fin 4) (m : ℕ) (U : Ω) :
    ∑ x, divAt j x (variationAt i j x m) U = fixedTrace i j m U + travelTrace i j m U := by
  unfold fixedTrace travelTrace
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← pairing_add_right,← total,initial,dual]
  change _ = pairing (spike x (rotationTangent j x a U)) _
  rw [spike_pair]
  rfl

theorem tested_cont {i j : Fin 4} (h : i ≠ j) (m : ℕ) (t : ℝ) :
    Continuous (tested (N := N) i j m t) :=
  pairing_cont (X := fun U ↦ noise t U j) (Z := testing i j m)
    (noise_cont t j) (fun x ↦ (testing_varies h x m).cont)

theorem fixed_cont {i j : Fin 4} (h : i ≠ j) (m : ℕ) :
    Continuous (fixedTrace (N := N) i j m) := by
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun a _ ↦ ?_
  have hi := (initial_variation h x).dot a
  exact pairing_cont (X := initial i j x a) (Z := direct i j x m a)
    hi (evolve_cont hi (unitStep i + unitStep j) m)

theorem travel_cont {i j : Fin 4} (h : i ≠ j) (m : ℕ) :
    Continuous (travelTrace (N := N) i j m) := by
  have he : travelTrace (N := N) i j m = fun U ↦
      (∑ x, divAt j x (variationAt i j x m) U) - fixedTrace i j m U := by
    funext U
    rw [trace_split,add_sub_cancel_left]
  rw [he]
  exact (continuous_finsetSum _ fun x _ ↦ (testing_varies h x m).div_cont).sub (fixed_cont h m)

theorem tested_response (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    2*t * E t N (tested i j m t) =
      E t N (fixedTrace i j m) + E t N (travelTrace i j m) := by
  have hc := continuous_charPlaq G su2FundRep
  let f (x : Λ) (U : Ω) := D (noise t U j x) (testing i j m U x)
  let g (x : Λ) := divAt j x (variationAt i j x m)
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    (noise_cont t j x).inner (testing_varies h x m).cont
  have hg (x : Λ) (_ : x ∈ univ) : Continuous (g x) := (testing_varies h x m).div_cont
  have he : (fun U ↦ ∑ x, g x U) = fun U ↦ fixedTrace i j m U + travelTrace i j m U :=
    funext (trace_split i j m)
  rw [← ymExpect4D_add G hc t N (fixed_cont h m) (travel_cont h m),← he]
  unfold tested pairing
  rw [Peristrophe.ymExpect4D_sum hc t univ f hf,mul_sum,
    Peristrophe.ymExpect4D_sum hc t univ g hg]
  exact sum_congr rfl fun x _ ↦ (testing_varies h x m).ward hN ht

omit [∀ i, NeZero (N i)] in
theorem transport_flip (i j : Fin 4) (m : ℕ) (U : Ω) :
    transported i j m U = -transported j i m U := by
  rw [transported,face_anti,map_neg,add_comm (unitStep i),transported]

theorem tested_pair (i j : Fin 4) (m : ℕ) (t : ℝ) (U : Ω) :
    pairing (transported i j m U) (up U i (unitStep j) (noise t U j)) = tested i j m t U := by
  rw [pairing_symm,dual]
  rfl

theorem tangent_eq (i j : Fin 4) (m : ℕ) (t : ℝ) (U : Ω) :
    tangent i j t m U = tested i j m t U + tested j i m t U := by
  rw [tangent,curl,pairing_sub_right,tested_pair,transport_flip i j,← tested_pair j i]
  simp only [pairing,Pi.neg_apply,inner_neg_left,sum_neg_distrib,sub_neg_eq_add]

theorem tangent_continuous {i j : Fin 4} (h : i ≠ j) (m : ℕ) (t : ℝ) :
    Continuous (tangent (N := N) i j t m) := by
  rw [show tangent (N := N) i j t m = _ from funext (tangent_eq i j m t)]
  exact (tested_cont h m t).add (tested_cont h.symm m t)

theorem tangent_response (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    2*t * E t N (tangent i j t m) =
      (E t N (fixedTrace i j m) + E t N (travelTrace i j m)) +
      (E t N (fixedTrace j i m) + E t N (travelTrace j i m)) := by
  rw [show tangent (N := N) i j t m = _ from funext (tangent_eq i j m t),
    ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N
      (tested_cont h m t) (tested_cont h.symm m t),mul_add,
    tested_response hN h m ht,tested_response hN h.symm m ht]

theorem nonlinear_continuous (i j : Fin 4) (m : ℕ) (t : ℝ) :
    Continuous (nonlinearAt (N := N) i j t m) :=
  pairing_cont (X := transported i j m) (Z := fun U ↦ source t U i j)
    (transported_cont i j m) (source_cont t i j)

theorem item_response (hN : ∀ i, 2 ≤ N i) {i j : Fin 4} (h : i ≠ j)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    32*t * E t N (item i j t m) =
      (E t N (fixedTrace i j m) + E t N (travelTrace i j m)) +
      (E t N (fixedTrace j i m) + E t N (travelTrace j i m)) +
      2*t * E t N (nonlinearAt i j t m) := by
  unfold item
  rw [ymExpect4D_const_mul,ymExpect4D_add G (continuous_charPlaq G su2FundRep) t N
    (tangent_continuous h m t) (nonlinear_continuous i j m t)]
  linarith only [tangent_response hN h m ht]

end
end Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D
