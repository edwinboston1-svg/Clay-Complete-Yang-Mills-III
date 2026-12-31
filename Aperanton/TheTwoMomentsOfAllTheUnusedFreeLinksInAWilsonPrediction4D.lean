/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BothOrdersOfEverySkewAndStripRowAtTheWilsonEndpoint4D

/-!
# Integrate all unused free links in the energy of the private update

The exterior is common to every conditional integration. The first
spin multiplies the walk on refreshed links. On the other free links
the second spin acts on the square minus one. Only the energy integral
uses these additional updates.
-/
set_option autoImplicit false
set_option maxRecDepth 2600
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindPrediction
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (su2_link_tilt_staples)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (stapleSize stapleSize_eq_of_polar linkLev continuous_linkLev)
open private cInt sp_ct expSpatial from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open Aperanton.SquareOfTheSlice4D
  (listInt listInt_pos condList continuous_condList integral_condList)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (restW spatW_update_eq)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SomeLinksOfASquare4D (word4 word4_tilted)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.RunsOfAWalk4D (Apart condList_update_of_apart)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open private hw hp updating from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D

open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.OuterSpin
open private first_two second_single both_reads L_ct exterior pull from
  Aperanton.TheTwoOuterLinkMomentsOfAnExponentialWilsonStrip4D
open Aperanton.SquareOfTheSlice4D (condList_update_of_mem)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (exists_walkVal_update)
open private unroll from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private plane_ct plane_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private link_transfer from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private transfer_bound from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D

open private apart_ne freeze frozen_L once from
  Aperanton.TheUnusedLinksOfAFreeWilsonTripleInTheSquaredConditionalPrediction4D
noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)
local notation "μH" => probHaar SU2Group
local notation "U" => Function.update


def run : List E → (Ω → ℝ) → Ω → ℝ
  | [], f => f
  | e::a, f => run a (L e f)

def independent (l : List E) : Prop := l.Pairwise fun e j ↦ Apart [e] [j]

def linear (l : List E) (f : Ω → ℝ) : Prop := ∀ e ∈ l, single e f

def sameOff (a : List E) (X Y : Ω) : Prop := ∀ e ∉ a, Y e = X e

theorem run_ct (a : List E) {f : Ω → ℝ} (hf : Continuous f) : Continuous (run a f) := by
  induction a generalizing f with
  | nil => exact hf
  | cons e a ih => exact ih (L_ct e hf)

private theorem scalar (a b : List E) (V : Ω) (c : ℝ) (f g : Ω → ℝ)
    (h : ∀ X, sameOff (a ++ b) V X → f X = c * g X) :
    ∀ X, sameOff b V X → run a f X = c * run a g X := by
  induction a generalizing f g with
  | nil => exact h
  | cons e a ih =>
    apply ih (L e f) (L e g)
    intro X hx
    apply pull
    intro y
    apply h
    intro j hj
    simp only [List.cons_append,List.mem_cons,not_or] at hj
    rw [Function.update_of_ne hj.1,hx j hj.2]

private theorem at_origin {e : E} (a : List E) (ha : ∀ j ∈ a, Apart [e] [j]) (V : Ω) :
    ∃ (u : SU2Group) (b : ℝ), |b| ≤ 0.3345 ∧ ∀ (X : Ω), sameOff a V X →
      ∀ f : Ω → ℝ, single e f →
        L e f X = linkLev endpoint e V * f (U X e u) ∧
        L e (fun Y ↦ f Y ^ 2 - 1) X = b * (f (U X e u) ^ 2 - 1) := by
  induction a with
  | nil =>
    obtain ⟨u,b,hb,h⟩ := first_two e V
    refine ⟨u,b,hb,fun X hx ↦ ?_⟩
    rw [show X = V from funext fun j ↦ hx j (by simp)]
    exact h
  | cons j a ih =>
    obtain ⟨u,b,hb,h⟩ := ih (fun i hi ↦ ha i (List.mem_cons_of_mem _ hi))
    refine ⟨u,b,hb,fun X hx f hf ↦ ?_⟩
    have hj := ha j (List.mem_cons_self ..)
    have hr : sameOff a V (U X j (V j)) := by
      intro i hi
      by_cases he : i = j
      · subst i; simp
      rw [Function.update_of_ne he,hx i (by simp [he,hi])]
    have hs := h _ hr _ (freeze hj hf (X j))
    have ht : U (U X j (V j)) j (X j) = X := by simp
    rw [← frozen_L hj f _ (X j),ht,Function.update_comm (apart_ne hj),ht] at hs
    have hw := frozen_L hj (fun Y ↦ f Y ^ 2 - 1) (U X j (V j)) (X j)
    rw [ht] at hw
    exact ⟨hs.1,hw.trans hs.2⟩

private lemma pin_linear {e : E} {a : List E} {f : Ω → ℝ}
    (hi : independent (e::a)) (hf : linear (e::a) f) (u : SU2Group) :
    linear a (fun X ↦ f (U X e u)) := by
  intro j hj
  exact freeze ((List.pairwise_cons.mp hi).1 j hj).symm (hf j (List.mem_cons_of_mem _ hj)) u

private lemma run_sub (a : List E) {f : Ω → ℝ} (hf : Continuous f) :
    run a (fun X ↦ f X - 1) = fun X ↦ run a f X - 1 := by
  have hs (t : E) (X : Ω) (a : Ω → ℝ) (ha : Continuous a) :
      L t (fun Y ↦ a Y - 1) X = L t a X - 1 := by
    have hz := listInt_pos SU2Group [t] sp_ct.2 positive_exp X
    change (∫ x, (a (U X t x) - 1) * expSpatial (U X t x) ∂μH) /
      listInt SU2Group [t] expSpatial X = (∫ x, a (U X t x) *
        expSpatial (U X t x) ∂μH) / listInt SU2Group [t] expSpatial X - 1
    simp only [sub_mul,one_mul]
    erw [integral_sub (cInt μH ((ha.comp (updating X t)).mul (sp_ct.2.comp (updating X t))))
      (cInt μH (sp_ct.2.comp (updating X t)))]
    rw [sub_div]
    change _ - listInt SU2Group [t] expSpatial X / listInt SU2Group [t] expSpatial X = _
    rw [div_self hz.ne']
    rfl
  induction a generalizing f with
  | nil => rfl
  | cons e a ih =>
    rw [run,show L e (fun X ↦ f X - 1) = (fun X ↦ L e f X - 1) from
      funext fun X ↦ hs e X f hf,ih (L_ct e hf)]
    rfl

theorem adjoint {a : List E} (h : independent a) {f : Ω → ℝ} (hf : linear a f)
    (hu : ∀ X, |f X| ≤ 2) (V : Ω) :
    |run a (fun X ↦ f X ^ 2 - 1) V| ≤ 3 * 0.3345 ^ a.length := by
  induction a generalizing f with
  | nil =>
    have hv := sq_le_sq.mpr (show |f V| ≤ |(2:ℝ)| by simpa using hu V)
    simp only [run,List.length_nil,pow_zero,mul_one,abs_le]
    constructor <;> linarith only [hv,sq_nonneg (f V)]
  | cons e a ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨u,b,hb,hV⟩ := at_origin a ha V
    let g : Ω → ℝ := fun X ↦ f (U X e u)
    have h₁ := ih ht (pin_linear h hf u) (fun X ↦ hu _)
    have hc := scalar a [] V b (L e (fun X ↦ f X ^ 2 - 1)) (fun X ↦ g X ^ 2 - 1)
      (fun X hx ↦ (hV X (by simpa using hx) f (hf e (by simp))).2)
    rw [run,hc V (fun _ _ ↦ rfl),abs_mul,List.length_cons,pow_succ]
    exact (mul_le_mul hb h₁ (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem prediction_sq (a b : List E) (h : independent (a ++ b))
    {f : Ω → ℝ} (hf : linear (a ++ b) f) (hu : ∀ X, |f X| ≤ 2) (hc : Continuous f) (V : Ω) :
    run b (fun X ↦ run a f X ^ 2) V ≤
      (1 + 3 * 0.3345 ^ b.length) * (∏ e ∈ a.toFinset, linkLev endpoint e V) ^ 2 := by
  induction a generalizing f with
  | nil =>
    have hv := le_of_abs_le (adjoint h hf hu V)
    rw [List.nil_append,run_sub b (show Continuous (fun X ↦ f X ^ 2) from hc.pow 2)] at hv
    simp only [run,List.toFinset_nil,Finset.prod_empty,one_pow,mul_one]
    linarith only [hv]
  | cons e a ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨u,_,_,hV⟩ := at_origin (a ++ b) ha V
    let g : Ω → ℝ := fun X ↦ f (U X e u)
    have hg : Continuous g := hc.comp (by fun_prop)
    have hv := ih ht (pin_linear h hf u) (fun X ↦ hu _) hg
    have hy := scalar a b V (linkLev endpoint e V) (L e f) g
      (fun X hx ↦ (hV X hx f (hf e (by simp))).1)
    have hz := scalar b [] V (linkLev endpoint e V ^ 2)
      (fun X ↦ run a (L e f) X ^ 2) (fun X ↦ run a g X ^ 2)
      (fun X hx ↦ by rw [hy X (by simpa using hx),mul_pow])
    have hn : e ∉ a.toFinset := fun he ↦ apart_ne
      (ha e (List.mem_append.mpr (.inl (List.mem_toFinset.mp he)))) rfl
    rw [run,hz V (fun _ _ ↦ rfl),List.toFinset_cons,Finset.prod_insert hn,mul_pow]
    exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by ring)

end
end Aperanton.WilsonHaarContraction4D.WindPrediction
