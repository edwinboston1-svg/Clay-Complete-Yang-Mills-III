/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoExactCountsOfTheDisjointSkewRowsAndTheReadHinges4D
import Aperanton.TheThreeLinkPredictionFromTheConditionalSpinTwoMomentOfTheFourExteriorLinks4D

/-!
# Testing the unrefreshed edges after the two conditional predictions

Keep one or two unused free edges inside the common spatial law. Only
the energy integral changes variables on these links, after the second
observable has left by Cauchy. Neither the predictor nor its exterior
record is replaced in the original covariance.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SpareLinks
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

private theorem apart_ne {e j : E} (h : Apart [e] [j]) : e ≠ j := by
  intro he
  exact h.1 e (List.mem_singleton_self _) (List.mem_singleton.mpr he)

private lemma freeze {e j : E} (h : Apart [e] [j]) {f : Ω → ℝ}
    (he : single e f) (y : SU2Group) : single e (fun X ↦ f (U X j y)) := by
  intro V
  obtain ⟨a,i,ha⟩ := he (U V j y)
  refine ⟨a,i,fun z ↦ ?_⟩
  dsimp only
  rw [Function.update_comm (apart_ne h)]
  exact ha z

private theorem frozen_L {e j : E} (h : Apart [e] [j]) (f : Ω → ℝ)
    (V : Ω) (y : SU2Group) : L e f (U V j y) = L e (fun X ↦ f (U X j y)) V := by
  have hh := condList_update_of_apart hp h (fun X ↦ f (U X j y))
    (List.mem_singleton_self j) (fun X x ↦ by rw [Function.update_idem]) V y
  refine Eq.trans ?_ hh
  change (∫ x, f (U (U V j y) e x) * expSpatial (U (U V j y) e x) ∂μH) / _ =
    (∫ x, f (U (U (U V j y) e x) j y) * expSpatial (U (U V j y) e x) ∂μH) / _
  simp only [Function.update_comm (apart_ne h),Function.update_idem]

private theorem two_reads {e j : E} (h : Apart [e] [j]) (V : Ω) :
    ∃ u v : SU2Group, ∀ f : Ω → ℝ, single e f → single j f →
      L j (L e f) V = (linkLev endpoint e V * linkLev endpoint j V) *
        f (U (U V j v) e u) := by
  obtain ⟨u,_,_,he⟩ := first_two e V
  obtain ⟨v,_,_,hj⟩ := first_two j V
  refine ⟨u,v,fun f h₁ h₂ ↦ ?_⟩
  let g := fun X : Ω ↦ f (U X e u)
  have hg : single j g := by
    intro X
    obtain ⟨a,i,ha⟩ := h₂ (U X e u)
    refine ⟨a,i,fun z ↦ ?_⟩
    unfold g
    rw [Function.update_comm (apart_ne h).symm]
    exact ha z
  have hr (z : SU2Group) : L e f (U V j z) = linkLev endpoint e V * g (U V j z) := by
    rw [frozen_L h f V z,(he _ (freeze h h₁ z)).1,Function.update_comm (apart_ne h)]
  rw [pull j _ V _ g hr,(hj _ hg).1,mul_assoc]

theorem third {e j k : E} (he : Apart [e] [k]) (hj : Apart [j] [k])
    (hd : Apart [e] [j]) {f : Ω → ℝ} (hf : Continuous f)
    (h₁ : single e f) (h₂ : single j f) (h₃ : single k f) (V : Ω) :
    L k (fun X ↦ L j (L e f) X ^ 2) V ≤
      2.0035 * (linkLev endpoint e V * linkLev endpoint j V) ^ 2 := by
  obtain ⟨u,v,h⟩ := two_reads hd V
  let g := fun X : Ω ↦ f (U (U X j v) e u)
  have hg : Continuous g := hf.comp (by fun_prop)
  have hk : single k g := by
    intro X
    obtain ⟨a,i,ha⟩ := h₃ (U (U X j v) e u)
    refine ⟨a,i,fun z ↦ ?_⟩
    unfold g
    rw [Function.update_comm (apart_ne hj).symm,Function.update_comm (apart_ne he).symm]
    exact ha z
  have hr (z : SU2Group) : L j (L e f) (U V k z) =
      (linkLev endpoint e V * linkLev endpoint j V) * g (U V k z) := by
    have hu : (fun X ↦ L e f (U X k z)) = L e (fun X ↦ f (U X k z)) :=
      funext fun X ↦ frozen_L he f X z
    rw [frozen_L hj _ V z,hu,h _ (freeze he h₁ z) (freeze hj h₂ z)]
    unfold g
    rw [Function.update_comm (apart_ne hj).symm,Function.update_comm (apart_ne he).symm]
  have hl : L k (fun X ↦ L j (L e f) X ^ 2) V =
      (linkLev endpoint e V * linkLev endpoint j V) ^ 2 * L k (fun X ↦ g X ^ 2) V :=
    pull k _ V _ _ (fun z ↦ by rw [hr,mul_pow])
  rw [hl,mul_comm]
  exact mul_le_mul_of_nonneg_right (second_single hg hk V).2 (sq_nonneg _)

theorem two_spare {e j k : E} (he : Apart [e] [k]) (hj : Apart [j] [k])
    (hd : Apart [e] [j]) {f : Ω → ℝ} (hf : Continuous f)
    (h₁ : single e f) (h₂ : single j f) (h₃ : single k f) (V : Ω) :
    L k (L j (fun X ↦ L e f X ^ 2)) V ≤ 1.335671 * linkLev endpoint e V ^ 2 := by
  obtain ⟨u,_,_,hu⟩ := first_two e V
  let g := fun X : Ω ↦ f (U X e u)
  have hc : Continuous g := hf.comp (by fun_prop)
  have hsingle {a : E} (ha : e ≠ a) (hs : single a f) : single a g := by
    intro X
    obtain ⟨p,i,hp⟩ := hs (U X e u)
    refine ⟨p,i,fun z ↦ ?_⟩
    unfold g
    rw [Function.update_comm ha.symm]
    exact hp z
  have h₂' := hsingle (apart_ne hd) h₂
  have h₃' := hsingle (apart_ne he) h₃
  have step (z y : SU2Group) : L e f (U (U V k z) j y) =
      linkLev endpoint e V * g (U (U V k z) j y) := by
    rw [frozen_L hd, frozen_L he,(hu _ (freeze he (freeze hd h₁ y) z)).1]
    unfold g
    rw [Function.update_comm (apart_ne hd).symm,Function.update_comm (apart_ne he).symm]
  have hv : L k (L j (fun X ↦ L e f X ^ 2)) V =
      linkLev endpoint e V ^ 2 * L k (L j (fun X ↦ g X ^ 2)) V :=
    pull k _ V _ _ fun z ↦ pull j _ (U V k z) _ _ fun y ↦ by rw [step,mul_pow]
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
  have hsub : L j (fun X ↦ g X ^ 2 - 1) = fun X ↦ L j (fun Y ↦ g Y ^ 2) X - 1 :=
    funext fun X ↦ hs _ _ (fun Y ↦ g Y ^ 2) (hc.pow 2)
  have hm := le_of_abs_le (second_two hj hc h₂' h₃' V).1
  rw [hsub,hs k V (L j (fun X ↦ g X ^ 2)) (L_ct j (hc.pow 2))] at hm
  rw [hv,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (sq_nonneg _)

private theorem reduce_price {f y : Ω → ℝ} (hf : Continuous f) (hy : Continuous y)
    (h : (∫ X, f X * y X * expSpatial X ∂μ₃) =
      ∫ X, y X * y X * expSpatial X ∂μ₃) :
    (∫ X, y X ^ 2 * expSpatial X ∂μ₃) ≤ ∫ X, f X ^ 2 * expSpatial X ∂μ₃ := by
  have hi := (cInt μ₃ ((hf.mul hy).mul sp_ct.2)).const_mul (2:ℝ)
  have hj := cInt μ₃ ((hf.pow 2).mul sp_ct.2)
  have hk := cInt μ₃ ((hy.pow 2).mul sp_ct.2)
  have hu : 2 * (∫ X, f X * y X * expSpatial X ∂μ₃) ≤
      (∫ X, f X ^ 2 * expSpatial X ∂μ₃) + ∫ X, y X ^ 2 * expSpatial X ∂μ₃ := by
    erw [← integral_const_mul,← integral_add hj hk]
    refine integral_mono hi (hj.add hk) fun X ↦ ?_
    simp only [Pi.mul_apply,Pi.pow_apply]
    linarith only [mul_nonneg (sq_nonneg (f X - y X)) (positive_exp X).le]
  rw [h] at hu
  simp only [sq] at hu ⊢
  linarith only [hu]

private theorem projection {e : E} {f : Ω → ℝ} (hf : Continuous f)
    (l : List E) (he : e ∈ l) :
    let y := condList SU2Group W₀ l f
    (∫ X, L e f X * y X * expSpatial X ∂μ₃) =
      ∫ X, y X * y X * expSpatial X ∂μ₃ := by
  let y := condList SU2Group W₀ l f
  have hy := continuous_condList SU2Group hw hp l hf
  have hl : held l y := fun a h V x ↦ condList_update_of_mem SU2Group W₀ l f h V x
  have hu : held [e] y := fun a h ↦ hl _ ((List.mem_singleton.mp h).symm ▸ he)
  exact (integral_condList SU2Group hw hp [e] hf hy hu).symm.trans
    (integral_condList SU2Group hw hp l hf hy hl)

theorem first_cost {e j k : E} (he : Apart [e] [k]) (hj : Apart [j] [k])
    (hd : Apart [e] [j]) {f : Ω → ℝ} (hf : Continuous f)
    (h₁ : single e f) (h₂ : single j f) (h₃ : single k f)
    (l : List E) (he' : e ∈ l) :
    (∫ X, condList SU2Group W₀ l f X ^ 2 * expSpatial X ∂μ₃) ≤ 0.338597 * Z₀ := by
  have hm := reduce_price (L_ct e hf) (continuous_condList SU2Group hw hp l hf)
    (projection hf l he')
  have hc : Continuous (fun X ↦ L e f X ^ 2) := (L_ct e hf).pow 2
  refine hm.trans ?_
  rw [exterior j hc,exterior k (L_ct j hc)]
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hl := continuous_linkLev (M := Λ) (fun _ ↦ by norm_num) hn e
  have hu : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  refine le_trans (b := 1.335671 * ∫ X, linkLev endpoint e X ^ 2 * expSpatial X ∂μ₃) ?_ ?_
  · rw [← integral_const_mul]
    refine integral_mono (cInt _ ((L_ct k (L_ct j hc)).mul sp_ct.2))
      ((cInt _ ((hl.pow 2).mul sp_ct.2)).const_mul _) fun X ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (two_spare he hj hd hf h₁ h₂ h₃ X) (positive_exp X).le
  linarith only [StarEnergy.mean_square e,hu]

theorem second_cost {e j k : E} (he : Apart [e] [k]) (hj : Apart [j] [k])
    (hd : Apart [e] [j]) {f : Ω → ℝ} (hf : Continuous f)
    (h₁ : single e f) (h₂ : single j f) (h₃ : single k f)
    (l : List E) (he' : e ∈ l) (hj' : j ∈ l) :
    (∫ X, condList SU2Group W₀ l f X ^ 2 * expSpatial X ∂μ₃) ≤ 0.140301 * Z₀ := by
  let y := condList SU2Group W₀ l f
  have hy := continuous_condList SU2Group hw hp l hf
  have hu : held [j] y := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact condList_update_of_mem SU2Group W₀ l f hj'
  have hc := L_ct j (L_ct e hf)
  have hm := reduce_price hc hy ((integral_condList SU2Group hw hp [j] (L_ct e hf) hy hu).symm.trans
    (projection hf l he'))
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hl := continuous_linkLev (M := Λ) (fun _ ↦ by norm_num) hn
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  refine hm.trans ?_
  rw [exterior k (f := fun X ↦ L j (L e f) X ^ 2) (hc.pow 2)]
  let T : Finset E := {e,j}
  have hc₂ : T.card = 2 := by simp [T,apart_ne hd]
  obtain ⟨u,hu',ha,hb⟩ := HingeEnergy.free_product T (by omega) (by omega)
  rw [hc₂] at ha
  norm_num [HingeEnergy.cap] at ha
  simp only [T,Finset.prod_insert (show e ∉ ({j} : Finset E) by simp [apart_ne hd]),
    Finset.prod_singleton] at hb
  refine le_trans (b := 2.0035 * ∫ X, (linkLev endpoint e X * linkLev endpoint j X) ^ 2 *
    expSpatial X ∂μ₃) ?_ ?_
  · rw [← integral_const_mul]
    refine integral_mono (cInt _ ((L_ct k (hc.pow 2)).mul sp_ct.2))
      ((cInt _ ((((hl e).mul (hl j)).pow 2).mul sp_ct.2)).const_mul _) fun X ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (third he hj hd hf h₁ h₂ h₃ X) (positive_exp X).le
  linarith only [hb,mul_le_mul_of_nonneg_right ha hz,hz]

private lemma once (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    {e : E} (he : e ∈ g.map Prod.fst) : single e (fun X ↦ χ (walkVal g X)) := by
  intro V
  obtain ⟨rev,A,B,hy⟩ := exists_walkVal_update (G := SU2Group) g hg he
  obtain ⟨X,i,hX⟩ := unroll (walkVal A V) (walkVal B V) rev
  exact ⟨X,i,fun x ↦ by simp only [hy,hX]⟩

theorem walk_transfer {e j k : E} (he : Apart [e] [k]) (hj : Apart [j] [k])
    (hd : Apart [e] [j]) (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (ha : e ∈ g.map Prod.fst) (hb : j ∈ g.map Prod.fst) (hc : k ∈ g.map Prod.fst)
    (l : List E) (hl : l.Nodup) (he' : e ∈ l) :
    let z := sliceVariance (condList SU2Group endpointPlane l (fun X ↦ χ (walkVal g X)))
    z ≤ 0.33861 ∧ (j ∈ l → z ≤ 0.140311) := by
  have hf : Continuous (fun X ↦ χ (walkVal g X)) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have tra := link_transfer _ hl hf (fun X ↦ by
    simpa using abs_charPlaq_le_dim SU2Group su2FundRep (walkVal g X))
  have h := continuous_condList SU2Group hw hp l hf
  have h' := continuous_condList SU2Group plane_ct plane_pos l hf
  have hi := once g hg ha
  have hj' := once g hg hb
  have hk := once g hg hc
  refine ⟨(transfer_bound (by norm_num : (0:ℝ) ≤ 0.338597) h h' tra
    (first_cost he hj hd hf hi hj' hk l he')).trans (by norm_num),fun hjl ↦ ?_⟩
  exact (transfer_bound (by norm_num : (0:ℝ) ≤ 0.140301) h h' tra
    (second_cost he hj hd hf hi hj' hk l he' hjl)).trans (by norm_num)

end
end Aperanton.WilsonHaarContraction4D.SpareLinks
