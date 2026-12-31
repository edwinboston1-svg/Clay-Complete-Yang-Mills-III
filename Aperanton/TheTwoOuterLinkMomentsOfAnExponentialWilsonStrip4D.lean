/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BothRestoredFacesOfTheSignedWilsonStripAgainstTheFreeSkewWalk4D

/-!
# Two exterior links in the square of an actual staple reading

The pole used for a first link is chosen from the full star. When a
second link is varied, a frozen test is inserted before changing the
first conditional integral. The separation test makes this the same
conditional probability law at every second-link value.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OuterSpin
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

def single (e : E) (f : Ω → ℝ) :=
  ∀ V : Ω, ∃ (X : Fin 4 → SU2Group) (i : Fin 4), ∀ x : SU2Group,
    f (U V e x) = χ (word4 (U X i x))

def L (e : E) (f : Ω → ℝ) := condList SU2Group W₀ [e] f

private theorem polar (e : E) (V : Ω) :
    ∃ (t : ℝ) (u : SU2Group), 0 ≤ t ∧ t ≤ 1.95568 ∧ t = endpoint * stapleSize e V ∧
      ∀ (X : Fin 4 → SU2Group) (i : Fin 4) (k : ℕ),
      (∫ x, expSpatial (U V e x) * spinChar k (word4 (U X i x)) ∂μH) =
        listInt SU2Group [e] expSpatial V * (spinLevel k t * spinChar k (word4 (U X i u))) := by
  obtain ⟨r,u,hr,hr4,hp,ht⟩ := su2_link_tilt_staples (M := Λ) (fun _ ↦ by norm_num)
    (endpoint : ℝ) e V
  let t := (endpoint : ℝ) * r
  have hw (x : SU2Group) : expSpatial (Function.update V e x) =
      restW W₀ {e} V * Real.exp (t * χ (x * u)) := by
    unfold expSpatial
    rw [spatW_update_eq SU2Group (fun _ ↦ by norm_num),ht x]
  refine ⟨t,u⁻¹,mul_nonneg (by norm_num [endpoint]) hr,?_,?_,?_⟩
  · unfold t
    exact (mul_le_mul_of_nonneg_left hr4 (by norm_num [endpoint] :
      (0:ℝ) ≤ endpoint)).trans (by norm_num [endpoint])
  · exact congrArg ((endpoint : ℝ) * ·) (stapleSize_eq_of_polar hr hp).symm
  intro X i k
  have hm (k : ℕ) : (∫ x, expSpatial (Function.update V e x) *
        spinChar k (word4 (Function.update X i x)) ∂μH) =
      restW W₀ {e} V * (spinLevel k t * tiltZ χ t *
        spinChar k (word4 (Function.update X i u⁻¹))) := by
    simp only [hw,mul_assoc]
    rw [integral_const_mul,word4_tilted]
    ring
  have h0 := hm 0
  simp only [spinChar_zero,spinLevel_zero,mul_one,one_mul] at h0
  change listInt SU2Group [e] expSpatial V = _ at h0
  rw [hm,h0]
  ring

private lemma first_two (e : E) (V : Ω) :
    ∃ (u : SU2Group) (b : ℝ), |b| ≤ 0.3345 ∧ ∀ f : Ω → ℝ, single e f →
      L e f V = linkLev endpoint e V * f (U V e u) ∧
      L e (fun X ↦ f X ^ 2 - 1) V = b * (f (U V e u) ^ 2 - 1) := by
  obtain ⟨t,u,ht,hu,he,hm⟩ := polar e V
  refine ⟨u,spinLevel 2 t,
    (level_four_second_le ht (by linarith only [hu])).2.trans (by norm_num),?_⟩
  intro f hf
  obtain ⟨X,i,hx⟩ := hf V
  have hz := (listInt_pos SU2Group [e] sp_ct.2 positive_exp V).ne'
  have h₂ (g : SU2Group) : spinChar 2 g = χ g ^ 2 - 1 := by
    simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 g
  constructor
  · change (∫ x, f (U V e x) * expSpatial (U V e x) ∂μH) /
        listInt SU2Group [e] expSpatial V = _
    rw [div_eq_iff hz,mul_comm _ (listInt _ _ _ _),hx,linkLev,← he]
    simpa only [hx,spinChar_one,mul_comm] using hm X i 1
  · change (∫ x, (f (U V e x) ^ 2 - 1) * expSpatial (U V e x) ∂μH) /
        listInt SU2Group [e] expSpatial V = _
    rw [div_eq_iff hz,mul_comm _ (listInt _ _ _ _),hx]
    simpa only [hx,h₂,mul_comm] using hm X i 2

private lemma both_reads {e j : E} (hd : Apart [e] [j]) {f : Ω → ℝ}
    (he : single e f) (V : Ω) :
    ∃ (u : SU2Group) (b : ℝ), |b| ≤ 0.3345 ∧ ∀ y : SU2Group,
      L e f (U V j y) = linkLev endpoint e V * f (U (U V e u) j y) ∧
      L e (fun X ↦ f X ^ 2 - 1) (U V j y) = b * (f (U (U V e u) j y) ^ 2 - 1) := by
  obtain ⟨u,b,hb,h⟩ := first_two e V
  refine ⟨u,b,hb,fun y ↦ ?_⟩
  have hn : e ≠ j := by
    intro hh
    exact hd.1 e (List.mem_singleton_self _) (List.mem_singleton.mpr hh)
  have hw' (g : Ω → ℝ) : L e g (U V j y) = L e (fun X ↦ g (U X j y)) V := by
    have hh := condList_update_of_apart hp hd (fun X ↦ g (U X j y))
      (List.mem_singleton_self j) (fun X x ↦ by rw [Function.update_idem]) V y
    refine Eq.trans ?_ hh
    change (∫ x, g (U (U V j y) e x) * expSpatial (U (U V j y) e x) ∂μH) / _ =
      (∫ x, g (U (U (U V j y) e x) j y) * expSpatial (U (U V j y) e x) ∂μH) / _
    simp only [Function.update_comm hn,Function.update_idem]
  have hj : single e (fun X ↦ f (U X j y)) := by
    intro X
    obtain ⟨T,i,ht⟩ := he (U X j y)
    exact ⟨T,i,fun z ↦ by dsimp only; rw [Function.update_comm hn]; exact ht z⟩
  rw [hw',hw']
  exact h _ hj

private theorem second_single {j : E} {f : Ω → ℝ} (hf : Continuous f) (hj : single j f)
    (V : Ω) : |L j (fun X ↦ f X ^ 2 - 1) V| ≤ 1.0035 ∧
      L j (fun X ↦ f X ^ 2) V ≤ 2.0035 := by
  obtain ⟨u,b,hb,h⟩ := first_two j V
  have hv : |L j (fun X ↦ f X ^ 2 - 1) V| ≤ 1.0035 := by
    obtain ⟨X,i,hx⟩ := hj V
    have h₂ (g : SU2Group) : spinChar 2 g = χ g ^ 2 - 1 := by
      simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 g
    rw [(h f hj).2,hx,← h₂,abs_mul]
    exact (mul_le_mul hb ((abs_spinChar_le 2 _).trans (by norm_num : ((2:ℕ) : ℝ)+1 ≤ 3))
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he : L j (fun X ↦ f X ^ 2 - 1) V = L j (fun X ↦ f X ^ 2) V - 1 := by
    have hz := listInt_pos SU2Group [j] sp_ct.2 positive_exp V
    change (∫ x, (f (U V j x) ^ 2 - 1) * expSpatial (U V j x) ∂μH) /
      listInt SU2Group [j] expSpatial V = (∫ x, f (U V j x) ^ 2 *
        expSpatial (U V j x) ∂μH) / listInt SU2Group [j] expSpatial V - 1
    simp only [sub_mul,one_mul]
    have h₁ := cInt μH (sp_ct.2.comp (updating V j))
    have h₂ := cInt μH (((hf.comp (updating V j)).pow 2).mul
      (sp_ct.2.comp (updating V j)))
    erw [integral_sub h₂ h₁]
    rw [sub_div]
    change _ - listInt SU2Group [j] expSpatial V / listInt SU2Group [j] expSpatial V = _
    rw [div_self hz.ne']
    rfl
  exact ⟨hv,by linarith only [he,le_of_abs_le hv]⟩

private lemma pull (j : E) (b : ℝ) (V : Ω) (g f : Ω → ℝ)
    (h : ∀ y : SU2Group, g (U V j y) = b * f (U V j y)) :
    L j g V = b * L j f V := by
  change (∫ x, g (U V j x) * expSpatial (U V j x) ∂μH) / listInt SU2Group [j] expSpatial V =
    b * ((∫ x, f (U V j x) * expSpatial (U V j x) ∂μH) / listInt SU2Group [j] expSpatial V)
  simp_rw [h,mul_assoc]
  rw [integral_const_mul,mul_div_assoc]

theorem second_two {e j : E} (hd : Apart [e] [j]) {f : Ω → ℝ}
    (hf : Continuous f) (he : single e f) (hj : single j f) (V : Ω) :
    |L j (L e (fun X ↦ f X ^ 2 - 1)) V| ≤ 0.335671 ∧
      L j (fun X ↦ L e f X ^ 2) V ≤ 2.0035 * linkLev endpoint e V ^ 2 := by
  obtain ⟨u,b,hb,h⟩ := both_reads hd he V
  let f' : Ω → ℝ := fun X ↦ f (U X e u)
  have hn : j ≠ e := by
    intro hh
    exact hd.1 e (List.mem_singleton_self _) (List.mem_singleton.mpr hh.symm)
  have hc : Continuous f' := hf.comp (by fun_prop)
  have ht : single j f' := by
    intro X
    obtain ⟨Y,i,hy⟩ := hj (U X e u)
    exact ⟨Y,i,fun x ↦ by unfold f';rw [Function.update_comm hn];exact hy x⟩
  have hm := second_single hc ht V
  have hu (y : SU2Group) : f (U (U V e u) j y) = f' (U V j y) := by
    unfold f'
    rw [Function.update_comm hn]
  constructor
  · rw [pull j b V _ (fun X ↦ f' X ^ 2 - 1) (fun y ↦ by rw [(h y).2,hu]),abs_mul]
    exact (mul_le_mul hb hm.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [pull j (linkLev endpoint e V ^ 2) V _ (fun X ↦ f' X ^ 2)
    (fun y ↦ by rw [(h y).1,hu,mul_pow]),mul_comm]
  exact mul_le_mul_of_nonneg_right hm.2 (sq_nonneg _)


private lemma L_ct (e : E) {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (L e f) := continuous_condList SU2Group hw hp [e] hf

private lemma exterior (e : E) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ X, f X * expSpatial X ∂μ₃) = ∫ X, L e f X * expSpatial X ∂μ₃ := by
  have h := integral_condList SU2Group hw hp [e] hf
    (show Continuous (fun _ : Ω ↦ (1:ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at h
  exact h

theorem pair_bounds {e j : E} (hd : Apart [e] [j]) {f : Ω → ℝ}
    (hf : Continuous f) (he : single e f) (hj : single j f) :
    (∫ X, f X ^ 2 * expSpatial X ∂μ₃) ≤ 1.335671 * Z₀ ∧
    (∫ X, L e f X ^ 2 * expSpatial X ∂μ₃) ≤ 0.508 * Z₀ := by
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  have hm := second_two hd hf he hj
  constructor
  · let b : Ω → ℝ := fun X ↦ f X ^ 2 - 1
    have hb : Continuous b := (hf.pow 2).sub continuous_const
    have hc : (∫ X, b X * expSpatial X ∂μ₃) ≤ 0.335671 * Z₀ := by
      rw [exterior e hb,exterior j (L_ct e hb),← integral_const_mul]
      refine integral_mono (cInt _ ((L_ct j (L_ct e hb)).mul sp_ct.2))
        ((cInt μ₃ sp_ct.2).const_mul _) (fun V ↦ ?_)
      exact mul_le_mul_of_nonneg_right (le_of_abs_le (hm V).1) (positive_exp _).le
    simp only [b,sub_mul,one_mul] at hc
    erw [integral_sub (cInt μ₃ ((hf.pow 2).mul sp_ct.2)) (cInt μ₃ sp_ct.2)] at hc
    simp only [Pi.pow_apply,Pi.mul_apply] at hc
    linarith only [hc]
  have ht : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hℓ := continuous_linkLev (M := Λ) (fun _ ↦ by norm_num) ht e
  have hu : Continuous (fun X ↦ L e f X ^ 2) := (L_ct e hf).pow 2
  rw [exterior j hu]
  refine le_trans (b := 2.0035 * ∫ X, linkLev endpoint e X ^ 2 * expSpatial X ∂μ₃) ?_ ?_
  · rw [← integral_const_mul]
    refine integral_mono (cInt μ₃ ((L_ct j hu).mul sp_ct.2))
      ((cInt μ₃ ((hℓ.pow 2).mul sp_ct.2)).const_mul _) (fun V ↦ ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm V).2 (positive_exp _).le
  linarith only [StarEnergy.mean_square e,hz]

open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)

theorem cross {e j : E} (hd : Apart [e] [j]) {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : held [e] g) (hj : held [j] f)
    (hf' : (∫ X, L e f X ^ 2 * expSpatial X ∂μ₃) ≤ 0.508 * Z₀)
    (hg' : (∫ X, L j g X ^ 2 * expSpatial X ∂μ₃) ≤ 0.508 * Z₀) :
    (∫ X, f X * g X * expSpatial X ∂μ₃) ≤ 0.508 * Z₀ := by
  have he' : held [j] (L e f) := fun t ht X x ↦
    condList_update_of_apart hp hd f ht (hj _ ht) X x
  have hu := integral_condList SU2Group hw hp [e] hf hg he
  have hv := integral_condList SU2Group hw hp [j] hg (L_ct e hf) he'
  change (∫ X, f X * g X * expSpatial X ∂μ₃) =
    ∫ X, L e f X * g X * expSpatial X ∂μ₃ at hu
  change (∫ X, g X * L e f X * expSpatial X ∂μ₃) =
    ∫ X, L j g X * L e f X * expSpatial X ∂μ₃ at hv
  simp_rw [mul_comm (g _) (L e f _)] at hv
  rw [hu,hv]
  let a := L j g
  let b := L e f
  have ha := L_ct j hg
  have hb := L_ct e hf
  have hw' : 2 * (∫ X, a X * b X * expSpatial X ∂μ₃) ≤
      (∫ X, a X ^ 2 * expSpatial X ∂μ₃) + (∫ X, b X ^ 2 * expSpatial X ∂μ₃) := by
    have h₁ := cInt μ₃ ((ha.pow 2).mul sp_ct.2)
    have h₂ := cInt μ₃ ((hb.pow 2).mul sp_ct.2)
    rw [← integral_const_mul]
    erw [← integral_add h₁ h₂]
    refine integral_mono ((cInt μ₃ ((ha.mul hb).mul sp_ct.2)).const_mul _)
      (h₁.add h₂) (fun X ↦ ?_)
    simp only [Pi.mul_apply,Pi.pow_apply]
    linarith only [mul_nonneg (sq_nonneg (a X - b X)) (positive_exp X).le]
  unfold a b at hw'
  linarith only [hf',hg',hw']

end
end Aperanton.WilsonHaarContraction4D.OuterSpin
