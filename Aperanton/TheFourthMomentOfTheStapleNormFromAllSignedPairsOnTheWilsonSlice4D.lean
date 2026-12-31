/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoOuterLinkMomentsOfAnExponentialWilsonStrip4D

/-!
# The mixed terms in the square of the four-staple energy

Only two readings of the same pair of incidences need the full second
moment. For different pairs, two distinct outer links are each private to
one reading. The action contains no face meeting both. Condition in both
orders and take Cauchy on the remaining common spatial law.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.StarFour
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.HingeEnergy
  (rim two_incident realize_incident staple_second)
open Aperanton.WilsonHaarContraction4D.OuterSpin (single L cross pair_bounds)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SomeLinksOfASquare4D (tupOf)
open Aperanton.SixLinksRoundTwoSquares4D (sideMember_congr)
open Aperanton.SquareOfTheSlice4D (mem_outerSet)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.PairsOfTwoPlanes4D (across across_ne)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D (stapleSize continuous_stapleSize)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D
  (incid mem_incid card_incid_le fst_injOn_incid stapleAt)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (mem_starSet)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (charPlaq_one)
open private transport transport_read from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private cInt expSpatial sp_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private unroll positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private rim_ct member_eq expansion from
  Aperanton.TheSixMixedTermsInTheMeanSquaredStapleOfTheFourSiteWilsonSlice4D
noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "P" => Plaquette3D Λ
local notation "H" => (P × Fin 4)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)

private theorem even4 : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num

def outer (a : H) := plaqLinks3D a.1 (across a.2)

private theorem apart {e : E} {a b : H} (ha : a ∈ incid e) (hb : b ∈ incid e)
    (hne : a ≠ b) :
    FarFromSome a.1 (othersOf a.2) (outer b) ∧ Apart [outer a] [outer b] := by
  have hd : a.1 ≠ b.1 := fun he ↦ hne (fst_injOn_incid even4 e ha hb he)
  obtain ⟨c,hp,hq,hi,hj,hl⟩ := realize_incident a.1 b.1 a.2 b.2
    ((mem_incid.mp ha).trans (mem_incid.mp hb).symm) hd
  have h : FarFromSome a.1 (othersOf a.2) (outer b) := by
    have hh := c.far
    rw [hp,hq,hi,hl] at hh
    exact hh
  refine ⟨h,fun x hx hx' ↦ h.1 _ ((List.mem_singleton.mp hx).symm.trans
    (List.mem_singleton.mp hx')),?_⟩
  intro p i j hi hj
  by_cases he : p = a.1
  · subst p
    exact h.1 _ (List.mem_singleton.mp hj)
  exact h.2 _ ((mem_othersOf _ _).mpr (across_ne _)) p (mem_outerSet.mpr
    ⟨he,mem_starSet.mpr ⟨i,List.mem_singleton.mp hi⟩⟩) j (List.mem_singleton.mp hj)

private lemma fixed {e : E} {a b : H} (ha : a ∈ incid e) (hb : b ∈ incid e) (hn : a ≠ b)
    (V : Ω) (x : SU2Group) :
    stapleAt a.1 a.2 (Function.update V (outer b) x) = stapleAt a.1 a.2 V := by
  rw [← member_eq,← member_eq]
  apply sideMember_congr
  intro k hk
  unfold tupOf
  rw [Function.update_of_ne ((apart ha hb hn).1.1 k)]

private lemma reversed (a b : H) : rim a b = rim b a := by
  funext V
  unfold rim
  rw [← charPlaq_inv SU2Group su2FundRep (stapleAt a.1 a.2 V * _),mul_inv_rev,inv_inv]

private theorem once {e : E} {a b : H} (ha : a ∈ incid e) (hb : b ∈ incid e)
    (hne : a ≠ b) : single (outer b) (rim a b) := by
  intro V
  obtain ⟨A,B,d,h⟩ := transport_read b.1 (across_ne b.2) V
  obtain ⟨X,i,hx⟩ := unroll (stapleAt a.1 a.2 V * A) B d
  refine ⟨X,i,fun y ↦ ?_⟩
  have hu := h y
  unfold transport at hu
  rw [member_eq] at hu
  unfold rim
  rw [fixed ha hb hne,← hx]
  unfold outer
  rw [hu]
  simp only [mul_assoc]

theorem second {e : E} {a b : H} (ha : a ∈ incid e) (hb : b ∈ incid e)
    (hne : a ≠ b) :
    (∫ X, rim a b X ^ 2 * expSpatial X ∂μ₃) ≤ 1.335671 * Z₀ ∧
    (∫ X, L (outer b) (rim a b) X ^ 2 * expSpatial X ∂μ₃) ≤ 0.508 * Z₀ :=
  pair_bounds (apart hb ha hne.symm).2 (rim_ct _ _) (once ha hb hne)
    (by rw [reversed]; exact once hb ha hne.symm)

private theorem held_at {e : E} {a b c : H} (ha : a ∈ incid e) (hb : b ∈ incid e)
    (hc : c ∈ incid e) (ha' : a ≠ c) (hb' : b ≠ c) : held [outer c] (rim a b) := by
  intro t ht V x
  obtain rfl := List.mem_singleton.mp ht
  unfold rim
  rw [fixed ha hc ha',fixed hb hc hb']

theorem different {e : E} {a b c d : H} (ha : a ∈ incid e) (hb : b ∈ incid e)
    (hc : c ∈ incid e) (hd : d ∈ incid e) (hab : a ≠ b) (hcd : c ≠ d)
    (hn : ¬(a = c ∧ b = d)) (hr : ¬(b = c ∧ a = d)) :
    (∫ X, rim a b X * rim c d X * expSpatial X ∂μ₃) ≤ 0.508 * Z₀ := by
  have hg {i j k l : H} (hi : i ∈ incid e) (hj : j ∈ incid e) (hk : k ∈ incid e)
      (hl : l ∈ incid e) (h₁ : i ≠ j) (h₂ : k ≠ l) (h₃ : i ≠ l) (h₄ : k ≠ j)
      (h₅ : j ≠ l) :
      (∫ X, rim i j X * rim k l X * expSpatial X ∂μ₃) ≤ 0.508 * Z₀ :=
    cross (apart hj hl h₅).2 (rim_ct _ _) (rim_ct _ _)
      (held_at hk hl hj h₄ h₅.symm) (held_at hi hj hl h₃ h₅)
      (second hi hj h₁).2 (second hk hl h₂).2
  by_cases hac : a = c
  · subst c
    exact hg ha hb hc hd hab hcd hcd hab (fun h ↦ hn ⟨rfl,h⟩)
  by_cases had : a = d
  · subst d
    rw [reversed c a]
    exact hg ha hb hd hc hab hac hac hab (fun h ↦ hr ⟨h,rfl⟩)
  by_cases hbc : b = c
  · subst c
    rw [reversed a b]
    exact hg hb ha hc hd hab.symm hcd hcd hab.symm had
  by_cases hbd : b = d
  · subst d
    rw [reversed a b,reversed c b]
    exact hg hb ha hd hc hab.symm hcd.symm hbc hab.symm hac
  exact hg ha hb hc hd hab hcd had (Ne.symm hbc) hbd

local notation "I" => (H × H)

private theorem count (e : E) : (((incid e).offDiag.card) : ℝ) ≤ 12 := by
  have h := card_incid_le even4 e
  have : (incid e).offDiag.card ≤ 12 := by
    rw [Finset.offDiag_card]
    generalize (incid e).card = n at *
    interval_cases n <;> decide
  exact_mod_cast this

def tracePair (a : I) := rim a.1 a.2
def moment (p q : I) := ∫ X, tracePair p X * tracePair q X * expSpatial X ∂μ₃

private theorem total_one {e : E} {p : I} (hp : p ∈ (incid e).offDiag) :
    (∑ q ∈ (incid e).offDiag, moment p q) ≤ 7.751342 * Z₀ := by
  classical
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hp
  have hdiag : moment p p ≤ 1.335671 * Z₀ := by
    simpa only [moment,tracePair,sq] using (second ha hb hab).1
  have hr : moment p p.swap = moment p p := by
    unfold moment tracePair
    simp only [Prod.fst_swap,Prod.snd_swap,reversed p.2 p.1]
  have bound (q : I) (hq : q ∈ (incid e).offDiag) :
      moment p q ≤ 0.508 * Z₀ + (if q = p then 0.827671 * Z₀ else 0) +
        (if q = p.swap then 0.827671 * Z₀ else 0) := by
    by_cases h₁ : q = p
    · rw [h₁,ite_eq_left rfl]
      split <;> linarith only [hdiag,hz]
    rw [ite_eq_right h₁]
    by_cases h₂ : q = p.swap
    · rw [h₂,ite_eq_left rfl,hr]
      linarith only [hdiag]
    rw [ite_eq_right h₂,add_zero,add_zero]
    obtain ⟨hc,hd,hcd⟩ := Finset.mem_offDiag.mp hq
    exact different ha hb hc hd hab hcd
      (fun h ↦ h₁ (Prod.ext h.1 h.2).symm) (fun h ↦ h₂ (Prod.ext h.1 h.2).symm)
  have ht := Finset.sum_le_sum bound
  have hp' : p.swap ∈ (incid e).offDiag := Finset.mem_offDiag.mpr ⟨hb,ha,hab.symm⟩
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at ht
  have lone (a : I) (ha : a ∈ (incid e).offDiag) :
      (∑ q ∈ (incid e).offDiag, if q = a then 0.827671 * Z₀ else 0) = 0.827671 * Z₀ := by
    rw [Finset.sum_eq_single_of_mem a ha,ite_eq_left rfl]
    exact fun q _ hq ↦ ite_eq_right hq
  rw [lone p hp,lone p.swap hp'] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (count e) hz]

private theorem difference_square (e : E) :
    (∫ X, (∑ p ∈ (incid e).offDiag, tracePair p X)^2 * expSpatial X ∂μ₃) ≤
      93.016104 * Z₀ := by
  let T := (incid e).offDiag
  have hi (p q : I) : Integrable (fun X ↦ tracePair p X * tracePair q X * expSpatial X) μ₃ :=
    cInt _ (((rim_ct _ _).mul (rim_ct _ _)).mul sp_ct.2)
  have hu : (∫ X, (∑ p ∈ T, tracePair p X)^2 * expSpatial X ∂μ₃) =
      ∑ p ∈ T, ∑ q ∈ T, moment p q := by
    simp_rw [sq,Finset.sum_mul_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hi p q)]
    exact Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ (fun q _ ↦ hi p q)
  rw [hu]
  refine (Finset.sum_le_sum fun p hp ↦ total_one hp).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  linarith only [mul_le_mul_of_nonneg_right (count e) hz]

private lemma off_sum {α : Type} (S : Finset α) (f : α × α → ℝ) :
    (∑ p ∈ S ×ˢ S, f p) = (∑ a ∈ S, f (a,a)) + ∑ p ∈ S.offDiag, f p := by
  let _ : DecidableEq α := Classical.decEq α
  rw [← Finset.diag_union_offDiag,Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag]

private lemma defect (e : E) (X : Ω) :
    (∑ p ∈ (incid e).offDiag, tracePair p X) =
      2 * (stapleSize e X ^ 2 - (incid e).card) := by
  classical
  have h : ∑ p ∈ (incid e) ×ˢ (incid e), tracePair p X = 2 * stapleSize e X ^ 2 := by
    rw [Finset.sum_product]
    exact expansion e X
  rw [off_sum] at h
  have h₁ : (∑ a ∈ incid e, tracePair (a,a) X) = (incid e).card * (2:ℝ) := by
    simp [tracePair,rim,charPlaq_one]
  rw [h₁] at h
  linarith only [h]

theorem fourth (e : E) :
    (∫ X, stapleSize e X ^ 4 * expSpatial X ∂μ₃) ≤ 55.239 * Z₀ := by
  let k : ℝ := (incid e).card
  have hk : 0 ≤ k := by positivity
  have hu : k ≤ 4 := by unfold k; exact_mod_cast card_incid_le even4 e
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  have h := difference_square e
  have hv (X : Ω) : (∑ p ∈ (incid e).offDiag, tracePair p X)^2 * expSpatial X =
      4 * (stapleSize e X ^ 4 * expSpatial X) -
      (8 * k) * (stapleSize e X ^ 2 * expSpatial X) + 4 * k ^ 2 * expSpatial X := by
    rw [defect]
    unfold k
    ring
  have h₁ := (cInt μ₃ (((continuous_stapleSize e).pow 4).mul sp_ct.2)).const_mul (4:ℝ)
  have h₂ := (cInt μ₃ (((continuous_stapleSize e).pow 2).mul sp_ct.2)).const_mul (8*k)
  have h₃ := (cInt μ₃ sp_ct.2).const_mul (4*k^2)
  simp_rw [hv] at h
  erw [integral_add (h₁.sub h₂) h₃,integral_sub h₁ h₂] at h
  rw [integral_const_mul,integral_const_mul,integral_const_mul] at h
  simp only [Pi.mul_apply,Pi.pow_apply] at h
  linarith only [h,hz,mul_le_mul_of_nonneg_left (staple_second e) hk,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 7.996 - k by linarith)) hz]

end
end Aperanton.WilsonHaarContraction4D.StarFour
