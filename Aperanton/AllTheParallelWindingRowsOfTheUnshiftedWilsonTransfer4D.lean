/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheOrderedMultiplicityOfTwoOverlappingWilsonStripsAtOneSharedLink4D

/-!
# Parallel winding rows at the polynomial endpoint

Two distinct straight lines of fixed direction have no common link.
Exactly four of the fifteen partners can share an action face. Refresh
one line in these four cells, both lines in the other eleven. Transfer
the whole square, including the global means and partition functions,
to the polynomial law before taking the signed difference.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ParallelRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.WindingLinesAtTheSecondWindow4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
open Aperanton.SixtyOneSquaresNotFar4D (trP trL plaqLinks3D_trP)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk cutCount_side_four integral_line_eq_zero)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.LevelAtMostHalfTheTilt4D (integral_square_le_second)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.RunsOfAWalk4D (Apart condList_update_of_apart)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (su2_integral_condList_walk_sq_le_of_square_mean)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (tilt_line)
open Aperanton.WilsonHaarContraction4D.JointTransfer
open private lo hi from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private expSpatial sp_ct compare_sp cInt vacuum_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "I₄" => ZMod (2 * 2)
local notation "Line" => Fin 3 × I₄ × I₄
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)

private def changed (i : Line) :=
  (lineWalk (lineSite i.1 i.2.1 i.2.2) i.1 4).map Prod.fst

def close (i : Line) : Finset Line :=
  let (a,u,v) := i
  {(a,u,v),(a,u+1,v),(a,u-1,v),(a,u,v+1),(a,u,v-1)}

theorem five : ∀ i : Line, (close i).card = 5 := by decide +kernel

private lemma in_plane (i j : Line) (h : j ∈ close i) : j.1 = i.1 := by
  rcases i with ⟨a,u,v⟩
  simp only [close,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl

private def cross (e : Link3D Λ) : Line :=
  (e.2,e.1 (e.2+1),e.1 (e.2+2))

private lemma cross_read {i : Line} {e : Link3D Λ} (h : e ∈ changed i) : cross e = i := by
  rcases i with ⟨a,u,v⟩
  have h₁ : a+1 ≠ a := (show ∀ a : Fin 3, a+1 ≠ a by decide) a
  have h₂ : a+2 ≠ a := (show ∀ a : Fin 3, a+2 ≠ a by decide) a
  have h₃ : a+2 ≠ a+1 := (show ∀ a : Fin 3, a+2 ≠ a+1 by decide) a
  obtain ⟨he,hx⟩ := fst_mem_lineWalk
    (s := lineSite a u v) (a := a) (n := 4) h
  unfold cross
  rw [he]
  have hu : e.1 (a+1) = u := by
    rw [hx _ h₁]
    simp [lineSite,h₁]
  have hv : e.1 (a+2) = v := by
    rw [hx _ h₂]
    simp [lineSite,h₂,h₃]
  rw [hu,hv]

set_option maxHeartbeats 1250000 in
-- Check all five translated offsets on the periodic slice.
private lemma moved (x : Site3D Λ) {e f : Link3D Λ} (h : cross f ∈ close (cross e)) :
    cross (trL x f) ∈ close (cross (trL x e)) := by
  let g : Line → Line := fun p ↦
    (p.1,p.2.1 + x (p.1+1),p.2.2 + x (p.1+2))
  suffices ∀ i j : Line, j ∈ close i → g j ∈ close (g i) from this (cross e) (cross f) h
  rintro ⟨a,u,v⟩ j hj
  simp only [close,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl <;>
    simp [g,close,add_right_comm,sub_add_eq_add_sub]

set_option maxHeartbeats 1000000 in
-- Check the two transverse displacements on the periodic boundaries by translation.
private lemma together (p : Plaquette3D Λ) (k l : Fin 4)
    (h : (plaqLinks3D p l).2 = (plaqLinks3D p k).2) :
    cross (plaqLinks3D p l) ∈ close (cross (plaqLinks3D p k)) := by
  have base : ∀ a b : Fin 3, ∀ h : a < b, ∀ k l : Fin 4,
      let q : Plaquette3D Λ := (0,⟨(a,b),h⟩)
      (plaqLinks3D q l).2 = (plaqLinks3D q k).2 →
        cross (plaqLinks3D q l) ∈ close (cross (plaqLinks3D q k)) := by
    decide +kernel
  let q : Plaquette3D Λ := (0,p.2)
  have he : trP p.1 q = p := by simp [q,trP]
  have ha (j : Fin 4) : trL p.1 (plaqLinks3D q j) = plaqLinks3D p j := by
    rw [← plaqLinks3D_trP,he]
  rw [← ha l,← ha k] at h ⊢
  exact moved p.1 (base _ _ p.2.2 k l h)

private lemma isolated {i j : Line} (h : j.1 = i.1) (hn : j ∉ close i) :
    Apart (changed i) (changed j) := by
  constructor
  · intro e he hf
    apply hn
    rw [← cross_read he,← cross_read hf]
    simp [cross,close]
  intro p k l hk hl
  apply hn
  rw [← cross_read hl,← cross_read hk]
  exact together p k l (by rw [← cross_read hl,← cross_read hk] at h; exact h)

def meanLine (i : Line) :=
  condList SU2Group W₀ (changed i) (lineChar i)

private lemma continuous_mean (i : Line) : Continuous (meanLine i) :=
  continuous_condList SU2Group
    (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
    (fun _ _ ↦ Real.exp_pos _) _ (continuous_lineChar i)

set_option maxHeartbeats 1600000 in
-- The four longitudinal links are conditionally free at fixed transverse links.
theorem mean_energy (i : Line) :
    (∫ U, meanLine i U ^ 2 * expSpatial U ∂μ₃) ≤ 0.067092 * Z₀ := by
  let s := lineSite i.1 i.2.1 i.2.2
  let g := lineWalk s i.1 4
  let T := lineLinks s i.1 4
  have hnd := nodup_lineWalk_side_four s i.1
  have ht : T.card = 4 := by
    rw [show T = (g.map Prod.fst).toFinset from rfl,
      List.toFinset_card_of_nodup hnd,List.length_map,length_lineWalk]
  have hM : ∀ a, 2 ∣ Λ a := fun _ ↦ ⟨2,rfl⟩
  have h := su2_integral_condList_walk_sq_le_of_square_mean (M := Λ) hM
    (show (0 : ℝ) ≤ endpoint by norm_num [endpoint])
    (mutuallyFree_lineLinks (M := Λ) (fun _ ↦ by norm_num) s i.1 4)
    (Finset.card_pos.mp (show 0 < T.card by omega)) (g := g) hnd
    (fun _ he ↦ List.mem_toFinset.mp he) (changed i) (fun _ he ↦ List.mem_toFinset.mp he)
    (a := 0) (b := 0.027) (π := 6353/10000)
    (by positivity) (by norm_num) (by rw [show lineLinks s i.1 4 = T from rfl,ht]; exact tilt_line)
    (fun p ↦ integral_square_le_second hM (fun _ ↦ by norm_num) lo hi p)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun V ↦ (positive_exp V).le)))
  norm_num [endpoint]

private lemma second (i : Line) :
    (∫ U, lineChar i U ^ 2 * expSpatial U ∂μ₃) ≤ 1.0376 * Z₀ := by
  let s := lineSite i.1 i.2.1 i.2.2
  exact (su2_integral_line_sq_le_second (M := Λ) (fun _ ↦ ⟨2,rfl⟩) (fun _ ↦ by norm_num)
    lo hi s i.1 4 (nodup_lineWalk_side_four s i.1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg fun U ↦ (positive_exp U).le))

private lemma test {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b c t : ℝ} (h₁ : (∫ U, f U ^ 2 * expSpatial U ∂μ₃) ≤ a * Z₀)
    (h₂ : (∫ U, g U ^ 2 * expSpatial U ∂μ₃) ≤ b * Z₀)
    (ht : 0 < t) (hk : a * t ^ 2 + b ≤ 2 * t * c) :
    |∫ U, f U * g U * expSpatial U ∂μ₃| ≤ c * Z₀ := by
  have hi := cInt μ₃ ((hf.pow 2).mul sp_ct.2)
  have hj := cInt μ₃ ((hg.pow 2).mul sp_ct.2)
  have hij := cInt μ₃ ((hf.mul hg).mul sp_ct.2)
  have hs : 0 ≤ Z₀ := integral_nonneg fun U ↦ (positive_exp U).le
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  refine le_trans (b := t^2 * (∫ U, f U ^ 2 * expSpatial U ∂μ₃) +
    (∫ U, g U ^ 2 * expSpatial U ∂μ₃)) ?_ ?_
  · rw [← abs_of_nonneg (show 0 ≤ 2*t by positivity),← abs_mul,
      ← integral_const_mul,← integral_const_mul]
    erw [← integral_add (hi.const_mul (t^2)) hj]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono ((hij.const_mul _).abs) ((hi.const_mul _).add hj)
    intro U
    simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply]
    apply abs_le.mpr
    have hx := (positive_exp U).le
    constructor
    · linarith only [mul_nonneg (sq_nonneg (t*f U + g U)) hx]
    · linarith only [mul_nonneg (sq_nonneg (t*f U - g U)) hx]
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),h₂,mul_le_mul_of_nonneg_right hk hs]

private lemma absent {i j : Line} (hn : j ≠ i) :
    ∀ e ∈ changed i, ∀ U x, lineChar j (Function.update U e x) = lineChar j U := by
  intro e he U x
  have ht : e ∉ changed j := fun hi ↦ hn ((cross_read hi).symm.trans (cross_read he))
  unfold lineChar
  unfold changed at ht
  rw [walkVal_update_of_not_mem ht U x]

private lemma first_update {i j : Line} (hn : j ≠ i) :
    covW (endpoint : ℝ) (lineChar i) (lineChar j) =
      Z₀ * ∫ U, meanLine i U * lineChar j U * expSpatial U ∂μ₃ := by
  have hw := continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ)
  have hp : ∀ p x, 0 < W₀ p x := fun _ _ ↦ Real.exp_pos _
  let s := lineSite i.1 i.2.1 i.2.2
  have h0 := integral_line_eq_zero (M := Λ) i.1 0 4 s (cutCount_side_four 0 (s i.1))
    (endpoint : ℝ)
  have ht := integral_condList SU2Group hw hp (changed i) (continuous_lineChar i)
    (continuous_lineChar j) (absent hn)
  change (∫ U, lineChar i U * expSpatial U ∂μ₃) = 0 at h0
  unfold covW
  unfold expSpatial at h0
  rw [h0,zero_mul,sub_zero,ht]
  rfl

theorem near_limit {i j : Line} (hn : j ≠ i) :
    |covW (endpoint : ℝ) (lineChar i) (lineChar j)| ≤ 0.264 * Z₀^2 := by
  rw [first_update hn,abs_mul,abs_of_nonneg (show 0 ≤ Z₀ from
    integral_nonneg fun U ↦ (positive_exp U).le)]
  refine (mul_le_mul_of_nonneg_left (test (continuous_mean i) (continuous_lineChar j)
    (mean_energy i) (second j) (c := 0.264) (t := 3.93)
    (by norm_num) (by norm_num)) (integral_nonneg fun U ↦ (positive_exp U).le)).trans_eq ?_
  ring

theorem far_limit {i j : Line} (ha : j.1 = i.1) (hn : j ∉ close i) :
    |covW (endpoint : ℝ) (lineChar i) (lineChar j)| ≤ 0.067092 * Z₀^2 := by
  have ap := isolated ha hn
  have hne : j ≠ i := by
    rintro rfl
    rcases j with ⟨a,u,v⟩
    simp [close] at hn
  have hw := continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ)
  have hp : ∀ p x, 0 < W₀ p x := fun _ _ ↦ Real.exp_pos _
  have hr := integral_condList SU2Group hw hp (changed j) (continuous_lineChar j)
    (continuous_mean i) (fun e he ↦
      condList_update_of_apart hp ap (lineChar i) he (absent hne.symm e he))
  rw [first_update hne,abs_mul,abs_of_nonneg (show 0 ≤ Z₀ from
    integral_nonneg fun U ↦ (positive_exp U).le)]
  simp_rw [mul_comm (meanLine i _) (lineChar j _)]
  erw [hr]
  refine (mul_le_mul_of_nonneg_left (test (continuous_mean j) (continuous_mean i)
    (mean_energy j) (mean_energy i) (c := 0.067092) (t := 1)
    (by norm_num) (by norm_num)) (integral_nonneg fun U ↦ (positive_exp U).le)).trans_eq ?_
  ring

local notation "lineCost" => ((1.0376:ℝ)^2 + 4*0.264^2 + 11*0.067092^2)
local notation "faceCost" => ((242164759162465897500:ℝ) / 10^20 -
  22 * (3144306863214422500 / 10^20 - 0.11321505^2) + 131 * 0.03277777^2)

set_option maxHeartbeats 1200000 in
-- One diagonal, four neighbours and eleven distant partners in each parallel class.
theorem parallel (i : Line) :
    ∑ j : Line, covW (endpoint : ℝ) (lineChar i) (lineChar j) ^ 2 ≤ lineCost * Z₀^4 := by
  let N := Finset.univ.filter fun j : Line ↦ j.1 = i.1
  have hf : ∀ j ∉ N, |covW (endpoint : ℝ) (lineChar i) (lineChar j)| ≤ (0 : ℝ) := by
    intro j hj
    have h : j.1 ≠ i.1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [covW_lines_of_ne (endpoint : ℝ) (ℓ := i) (ℓ' := j) h,abs_zero]
  have hn : ∀ j ∉ close i, |covW (endpoint : ℝ) (lineChar i) (lineChar j)| ≤
      0.067092 * Z₀^2 := by
    intro j hj
    by_cases he : j.1 = i.1
    · exact far_limit he hj
    rw [covW_lines_of_ne (endpoint : ℝ) (ℓ := i) (ℓ' := j) he,abs_zero]
    positivity
  have hd : |covW (endpoint : ℝ) (lineChar i) (lineChar i)| ≤ 1.0376 * Z₀^2 := by
    rw [abs_of_nonneg (covW_self_nonneg (endpoint : ℝ) (continuous_lineChar i))]
    rw [show (1.0376:ℝ) = 10376 / 10000 by norm_num]
    exact covW_lineChar_self_le lo hi i
  have h := sum_sq_le_of_classes
    (fun j : Line ↦ covW (endpoint : ℝ) (lineChar i) (lineChar j)) i (close i) N
    (by rcases i with ⟨a,u,v⟩; simp [close])
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,in_plane i j hj⟩)
    hf hn (cC := 0.264 * Z₀^2) (fun _ _ h ↦ near_limit h) hd
  rw [five,show N.card = 16 from card_same_direction _] at h
  refine h.trans_eq ?_
  push_cast
  ring

open Aperanton.SharpCovarianceOfTwoSquares4D
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.ClassesOfPairsOfSquares4D (farFromSome_of_farSomeC)
open private sharp_range from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

private lemma face_total (p : Plaquette3D Λ) :
    ∑ q : Plaquette3D Λ, covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2 ≤ faceCost * Z₀^4 := by
  have he : ∀ i, 2 ∣ Λ i := fun _ ↦ by norm_num
  have hM : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hl : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  refine triple_row (t := 0.11321505) (u := 0.03277777) ?_ ?_ p
  · intro p q h
    obtain ⟨hd,_,i,j,hk⟩ := h
    have hs := sharp_range p q (othersOf i) (othersOf j) (fun k _ l ↦ hd k l)
      (fun k h ↦ farFromSome_of_farSomeC (hk k ((mem_othersOf k j).mp h)))
      (c := 41245 / 100000) (r := 34145 / 100000) (by norm_num) (by norm_num)
      (su2_three_links_range_second he hM hl hu p i)
      (su2_three_links_range_second he hM hl hu q j)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · intro p q h
    have hs := sharp_range p q [0,1,2,3] [0,1,2,3] (fun i _ k ↦ ((h k).ne_link i).symm)
      (fun k _ ↦ farFromSome_of_farLink (h k) _)
      (c := 45345 / 100000) (r := 18185 / 100000) (by norm_num) (by norm_num)
      (su2_four_links_range_second he hM hl hu p)
      (su2_four_links_range_second he hM hl hu q)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

private theorem exponential :
    charge μ₃ expSpatial walkFam ≤ (192 * faceCost + 48 * lineCost) * Z₀^4 := by
  change (∑ i : WalkIdx, ∑ j : WalkIdx,
    covW (endpoint : ℝ) (walkFam i) (walkFam j) ^ 2) ≤ _
  have hsq : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ j : WalkIdx, covW (endpoint : ℝ) (walkFam (Sum.inl p)) (walkFam j) ^ 2 ≤
        faceCost * (∫ V, expSpatial V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro p
    rw [Fintype.sum_sum_type]
    have h0 : ∑ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
        covW (endpoint : ℝ) (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ' _ ↦ by
        have e : covW (endpoint : ℝ) (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) = 0 := by
          rw [covW_comm]
          exact covW_line_square (endpoint : ℝ) ℓ' p
        rw [e]
        norm_num
    rw [h0, add_zero]
    exact face_total p
  have hln : ∀ ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      ∑ j : WalkIdx, covW (endpoint : ℝ) (walkFam (Sum.inr ℓ)) (walkFam j) ^ 2 ≤
        lineCost * (∫ V, expSpatial V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro ℓ
    rw [Fintype.sum_sum_type]
    have h0 : ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
        covW (endpoint : ℝ) (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p' _ ↦ by
        have e : covW (endpoint : ℝ) (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) = 0 :=
          covW_line_square (endpoint : ℝ) ℓ p'
        rw [e]
        norm_num
    rw [h0, zero_add]
    exact parallel ℓ
  rw [Fintype.sum_sum_type]
  refine (add_le_add (Finset.sum_le_sum fun p _ ↦ hsq p)
    (Finset.sum_le_sum fun ℓ _ ↦ hln ℓ)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    card_plaquettes_side_four, card_lines_side_four]
  simp only [nsmul_eq_mul]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
-- Both comparisons are on nonnegative integrals, for the complete charge and its normalizer.
theorem polynomial :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.00451279 * (∫ V, spatial V ∂μ₃) ^ 4 := by
  let k := 192 * faceCost + 48 * lineCost
  have hx : 0.23527 ^ 8 * 1.0000002 ^ 8 * k ≤ 0.00451279 := by norm_num [k]
  have hd := charge_le μ₃ sp_ct.1 sp_ct.2 (fun V ↦ (compare_sp V).1.le)
    (fun V ↦ (compare_sp V).2.1) continuous_walkFam
  have hq : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      fun V ↦ (compare_sp V).2.2
  have hq0 : 0 ≤ Z₀ := integral_nonneg fun U ↦ (positive_exp U).le
  have hc : charge μ₃ expSpatial walkFam ≤ k * Z₀^4 := exponential
  have h₃ : 0 ≤ fundamental := by linarith [fundamental_window.1]
  have hs : 0 ≤ charge μ₃ spatial walkFam :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : 0 ≤ k := by norm_num [k]
  calc
    _ ≤ 0.23527 ^ 8 * charge μ₃ spatial walkFam :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ fundamental_window.2 _) hs
    _ ≤ 0.23527 ^ 8 * (1.0000002 ^ 4 * (k * (1.0000002 * ∫ V, spatial V ∂μ₃) ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine hd.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 4) hp
    _ = (0.23527 ^ 8 * 1.0000002 ^ 8 * k) * (∫ V, spatial V ∂μ₃) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

theorem four_walks : selected ≤ 0.00451279 := by
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos vacuum_pos 2)
    (pow_pos (show 0 < sliceTotal from common_probability.1) 4))
  rw [selected_price,walkBlock,sliceTotal,
    div_mul_cancel₀ _ (pow_ne_zero 2 common_probability.1.ne')]
  refine (mul_le_mul_of_nonneg_left polynomial (sq_nonneg vacuum)).trans ?_
  exact le_of_eq (by ring)

open Aperanton.WilsonHaarContraction4D.OffWalk (otherSquare)
open Aperanton.WilsonHaarContraction4D.PrivateBond (improved_exchange)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (restCharge split_price)
open Aperanton.WilsonHaarContraction4D.AllSlabs (surplus pay_diagonal surplus_nn)
open Aperanton.WilsonHaarContraction4D.TwoReturns (tailAmount directed_price)
open Aperanton.RaisedWilsonPairs4D (taylorTotal taylorTotal_error)
open private full_sq full_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

set_option maxHeartbeats 1800000 in
-- Rebalance both orders against the single improved four-walk square.
theorem signed_square :
    0.525 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.525 ≤
      1.525 * (vacuum ^ 2 * sliceTotal ^ 4) * (otherSquare - 0.0012450753) := by
  have h := joint_exact 0.525
  have hn : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  unfold unpaid at h
  rw [← selected_price] at h
  unfold surplus
  linarith only [h,hn,signed_full_credit,mul_le_mul_of_nonneg_left four_walks hn]

private lemma exchange :
    0.05991317 * (otherSquare - 0.0012450753) ≤
      0.07056 * (tailAmount - 0.00041118730) := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  have hv := Real.sq_sqrt (show 0 ≤ restCharge + 0.000440711458 by linarith)
  have hu := outside_high_paid
  rw [split_square,split_rest] at hu
  linarith only [PlanarDifference.remaining, hv, hu, diagonal_bound, improved_exchange,
    split_price, sq_nonneg (Real.sqrt (restCharge + 0.000440711458) - 0.03528),
    pay_diagonal,TwoReturns.split,directed_price]

set_option maxHeartbeats 1800000 in
-- The old four-walk allowance is replaced in full. Each deleted cell is accounted once.
theorem signed_return :
    0.05991317 * (0.525 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.525) ≤
      0.07056 * 1.525 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (tailAmount - 0.00041118730) := by
  refine (mul_le_mul_of_nonneg_left signed_square
    (by norm_num : (0 : ℝ) ≤ 0.05991317)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left exchange
    (by positivity : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4)]

theorem endpoint_of_paid_tail (h : tailAmount ≤ 0.00041118730) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hq := signed_return.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
  have hs := mul_nonneg (sq_nonneg vacuum) (loss_nonneg 0.525)
  have hr : (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) *
      sliceTotal ^ 2 ≤ 0 := by
    linarith only [hq,hs,surplus_nn,sq_nonneg (secondForm * sliceTotal / firstForm - firstForm)]
  have ha := sub_nonpos.mp (nonpos_of_mul_nonpos_left hr
    (pow_pos (show 0 < sliceTotal from common_probability.1) 2))
  have hh := (taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow,full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le


end
end Aperanton.WilsonHaarContraction4D.ParallelRows
