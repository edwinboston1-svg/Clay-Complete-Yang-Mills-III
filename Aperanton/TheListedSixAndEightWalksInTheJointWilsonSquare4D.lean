import Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
import Aperanton.SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D

/-!
# The actual six- and eight-step diagonal of the two ordered Wilson sums

A walk may have multiple presentations in the source lists. The price
uses the lengths of those lists as upper bounds. Deletion uses a finset
of actual assignments, one diagonal entry per assignment. No converse
about the lists is used. Every unlisted or off-diagonal entry stays in
the remainder unless a previous projection theorem makes it zero.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK spec_of_mem_descsK length_descsK
  spec_of_mem_filter)
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites
  sum_toFinset_le_length_mul)
open Aperanton.ChoiceWithASectorOfRankOne4D (prod_eq_pow_length_of_nodup
  walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.SliceRulesAtTheSecondWindow4D (su2_integral_walk_sq_le_second)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.SixEightExchange (reduced retained_exact)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private oneSpin scalar_eigen feature_price cell_price cInt sp_ct expSpatial
  compare_sp fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "J" => descChoice 11

def readWalk (d : Desc) (X : Ω) := charPlaq SU2Group su2FundRep (walkVal (walkD d) X)

private lemma read_ct (d : Desc) : Continuous (readWalk d) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal _)

private lemma dim_prod {d : Desc} (h : goodD d = true) (f : Fin 13 → ℝ) (hf : f 0 = 1) :
    (∏ e, f (J d e)) = f 1 ^ (walkD d).length := by
  have a := prod_eq_pow_length_of_nodup (nodup_links_walkD h)
    (fun e ↦ f (J d e)) (f 1)
    (fun e he ↦ congrArg f (Fin.ext (walkChoice_val_of_mem (N := 11) he)))
    (fun e he ↦ (congrArg f (Fin.ext (walkChoice_val_of_not_mem (N := 11) he))).trans hf)
  rwa [List.length_map] at a

theorem walk_degree {d : Desc} (h : goodD d = true) :
    labelDegree (J d) = d.mvs.length := by
  let L := (walkD d).map Prod.fst
  have he (e : Link3D Λ) : (J d e : ℕ) = if e ∈ L.toFinset then 1 else 0 := by
    simp only [List.mem_toFinset]
    split
    · exact walkChoice_val_of_mem (N := 11) (g := walkD d) (by assumption)
    · exact walkChoice_val_of_not_mem (N := 11) (g := walkD d) (by assumption)
  have hl : L.Nodup := nodup_links_walkD h
  unfold labelDegree
  simp only [he, ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,List.toFinset_card_of_nodup hl,smul_eq_mul,mul_one]
  unfold L
  rw [List.length_map,length_walkD]

theorem walk_weight {d : Desc} (h : goodD d = true) :
    assignmentWeight (J d) = fundamental ^ d.mvs.length := by
  rw [assignmentWeight,dim_prod h eigen scalar_eigen,eigen_one_poly,length_walkD]

set_option maxHeartbeats 1800000 in
-- Use the full closed-walk projection and cancel all fundamental dimension factors.
/-- Each site projection is done before multiplying the two feature readings. -/
theorem walk_projected {d : Desc} (h : goodD d = true) (hs : ((walkD d).map stepSrc).Nodup)
    (X Y : Ω) : physicalBlock (J d) X Y = readWalk d X * readWalk d Y := by
  have hd := dim_prod h (fun i ↦ (i:ℝ)+1) (by norm_num)
  have hs₁ := sector_closed_walk (walkD_ne_nil h) (chained_walkD h) hs
    (nodup_links_walkD h) (fun e ↦ (J d e : ℕ))
    (fun _ he ↦ walkChoice_val_of_mem he) (fun _ he ↦ walkChoice_val_of_not_mem he) Y X
  have he (τ : Site3D Λ → SU2Group) :
      blockKernel (J d) (gauge3D τ X) Y =
        (2:ℝ)^(walkD d).length * ∏ e, spinChar (J d e) (linkArg τ Y X e) := by
    unfold blockKernel oneSpin
    rw [Finset.prod_mul_distrib,hd]
    norm_num [linkArg,gauge3D]
  unfold physicalBlock
  simp_rw [he]
  rw [integral_const_mul, hs₁, mul_div_cancel₀ _ (by positivity : (2:ℝ)^(walkD d).length ≠ 0)]
  exact mul_comm _ _

theorem walk_cell {d e : Desc} (hd : goodD d = true) (he : goodD e = true)
    (hs : ((walkD d).map stepSrc).Nodup) (ht : ((walkD e).map stepSrc).Nodup) :
    actualCell (J d) (J e) =
      fundamental ^ d.mvs.length * fundamental ^ e.mvs.length *
        (∫ X, source (readWalk d) X * readWalk e X ∂μ₃)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  have ep {a : Desc} (h : goodD a = true) (ha : ((walkD a).map stepSrc).Nodup) :
      physicalBlock (J a) = fun X Y ↦ readWalk a X * readWalk a Y :=
    funext fun X ↦ funext fun Y ↦ walk_projected h ha X Y
  rw [← cell_price, ep hd hs, ep he ht, walk_weight hd, walk_weight he,
    feature_price (read_ct d) (read_ct e)]
  ring

def secondPrice (k : ℕ) : ℝ := 1.0000002^2 * (1 + 3 * (3345 / 10000)^k)

set_option maxHeartbeats 2100000 in
-- Transfer the walk second moment with the two polynomial normalization factors.
/-- Use the exponential second moment with one comparison for the
numerator and one for the total of the slice. -/
theorem walk_variance {d : Desc} (hd : goodD d = true) :
    0 ≤ sliceVariance (readWalk d) ∧ sliceVariance (readWalk d) ≤ secondPrice d.fr.length := by
  have hf := read_ct d
  constructor
  · rw [← fluctuation_cost hf]
    exact integral_nonneg fun X ↦ mul_self_nonneg _
  have h := su2_integral_walk_sq_le_second (M := Λ) (fun _ ↦ by decide)
    (β := endpoint) (by norm_num [endpoint]) (by norm_num [endpoint])
    (mutuallyFree_freeD hd) (g := walkD d) ((nodup_links_walkD hd).filter _)
    (fun _ he ↦ freeD_subset he) (Φ := fun _ ↦ 1) continuous_const
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  simp only [one_mul,mul_one,card_freeD hd] at h
  let b : ℝ := 1 + 3 * (3345/10000 : ℝ)^d.fr.length
  change (∫ V, readWalk d V ^ 2 * expSpatial V ∂μ₃) ≤ b * ∫ V, expSpatial V ∂μ₃ at h
  have hb : 0 ≤ b := by unfold b; positivity
  have h₁ : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * sliceTotal := by
    unfold sliceTotal
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) (cInt _ (continuous_const.mul sp_ct.1))
      fun X ↦ (compare_sp X).2.2
  have h₂ : (∫ V, spatial V * readWalk d V ^ 2 ∂μ₃) ≤ secondPrice d.fr.length * sliceTotal := by
    calc
      _ ≤ ∫ V, 1.0000002 * (readWalk d V ^ 2 * expSpatial V) ∂μ₃ := by
        refine integral_mono (cInt _ (sp_ct.1.mul (hf.pow 2)))
          (cInt _ (continuous_const.mul ((hf.pow 2).mul sp_ct.2))) fun X ↦ ?_
        rw [mul_left_comm (1.0000002:ℝ), mul_comm (spatial X)]
        exact mul_le_mul_of_nonneg_left (compare_sp X).2.1 (sq_nonneg _)
      _ ≤ 1.0000002 * (b * (1.0000002 * sliceTotal)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h₁ hb)) (by norm_num)
      _ = _ := by unfold b secondPrice; ring
  unfold sliceVariance
  refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
  simp only [density,div_mul_eq_mul_div,integral_div]
  exact (div_le_iff₀ common_probability.1).mpr h₂

def price (n f : ℕ) : ℝ := (0.23527 ^ n * secondPrice f)^2

theorem single {d : Desc} (hd : goodD d = true) (hs : ((walkD d).map stepSrc).Nodup) :
    actualCell (J d) (J d) ≤ price d.mvs.length d.fr.length := by
  have h₁ := walk_variance hd
  have h₂ := signed_spatial_cauchy (read_ct d) (read_ct d)
  rw [walk_cell hd hd hs hs,price,mul_pow,← sq (fundamental^_)]
  have hw := pow_le_pow_left₀ (by linarith only [fundamental_window.1]) fundamental_window.2
    d.mvs.length
  refine mul_le_mul (pow_le_pow_left₀
    (pow_nonneg (by linarith only [fundamental_window.1]) _) hw 2) ?_ (sq_nonneg _) (by positivity)
  rw [sq (secondPrice _)]
  exact h₂.trans (mul_self_le_mul_self h₁.1 h₁.2)

def keys (l : List Desc) : Finset Pattern := (l.map (descChoice 11)).toFinset

open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_const_mul_left cenForm_comm)

set_option maxHeartbeats 1600000 in
-- Compare a second witness for one finset key with a second weighted summand.
/-- Duplicating a descriptor leaves the assignment sum unchanged.
Two copies of its coefficient inside the kernel instead give four times
the diagonal cell in the original centered form. -/
theorem duplicate_witness (d : Desc) (h : goodD d = true) :
    pairAmount (keys [d,d]) (keys [d,d]) = actualCell (J d) (J d) ∧
    (∑ m ∈ keys [d,d], assignmentWeight m)^2 = assignmentWeight (J d)^2 ∧
    assignmentWeight (J d)^2 < (assignmentWeight (J d) + assignmentWeight (J d))^2 ∧
    (let double := fun X Y ↦
        (assignmentWeight (J d) + assignmentWeight (J d)) * physicalBlock (J d) X Y
     cenForm μ₃ spatial double double = 4 * (sliceTotal ^ 4 * actualCell (J d) (J d))) := by
  have hw : 0 < assignmentWeight (J d) := by
    rw [walk_weight h]
    exact pow_pos (by linarith only [fundamental_window.1]) _
  refine ⟨by simp [pairAmount,keys],by simp [keys],?_,?_⟩
  · nlinarith only [sq_pos_of_pos hw]
  · dsimp only
    rw [cenForm_const_mul_left, cenForm_comm, cenForm_const_mul_left, ← cell_price]
    ring

private def valid (d : Desc) (n f : ℕ) : Prop :=
  goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧ d.mvs.length = n ∧ d.fr.length = f

private lemma bill (l : List Desc) (n f : ℕ) (h : ∀ d ∈ l, valid d n f) :
    (∑ m ∈ keys l, actualCell m m) ≤ l.length * price n f := by
  have hr : 0 ≤ price n f := sq_nonneg _
  have hx := sum_toFinset_le_length_mul (l.map (descChoice 11))
    (f := fun m ↦ actualCell m m) hr (fun m hm ↦ by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hv,hs,hn,hf⟩ := h d hd
      rw [← hn,← hf]
      exact single hv hs)
  rwa [List.length_map] at hx

private def sixAt (f : ℕ) := descsH.filter fun d ↦ d.fr.length == f
private def eightAt (f : ℕ) := descsO.filter fun d ↦ d.fr.length == f

private lemma six_valid (f : ℕ) : ∀ d ∈ sixAt f, valid d 6 f := by
  intro d hd
  obtain ⟨h,hf⟩ := List.mem_filter.mp hd
  have hg := List.all_eq_true.mp descsH_good d h
  have ha := List.all_eq_true.mp descsH_shape d h
  rw [Bool.and_eq_true] at ha
  exact ⟨hg,nodup_sites_walkD hg (List.all_eq_true.mp descsH_sites d h),
    beq_iff_eq.mp ha.1,beq_iff_eq.mp hf⟩

def listedCycles : Finset Pattern :=
  keys (sixAt 2) ∪ keys (sixAt 3) ∪ keys (sixAt 4) ∪
    keys (eightAt 3) ∪ keys (eightAt 4 ++ descsK) ∪ keys (eightAt 5)

private lemma union_cost (S T : Finset Pattern) :
    ∑ m ∈ S ∪ T, actualCell m m ≤
    (∑ m ∈ S, actualCell m m) + ∑ m ∈ T, actualCell m m := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun m ↦ actualCell m m)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (s := S ∩ T)
    (fun m _ ↦ actualCell_nonneg m m))).trans_eq h

set_option maxHeartbeats 2100000 in
-- Collect the free-link strata of both descriptor lists by exact rational arithmetic.
theorem diagonal_bound :
    (∑ m ∈ listedCycles, actualCell m m) ≤ 0.000107749509 := by
  have a := bill _ _ _ (six_valid 2)
  have b := bill _ _ _ (six_valid 3)
  have c := bill _ _ _ (six_valid 4)
  have d := bill (eightAt 3) 8 3 fun _ h ↦ spec_of_mem_filter h
  have e := bill (eightAt 4 ++ descsK) 8 4 fun _ h ↦ by
    rcases List.mem_append.mp h with h|h
    · exact spec_of_mem_filter h
    · exact spec_of_mem_descsK h
  have f := bill (eightAt 5) 8 5 fun _ h ↦ spec_of_mem_filter h
  unfold listedCycles
  refine le_trans ((union_cost _ _).trans (add_le_add
    ((union_cost _ _).trans (add_le_add
      ((union_cost _ _).trans (add_le_add
        ((union_cost _ _).trans (add_le_add
          ((union_cost _ _).trans (add_le_add a b)) c)) d)) e)) f)) ?_
  rw [List.length_append]
  unfold sixAt eightAt
  rw [count_descsH_two,count_descsH_three,count_descsH_four,count_descsO_three,
    count_descsO_four,length_descsK,count_descsO_five]
  norm_num [price,secondPrice]

private lemma in_band {d : Desc} (h : goodD d = true)
    (hd : d.mvs.length = 6 ∨ d.mvs.length = 8) : J d ∈ middleList 194 := by
  simp only [middleList, Finset.mem_filter, Finset.mem_univ, walk_degree h, true_and]
  rcases hd with h|h <;> rw [h] <;> decide

private lemma keys_six (f : ℕ) : keys (sixAt f) ⊆ middleList 194 := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,_,hn,_⟩ := six_valid f _ hd
  exact in_band hg (Or.inl hn)

private lemma keys_eight (f : ℕ) : keys (eightAt f) ⊆ middleList 194 := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,_,hn,_⟩ := spec_of_mem_filter (f := f) hd
  exact in_band hg (Or.inr hn)

theorem listed_band : listedCycles ⊆ middleList 194 := by
  have h4 : keys (eightAt 4 ++ descsK) ⊆ middleList 194 := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    rcases List.mem_append.mp hd with hd|hd
    · obtain ⟨hg,_,hn,_⟩ := spec_of_mem_filter (f := 4) hd
      exact in_band hg (Or.inr hn)
    · obtain ⟨hg,_,hn,_⟩ := spec_of_mem_descsK hd
      exact in_band hg (Or.inr hn)
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.union_subset (keys_six 2) (keys_six 3)) (keys_six 4))
    (keys_eight 3)) h4) (keys_eight 5)

/-- Both orders outside the deleted diagonal, with only proved zeros suppressed. -/
def restPairs := reduced ((middleList 194 ×ˢ middleList 194) \ listedCycles.diag)

def restPrice : ℝ := ∑ p ∈ restPairs, actualCell p.1 p.2

private lemma diag_inside {S T : Finset Pattern} (hs : S ⊆ T) : S.diag ⊆ T ×ˢ T := by
  intro p h
  have ht := Finset.mem_diag.mp h
  have ha : p.1 ∈ T := hs ht.1
  have hb : p.2 ∈ T := (congrArg (fun x ↦ x ∈ T) ht.2).mp ha
  exact (Finset.mem_product (p := p) (s := T) (t := T)).mpr ⟨ha,hb⟩

private lemma diag_sum {S T : Finset Pattern} (hs : S ⊆ T) :
    (∑ p ∈ reduced (T ×ˢ T), actualCell p.1 p.2) =
      (∑ m ∈ S, actualCell m m) + ∑ p ∈ reduced ((T ×ˢ T) \ S.diag), actualCell p.1 p.2 := by
  have he := Finset.sum_sdiff (diag_inside hs) (f := fun p ↦ actualCell p.1 p.2)
  rw [Finset.sum_diag] at he
  exact (retained_exact (T ×ˢ T)).symm.trans
    (he.symm.trans ((add_comm _ _).trans
      (congrArg (fun x ↦ (∑ m ∈ S, actualCell m m) + x)
        (retained_exact ((T ×ˢ T) \ S.diag)))))

theorem split_square :
    bandPrice = (∑ m ∈ listedCycles, actualCell m m) + restPrice :=
  diag_sum (S := listedCycles) (T := middleList 194) listed_band

set_option maxHeartbeats 2000000 in
-- The two signed squares and the unused four-period credit remain on the left.
theorem joint_after_diagonal :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (restPrice - 0.000743157569) := by
  refine joint_after_tail.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [split_square]
  linarith only [diagonal_bound]

open Aperanton.RaisedWilsonPairs4D (taylorTotal_error)
open private full_sq full_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

set_option maxHeartbeats 2000000 in
-- This sufficient condition can use a positive lower estimate of any of the three credits.
theorem endpoint_with_credits
    (h : 1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (restPrice - 0.000743157569) ≤
       0.401 * ((secondForm * sliceTotal / firstForm - firstForm) ^ 2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hr : (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) *
      sliceTotal ^ 2 ≤ 0 := by linarith only [joint_after_diagonal,h]
  have ha := sub_nonpos.mp (nonpos_of_mul_nonpos_left hr
    (pow_pos (show 0 < sliceTotal from common_probability.1) 2))
  have hh := (taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow,full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

theorem endpoint_of_remainder (h : restPrice ≤ 0.000743157569) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_band
  rw [split_square]
  linarith only [diagonal_bound,h]

end
end Aperanton.WilsonHaarContraction4D.JointDiagonal
