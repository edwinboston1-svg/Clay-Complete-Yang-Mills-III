/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheReversedStripAndSmallWeightsInTheOrderedWilsonRemainder4D
import Aperanton.TheThreeRemainingSeparatedTripleClassesOnTheSignedWilsonStrip4D

/-!
# Removing a full pair of seams at constant coefficient

A pair of seams is removed as a group. Every later reflection preserves the
remaining faces. This lower bound on the complete spatial integral is used
only on the upper range of labels. Both directed orders are included.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SpatialReserve
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (sqChar continuous_sqChar card_plaquettes_side_four)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero)
open Aperanton.BallotMomentsOfSU2
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.BondMoveDecimation4D (tempPlane)
open Aperanton.RaisedWilsonPairs4D (faceTwelve taylorTotal)
open private single_character_sum level_zero_pos level_zero plane_pos cInt from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private Pos Pos.integral Pos.mul Pos.self Pos.prod Pos.add Pos.const Pos.sum
  spin_pos face_pos Cut Cut.mk Cut.onWest Cut.turn Cut.turn_twice Cut.bridge Cut.turned_west
  Cut.inside_formula Cut.time Cut.axial Cut.glue Cut.glued_integral Cut.all_factors
  Cut.crossing_formula Cut.piece Cut.piece_ct Cut.bridgeWeight Cut.crossingEdge Cut.mirror Cut.back
  Cut.mirror_other Cut.back_other Cut.time_back from
  Aperanton.TheReflectedWilsonMeanAndTheJointPriceOfBothTransferRectangles4D
open private factor_cap from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "ℤ₄" => ZMod (2*2)
local notation "P" => Plaquette3D Λ
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "b₀" => tiltPoly 13 0 endpoint

private lemma remainder_pos (e : Link3D Λ) :
    Pos fun X Y ↦ JointTransfer.face (χ (Y e * (X e)⁻¹)) - b₀ := by
  let A := (Finset.univ : Finset (Fin 13)).erase 0
  have he (g : SU2Group) : JointTransfer.face (χ g) - b₀ =
      ∑ k ∈ A, tiltPoly 13 k endpoint * spinChar k g := by
    unfold JointTransfer.face
    rw [single_character_sum]
    exact sub_eq_of_eq_add (by
      have h := Finset.sum_erase_add _ (fun k : Fin 13 ↦ tiltPoly 13 k endpoint * spinChar k g)
        (Finset.mem_univ (0 : Fin 13))
      simpa only [A,Fin.val_zero,spinChar_zero,mul_one] using h.symm)
  simp_rw [he]
  exact Pos.sum A (fun k X Y ↦ tiltPoly 13 k endpoint * spinChar k (Y e * (X e)⁻¹))
    fun k _ ↦ Pos.mul (Pos.const (tiltPoly_nonneg _ _ (by norm_num [endpoint]))) (spin_pos _ _)

private def mass (A : Finset P) (U : Ω) := ∏ p ∈ A, JointTransfer.face (sqChar p U)

private lemma mass_ct (A : Finset P) : Continuous (mass A) := by
  unfold mass JointTransfer.face faceTwelve
  exact continuous_finsetProd _ fun p _ ↦ continuous_finsetSum _ fun _ _ ↦
    ((continuous_const.mul (continuous_sqChar p)).pow _).div_const _

private lemma invariant (A : Finset P) (g : Site3D Λ → SU2Group) (X : Ω) :
    mass A (gauge3D g X) = mass A X := by
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  unfold sqChar
  rw [plaquetteHolonomy3D_gauge3D,charPlaq_conj SU2Group su2FundRep]

private def beam (r : Cut) (p : P) := Cut.bridgeWeight r (fun _ _ ↦ 1) p

private lemma beam_pos (r : Cut) (p : P) : Pos (beam r p) := by
  change Pos fun X Y ↦ Cut.bridgeWeight r (fun _ _ ↦ 1) p X Y
  by_cases h : Cut.bridge r p
  · simpa only [Cut.bridgeWeight,ite_eq_left h,one_mul] using face_pos (Cut.crossingEdge r p)
  simpa only [Cut.bridgeWeight,ite_eq_right h] using Pos.const (show (0:ℝ) ≤ 1 by norm_num)

private lemma diff_pos (r : Cut) (A : Finset P) (h : ∀ p ∈ A, Cut.bridge r p) :
    Pos fun X Y ↦ (∏ p ∈ A, beam r p X Y) - b₀ ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero,sub_self]
    exact Pos.const le_rfl
  | insert p S hp ih =>
    have h₁ := h p (Finset.mem_insert_self _ _)
    have h₂ : Pos fun X Y ↦ beam r p X Y - b₀ := by
      simpa only [beam,Cut.bridgeWeight,ite_eq_left h₁,one_mul] using
        remainder_pos (Cut.crossingEdge r p)
    have hr := Pos.add (Pos.mul h₂ (Pos.prod S (beam r) (fun k _ ↦ beam_pos r k)))
      (Pos.mul (Pos.const level_zero_pos.le) (ih fun _ hk ↦ h _ (Finset.mem_insert_of_mem hk)))
    convert hr using 1
    funext X Y
    rw [Finset.prod_insert hp,Finset.card_insert_of_notMem hp,pow_succ]
    ring

private def retained (r : Cut) (A : Finset P) := A.filter fun p ↦ ¬ Cut.bridge r p

private lemma core (r : Cut) (A : Finset P)
    (hs : ∀ p ∈ A, Cut.turn r p ∈ A) (hb : ∀ p ∈ A, ¬ Cut.bridge r p) :
    Pos fun X Y ↦ mass A (Cut.glue r X Y) := by
  let f := fun X ↦ ∏ p ∈ A, Cut.piece r p X
  have hc : Continuous f := continuous_finsetProd _ (fun p _ ↦ Cut.piece_ct r p)
  have he : (fun X Y ↦ mass A (Cut.glue r X Y)) = fun X Y ↦ f X * f Y := by
    funext X Y
    have ht : (∏ p ∈ A, Cut.piece r (Cut.turn r p) Y) = f Y :=
      Finset.prod_nbij' (Cut.turn r) (Cut.turn r) hs hs
        (fun p _ ↦ Cut.turn_twice r p) (fun p _ ↦ Cut.turn_twice r p) (fun _ _ ↦ rfl)
    rw [← ht]
    unfold f mass
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simpa only [Cut.bridgeWeight,ite_eq_right (hb p hp),one_mul,mul_one] using
      Cut.all_factors r (fun _ _ ↦ 1) (by intros; rfl) p X Y
  rw [he]
  exact Pos.self hc

private lemma remove (r : Cut) (A : Finset P)
    (hs : ∀ p ∈ retained r A, Cut.turn r p ∈ retained r A)
    (hl : b₀ ^ (retained r A).card ≤ ∫ U, mass (retained r A) U ∂μ₃) :
    b₀ ^ A.card ≤ ∫ U, mass A U ∂μ₃ := by
  let B := retained r A
  let C := A.filter (Cut.bridge r)
  have h₁ : ∀ p ∈ C, Cut.bridge r p := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have h₂ : ∀ p ∈ B, ¬ Cut.bridge r p := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hc : C.card + B.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (Cut.bridge r)
  let D := fun X ↦ mass A X - b₀ ^ C.card * mass B X
  have hd : Continuous D := (mass_ct A).sub (continuous_const.mul (mass_ct B))
  have hg (g : Site3D Λ → SU2Group) (X : Ω) : D (gauge3D g X) = D X := by
    simp only [D,invariant]
  have he : (fun X Y ↦ D (Cut.glue r X Y)) =
      fun X Y ↦ ((∏ p ∈ C, beam r p X Y) - b₀ ^ C.card) * mass B (Cut.glue r X Y) := by
    funext X Y
    unfold D
    rw [sub_mul]
    congr 1
    have hf : mass A (Cut.glue r X Y) =
        mass C (Cut.glue r X Y) * mass B (Cut.glue r X Y) :=
      (Finset.prod_filter_mul_prod_filter_not A (Cut.bridge r) _).symm
    rw [hf]
    refine congrArg (· * mass B (Cut.glue r X Y)) (Finset.prod_congr rfl fun p hp ↦ ?_)
    simp only [beam,Cut.bridgeWeight,ite_eq_left (h₁ p hp),
      Cut.crossing_formula r p (h₁ p hp),one_mul]
  have hh : 0 ≤ ∫ X, D X ∂μ₃ := by
    rw [Cut.glued_integral r hd hg]
    have hpos : Pos (fun X Y ↦ D (Cut.glue r X Y)) := by
      rw [he]
      exact Pos.mul (diff_pos r C h₁) (core r B hs h₂)
    exact Pos.integral hpos
  unfold D at hh
  rw [integral_sub (cInt _ (mass_ct A)) ((cInt _ (mass_ct B)).const_mul _),
    integral_const_mul] at hh
  rw [← hc,pow_add]
  exact (mul_le_mul_of_nonneg_left hl (pow_nonneg level_zero_pos.le _)).trans (sub_nonneg.mp hh)

private def faces (l : List (Fin 3)) : Finset P :=
  Finset.univ.filter fun p ↦ p.2.1.1 ∉ l ∧ p.2.1.2 ∉ l

private lemma stays (l : List (Fin 3)) (r : Cut) (p : P) (hp : p ∈ faces l) :
    Cut.turn r p ∈ faces l :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩

private lemma axis (l : List (Fin 3)) (i : Fin 3)
    (h : b₀ ^ (faces (i :: l)).card ≤ ∫ U, mass (faces (i :: l)) U ∂μ₃) :
    b₀ ^ (faces l).card ≤ ∫ U, mass (faces l) U ∂μ₃ := by
  let r := Cut.mk i 0
  let s := Cut.mk i 1
  have he : retained s (retained r (faces l)) = faces (i :: l) := by
    ext p
    have h₀ : Cut.time r p.1 = p.1 i := sub_zero _
    have h₁ : Cut.time s p.1 = p.1 i - 1 := rfl
    have hx := (show ∀ a : ℤ₄, (a = 0 ∨ a = 2) ∨ a - 1 = 0 ∨ a - 1 = 2 by decide) (p.1 i)
    simp only [retained,faces,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_cons,
      Cut.bridge,h₀,h₁]
    have er : Cut.axial r p ↔ p.2.1.1 = i ∨ p.2.1.2 = i := Iff.rfl
    rw [er]
    tauto
  refine remove r (faces l) ?_ (remove s _ ?_ ?_)
  · intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨stays l r p hp,fun hb ↦ hn ⟨hb.1,?_⟩⟩
    have ha : Cut.axial r p := hb.1
    have ht : (Cut.turn r p).1 = Cut.back r p.1 := ite_eq_left ha
    have htime := hb.2
    rw [ht,Cut.time_back] at htime
    exact (show ∀ t : ℤ₄, -t = 0 ∨ -t = 2 → t = 0 ∨ t = 2 by decide) _ htime
  · rw [he]
    exact stays (i :: l) s
  rw [he]
  exact h

/-- The unshifted polynomial partition on the whole 192-face slice dominates
the product of the 192 isolated Haar masses. -/
theorem vacuum_le_slice : vacuum ≤ sliceTotal := by
  have he : faces [2,1,0] = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1 ((show ∀ t : Fin 3, t ∈ [2,1,0] by decide) _)
  have h₀ : b₀ ^ (faces [2,1,0]).card ≤ ∫ U, mass (faces [2,1,0]) U ∂μ₃ := by
    rw [he]
    simp [mass]
  have h := axis [] 0 (axis [0] 1 (axis [1,0] 2 h₀))
  rw [show faces [] = Finset.univ by simp [faces],
    Finset.card_univ,card_plaquettes_side_four,level_zero] at h
  exact h

open Aperanton.WilsonHaarContraction4D.ReturnedStrip
  (chargeOn charge_mono rectangle_charge trace_bound afterStrip heavy pending
    strip_subset square_exact long_pair short_contact)
open Aperanton.WilsonHaarContraction4D.Uneven
  (combinedRows compatible endpoint_of_band balance_exact)

theorem normalized_cap (X : Ω) : density X ≤ 2.66 ^ 192 / 1.124 ^ 192 := by
  have h : spatial X ≤ 2.66 ^ 192 := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun p : P ↦ faceTwelve (endpoint * sqChar p X))
      (g := fun _ ↦ (2.66 : ℝ)) (fun p _ ↦ (plane_pos (tempPlane 0)
        (plaquetteHolonomy3D X p)).le) (fun p _ ↦ factor_cap (plaquetteHolonomy3D X p))).trans ?_
    rw [Finset.prod_const,Finset.card_univ,card_plaquettes_side_four]
  have hv : 1.124^192 ≤ vacuum := by
    rw [vacuum,← level_zero]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [tiltPoly,endpoint,Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab,Nat.factorial]
  exact div_le_div₀ (by positivity) h (by positivity) (hv.trans vacuum_le_slice)

private theorem threshold :
    ∃ S : Finset Pattern, ∀ m, m ∈ S ↔ assignmentWeight m ≤ 0.23527 ^ 164 := by
  refine ⟨Finset.univ.filter (fun m ↦ assignmentWeight m ≤ 0.23527 ^ 164),fun m ↦ ?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

def small : Finset Pattern := Classical.choose threshold

private lemma lowWeight (m : Pattern) : m ∈ small ↔ assignmentWeight m ≤ 0.23527 ^ 164 :=
  Classical.choose_spec threshold m

theorem at_least_164 {m : Pattern} (h : 164 ≤ labelDegree m) : m ∈ small := by
  apply (lowWeight m).mpr
  simpa only [show (164:ℕ) - 192 = 0 by decide,pow_zero,mul_one] using repeat_cap 164 m h

set_option maxHeartbeats 3000000 in
-- No restriction on the first slot. The Bessel bound keeps its physical trace.
theorem all_columns : pairAmount Finset.univ small ≤ 0.00000002305 := by
  have h : pairAmount Finset.univ small ≤ (∑ m : Pattern, actualTrace m) *
      (0.23527 ^ 164 * (2.66 ^ 192 / 1.124 ^ 192)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ density_row m small normalized_cap
      (by positivity) (fun n hn ↦ (lowWeight n).mp hn)
  refine h.trans ((mul_le_mul_of_nonneg_right trace_bound (by positivity)).trans ?_)
  norm_num

private def cross (S T : Finset Pattern) := (S ×ˢ T) ∪ (T ×ˢ S)

private lemma cross_iff (A : Finset Pattern) (m n : Pattern) :
    (m,n) ∈ cross Finset.univ A ↔ n ∈ A ∨ m ∈ A := by
  simp only [cross,Finset.mem_union,Finset.mem_product,Finset.mem_univ,true_and,and_true]

def outerRows := cross Finset.univ small

private lemma outer (m n : Pattern) :
    (m,n) ∈ outerRows ↔ n ∈ small ∨ m ∈ small :=
  cross_iff small m n

set_option maxHeartbeats 1800000 in
-- The union counts the small square only once.
theorem both_orders : chargeOn outerRows ≤ 0.0000000461 := by
  have hs : pairAmount small Finset.univ = pairAmount Finset.univ small := by
    unfold pairAmount
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ actualCell_comm _ _
  have he : chargeOn outerRows +
      chargeOn ((Finset.univ ×ˢ small) ∩ (small ×ˢ Finset.univ)) =
      chargeOn (Finset.univ ×ˢ small) + chargeOn (small ×ˢ Finset.univ) :=
    Finset.sum_union_inter (s₁ := Finset.univ ×ˢ small) (s₂ := small ×ˢ Finset.univ)
      (f := fun p ↦ actualCell p.1 p.2)
  rw [rectangle_charge,rectangle_charge,hs] at he
  have h₀ := ReturnedStrip.charge_nonneg ((Finset.univ ×ˢ small) ∩ (small ×ˢ Finset.univ))
  linarith only [he,h₀,all_columns]

/-- Restrict both slots of the genuine remainder at the physical weight cut. -/
def live := afterStrip combinedRows \ outerRows

def long := heavy \ small

def near := live \ (long ×ˢ long)

theorem bounded {m n : Pattern} (h : (m, n) ∈ live) :
    labelDegree m < 164 ∧ labelDegree n < 164 := by
  have h₀ := (Finset.mem_sdiff.mp h).2
  exact ⟨lt_of_not_ge (fun hm ↦ h₀ ((outer m n).mpr (Or.inr (at_least_164 hm)))),
    lt_of_not_ge (fun hn ↦ h₀ ((outer m n).mpr (Or.inl (at_least_164 hn))))⟩

set_option maxHeartbeats 1800000 in
-- Every other entry has a short leg.
theorem near_contact {m n : Pattern} (h : (m, n) ∈ near) :
    (labelDegree m = 6 ∨ labelDegree m = 8) ∨
      (labelDegree n = 6 ∨ labelDegree n = 8) := by
  obtain ⟨hl,hb⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hp,ho⟩ := Finset.mem_sdiff.mp hl
  apply short_contact
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,fun he ↦ ?_⟩
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp he
  exact hb (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,fun he ↦ ho
    ((outer m n).mpr (Or.inr he))⟩,Finset.mem_sdiff.mpr ⟨hn,fun he ↦ ho
    ((outer m n).mpr (Or.inl he))⟩⟩)

set_option maxHeartbeats 3200000 in
-- Keep both the original projected cell and all the weights.
/-- The full long square, its diagonal included, survives alongside every
short contact. Only the intersection with the residual uses the tail bound. -/
theorem tail_ledger :
    chargeOn (afterStrip combinedRows) = chargeOn (afterStrip combinedRows ∩ outerRows) +
      (chargeOn near + pairAmount long long) := by
  have hi := strip_subset compatible.1 compatible.2
  have he : chargeOn (live ∩ (long ×ˢ long)) = chargeOn (long ×ˢ long) := by
    unfold chargeOn
    apply Finset.sum_subset Finset.inter_subset_right
    rintro ⟨m,n⟩ hp hx
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hma⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hb,hnb⟩ := Finset.mem_sdiff.mp hn
    by_contra hc
    refine hx (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨long_pair ha hb hc,fun h ↦ (Finset.mem_sdiff.mp (hi h)).2
        (Finset.mem_product.mpr ⟨ha,hb⟩)⟩,?_⟩,hp⟩)
    intro h
    exact ((outer m n).mp h).elim hnb hma
  have h₁ : chargeOn (live ∩ (long ×ˢ long)) + chargeOn near = chargeOn live :=
    Finset.sum_inter_add_sum_sdiff _ _ _
  have h₂ : chargeOn (afterStrip combinedRows ∩ outerRows) + chargeOn live =
      chargeOn (afterStrip combinedRows) := Finset.sum_inter_add_sum_sdiff _ _ _
  rw [he,rectangle_charge] at h₁
  rw [← h₂,← h₁,add_comm (pairAmount long long)]

theorem endpoint_of_inner
    (h : chargeOn near + pairAmount long long ≤ 0.0003457739) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply Uneven.endpoint_of_band
  rw [tail_ledger]
  exact (add_le_add ((charge_mono Finset.inter_subset_right).trans both_orders) h).trans
    (by norm_num)

end
end Aperanton.WilsonHaarContraction4D.SpatialReserve
