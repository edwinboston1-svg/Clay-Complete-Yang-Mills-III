/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSixMixedTermsInTheMeanSquaredStapleOfTheFourSiteWilsonSlice4D

/-!
# Two restorations require protection of both full boundaries

One signed price works with separate prediction sets, including when
the skew path reads the hinge. A different price uses both restored
faces, under a stronger separation condition. The minimum is taken
only when both choices are justified for the same physical entry.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.HingePrediction
open Aperanton.WilsonHaarContraction4D.EndpointCycles (completion)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.TwoReturns
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.SeparatedDifference (response)
open Aperanton.WilsonHaarContraction4D.OffWalk (square_all square_three)
open Aperanton.WilsonHaarContraction4D.HingeEnergy (cap walk_price)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D MutuallyFree)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (continuous_sideMember)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList)
open Aperanton.RunsOfAWalk4D (Apart)
open private plane_ct plane_pos feature_price cell_price fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private read_ct sixAt six_valid valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private replace_mean swap from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private transport transport_read from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private fixed_transport held_mean before last_link response_ct from
  Aperanton.TwoSeparatedFourthLinksOnTheOverlappingSixStepWilsonRows4D
open private ct_remainder from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "J" => descChoice 11

open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.PlanarDifference (adjusted surrogate energy)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)
open private adj_ct proj proj_ct from
  Aperanton.PairedSubtractionAcrossBothTriplesOfThePlanarWilsonRectangle4D
open private add_back integral_add_back from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private read_linear from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D

local notation "P" => Plaquette3D Λ
local notation "av" => condList SU2Group endpointPlane
local notation "triple" => (fun (p : P) (i : Fin 4) ↦ someLinks p (othersOf i))
def boundary (p : P) := someLinks p [0,1,2,3]

private lemma on_triple {p : P} {f : Ω → ℝ} (h : held (boundary p) f) (i : Fin 4) :
    held (triple p i) f := by
  intro e he
  obtain ⟨k,_,hk⟩ := mem_someLinks.mp he
  exact h e (mem_someLinks.mpr ⟨k,(show ∀ l : Fin 4, l ∈ [0,1,2,3] by decide) k,hk⟩)

set_option maxHeartbeats 1600000 in
-- Keep both restored means and both conditional integrations in one identity.
theorem paired (p q : P) (i j : Fin 4)
    (hg : Continuous (completion p i (transport q j)))
    (hs : shorter p i (transport q j) = sqChar q) {f : Ω → ℝ} (hf : Continuous f)
    (hp : held (boundary p) f) (hq : held (boundary q) f) :
    cov f (surrogate p q i j) = cov f (completion p i (transport q j)) := by
  unfold cov
  have ha := adj_ct p q i j hg
  have hb := ct_remainder p i (y := transport q j) (continuous_sideMember q j).inv hg
  have hd := continuous_condList SU2Group plane_ct plane_pos (triple q j) hb
  have he := continuous_condList SU2Group plane_ct plane_pos (triple p i) (continuous_sqChar p)
  have h₁ := covariance_difference p i (y := transport q j) (continuous_sideMember q j).inv hg hf
    (on_triple hp i)
  rw [hs,replace_mean _ hb hf (on_triple hq j)] at h₁
  have h₂ := replace_mean _ (continuous_sqChar p) hf (on_triple hp i)
  have h₃ : (∫ X, source f X * proj p X ∂μ₃) = ∫ X, source f X * sqChar p X ∂μ₃ :=
    (replace_mean (boundary p) (continuous_sqChar p) hf hp).symm
  have h₄ : (∫ X, source f X * proj q X ∂μ₃) = ∫ X, source f X * sqChar q X ∂μ₃ :=
    (replace_mean (boundary q) (continuous_sqChar q) hf hq).symm
  have hadd : Continuous (add_back (adjusted p q i j) (proj p)) :=
    ha.add (continuous_const.mul (proj_ct p))
  rw [surrogate,integral_add_back hadd (proj_ct q) hf,integral_add_back ha (proj_ct p) hf]
  have h₅ : (∫ X, source f X * adjusted p q i j X ∂μ₃) =
      (∫ X, source f X * av (triple q j) (remainder p i (transport q j)) X ∂μ₃) -
      0.2 * ∫ X, source f X * av (triple p i) (sqChar p) X ∂μ₃ :=
    read_linear hf hd he
  rw [h₅,h₃,h₄,h₂]
  rw [sub_add_cancel, ← h₁, sub_add_cancel]

structure Protected (d : Desc) (a : Pack) (A : Finset E) : Prop where
  first : Free d A
  far : ∀ e ∈ triple a.q a.j, FarFromSome a.p (othersOf a.i) e
  left : Apart A.toList (boundary a.p)
  right : Apart A.toList (boundary a.q)
  hp : held (boundary a.p) (readWalk d)
  hq : held (boundary a.q) (readWalk d)
  longer : held A.toList (observable a)

theorem full_price {d : Desc} {a : Pack} {A : Finset E}
    (hg : goodD d = true) (h : Protected d a A) :
    |cov (readWalk d) (observable a)| ≤ Real.sqrt (cap A.card * 0.02433) := by
  obtain ⟨hc,hs,_⟩ := realize a
  have hv := energy a.p a.q a.i a.j a.hinge h.far (fixed_transport a) hc
  have ht : Continuous (surrogate a.p a.q a.i a.j) :=
    ((adj_ct a.p a.q a.i a.j hc).add (continuous_const.mul (proj_ct a.p))).add
      (continuous_const.mul (proj_ct a.q))
  have hf := read_ct d
  have hm := ct hf A.toList
  rw [change_left hf hc h.longer]
  unfold observable
  rw [← paired a.p a.q a.i a.j hc hs hm (held_mean h.left h.hp) (held_mean h.right h.hq)]
  exact cs hm ht (walk_price (walkD d) (nodup_links_walkD hg) A
    h.first.lo h.first.hi h.first.sep h.first.seen) hv

def cost (i j : ℕ) (hit : Bool) :=
  Real.sqrt (cap i * 0.04222) + 0.2 * Real.sqrt (cap j * faceCap hit)

theorem simultaneous_cost {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hg : goodD d = true) (h : Choice d a hit A B) :
    |cov (readWalk d) (observable a)| ≤ cost A.card B.card hit := by
  have he {L : Finset E} (hf : Free d L) :
      sliceVariance (pred L.toList (readWalk d)) ≤ cap L.card :=
    HingeEnergy.walk_price (walkD d) (nodup_links_walkD hg) L hf.lo hf.hi hf.sep hf.seen
  have hf := read_ct d
  have ht := signed_identity a hf h.left h.heldLeft h.longer h.shorter
  have hu := simultaneous hf (continuous_sqChar a.q) h.right h.restore h.heldRight
  rw [hu] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  refine (abs_add_le _ _).trans (add_le_add
    (cs (ct hf _) (response_ct a) (he h.first) (residual_price a)) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.2)]
  exact mul_le_mul_of_nonneg_left
    (cs (ct hf _) (ct (continuous_sqChar a.q) _) (he h.second) (restored a hit))
    (by norm_num)


theorem bill {d : Desc} {a : Pack} {x : ℝ}
    (hd : d ∈ sixAt 3) (h : |cov (readWalk d) (observable a)| ≤ x) :
    let u := 0.23527 ^ 12 * x ^ 2
    actualCell (J d) (TwoReturns.index a) ≤ u ∧
      actualCell (TwoReturns.index a) (J d) ≤ u := by
  have hc := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hc
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 12
  dsimp only
  rw [actualCell_comm (TwoReturns.index a),DualPrediction.exact_cell hd a]
  exact ⟨mul_le_mul hw hc (sq_nonneg _) (by positivity),
    mul_le_mul hw hc (sq_nonneg _) (by positivity)⟩


theorem either_direction {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hd : d ∈ sixAt 3) (h : Choice d a hit A B) :
    let u := 0.23527 ^ 12 * cost A.card B.card hit ^ 2
    actualCell (J d) (TwoReturns.index a) ≤ u ∧
      actualCell (TwoReturns.index a) (J d) ≤ u :=
  bill hd (simultaneous_cost (six_valid 3 d hd).1 h)

theorem both_available {d : Desc} {a : Pack} {A B T : Finset E}
    (hd : d ∈ sixAt 3) (h : Choice d a false A B) (ht : Protected d a T) :
    actualCell (J d) (TwoReturns.index a) ≤
      0.23527 ^ 12 * min (cost A.card B.card false) (Real.sqrt (cap T.card * 0.02433)) ^ 2 :=
  (bill hd (le_min (simultaneous_cost (six_valid 3 d hd).1 h)
    (full_price (six_valid 3 d hd).1 ht))).1


open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.HingeRows (hinge forwardSet reverseSet directed no_duplicate)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)

/-- The second direction occurs exactly on a hinge read. -/
def multiplicity (p : Pattern × Pattern) : ℝ :=
  if hinge p.2 ∈ support p.1 then 2 else 1

theorem directed_sum : chargeOn directed =
    ∑ p ∈ forwardSet, multiplicity p * actualCell p.1 p.2 := by
  rw [directed,chargeOn,Finset.sum_union no_duplicate,reverseSet,
    Finset.sum_image Prod.swap_injective.injOn,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change actualCell p.1 p.2 +
    (if hinge p.2 ∈ support p.1 then actualCell p.2 p.1 else 0) = _
  rw [actualCell_comm p.2,multiplicity]
  split <;> ring

/-- Two different choices of the first face yield one upper bound on one
assignment. The two directions in the charge use the same weight. -/
theorem cheaper_direction {d : Desc} {a : Pack} {hit : Bool} {A B A' B' : Finset E}
    (hd : d ∈ sixAt 3) (h : Choice d a hit A B)
    (hr : ∀ b : Pack, b.p = a.q → b.q = a.p → b.i = a.j → b.j = a.i →
      b.l = Aperanton.PairsOfTwoPlanes4D.across a.i → Choice d b hit A' B') :
    actualCell (J d) (TwoReturns.index a) ≤
      0.23527 ^ 12 * min (cost A.card B.card hit) (cost A'.card B'.card hit) ^ 2 := by
  obtain ⟨b,hp,hq,hi,hj,hl,_,he⟩ := HingeEnergy.flip a
  have h₂ := simultaneous_cost (six_valid 3 d hd).1 (hr b hp hq hi hj hl)
  rw [he] at h₂
  exact (bill hd (le_min (simultaneous_cost (six_valid 3 d hd).1 h) h₂)).1

end
end Aperanton.WilsonHaarContraction4D.HingePrediction
