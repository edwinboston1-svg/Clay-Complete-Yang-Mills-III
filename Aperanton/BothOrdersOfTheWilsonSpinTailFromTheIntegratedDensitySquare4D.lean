/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreeOrderedSetsOfFreshLinksInTheSquareOfThePolynomialWilsonDensity4D

/-!
# Summing the density cost against the entire physical diagonal

The source includes the actual mean of the first physical column. Its
squared integral is charged to two copies of the physical diagonal.
Only the outer tail is paid this way. Both shorter orders and the full
remaining square still occur in the endpoint test.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ThreeSheets
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.JointTransfer (repeat_cap)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip
  (chargeOn charge_mono charge_nonneg rectangle_charge diagonal_bound_at)
open private den_ct from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open private cInt cont_pair_on density_nn physical_ct fluctuation_cost
  assignmentWeight_nn physical_col read_eq mixed_row_ct projected_source_ct
  read_sum fluctuation cont_square_average from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "D" => ((1.63 * 1.365 : ℝ)^96 / 1.124^192)

private def average (m : Pattern) : ℝ :=
  ∫ X, density X * physicalBlock m X X ∂μ₃

private lemma diag_ct (m : Pattern) : Continuous (fun X ↦ physicalBlock m X X) :=
  cont_pair_on (physicalBlock m) (physical_ct m)
    (fun X : Ω ↦ X) (fun X ↦ X) continuous_id continuous_id

set_option maxHeartbeats 1600000 in
-- Use the full finite sum of weighted diagonal integrals.
private lemma average_sum : ∑ m, assignmentWeight m * average m ≤ D := by
  have hc (m : Pattern) :
      Integrable (fun X ↦ assignmentWeight m * (density X * physicalBlock m X X)) μ₃ :=
    (cInt μ₃ (den_ct.mul (diag_ct m))).const_mul _
  unfold average
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun m _ ↦ hc m)]
  refine le_trans ?_ (le_of_eq (show (∫ X, density X * D ∂μ₃) = D by
    rw [integral_mul_const,common_probability.2,one_mul]))
  refine integral_mono (integrable_finsetSum _ (fun m _ ↦ hc m))
    ((cInt μ₃ den_ct).mul_const _) fun X ↦ ?_
  change ∑ m, assignmentWeight m * (density X * physicalBlock m X X) ≤ density X * D
  simp_rw [mul_left_comm (assignmentWeight _) (density X),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (diagonal_bound_at _) (density_nn X)

def energy (m : Pattern) (X : Ω) :=
  ∫ Z, source (physicalBlock m Z) X ^ 2 ∂μ₃

set_option maxHeartbeats 1600000 in
-- Compose the two-argument source with the transposition of the pair.
private lemma energy_ct (m : Pattern) : Continuous (energy m) :=
  cont_square_average (fun X Z ↦ source (physicalBlock m Z) X)
    (cont_pair_on (fun Z X ↦ source (physicalBlock m Z) X) (projected_source_ct m)
      (fun p : Ω × Ω ↦ p.2) (fun p ↦ p.1) continuous_snd continuous_fst)

set_option maxHeartbeats 1900000 in
-- The weighted Haar integral of the square of the conditional source.
private lemma cost (m : Pattern) (X : Ω) :
    energy m X ≤ density X ^ 2 * (2 * physicalBlock m X X + 2 * average m) := by
  let P := physicalBlock m
  let B (Z : Ω) := ∫ Y, density Y * P Z Y ^ 2 ∂μ₃
  have ha : Continuous (fun p : Ω × Ω ↦ density p.2 * P p.1 p.2 ^ 2) :=
    (den_ct.comp continuous_snd).mul ((physical_ct m).pow 2)
  have hb : Continuous B := continuous_integral_compact μ₃
    (fun Z Y ↦ density Y * P Z Y ^ 2) ha
  have hB : (∫ Z, B Z ∂μ₃) = average m := by
    unfold B average P
    rw [integral_integral_swap (f := fun Z Y ↦ density Y * physicalBlock m Z Y ^ 2)
      (cInt ((μ₃).prod μ₃) ha)]
    simp_rw [integral_const_mul,sq,physical_reproduces]
  have ht : Continuous (fun Z ↦ P Z X) := cont_pair_on P (physical_ct m)
    (fun Z : Ω ↦ Z) (fun _ ↦ X) continuous_id continuous_const
  have hf : Continuous (fun Z ↦ source (P Z) X) :=
    cont_pair_on (fun Z Y ↦ source (P Z) Y) (projected_source_ct m)
      (fun Z : Ω ↦ Z) (fun _ ↦ X) continuous_id continuous_const
  have h : energy m X ≤ ∫ Z, density X ^ 2 * (2 * P Z X ^ 2 + 2 * B Z) ∂μ₃ := by
    refine integral_mono (cInt μ₃ (hf.pow 2)) (cInt μ₃ (continuous_const.mul
      ((continuous_const.mul (ht.pow 2)).add (continuous_const.mul hb)))) fun Z ↦ ?_
    let b := ∫ Y, density Y * P Z Y ∂μ₃
    have h₀ : 0 ≤ sliceVariance (P Z) := by
      rw [← fluctuation_cost (physical_col m Z)]
      exact integral_nonneg fun _ ↦ mul_self_nonneg _
    change 0 ≤ B Z - b^2 at h₀
    change (density X * (P Z X - b)) ^ 2 ≤ density X ^ 2 * (2 * P Z X ^ 2 + 2 * B Z)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₀,sq_nonneg (P Z X + b)])
      (sq_nonneg _)
  have h₁ : Integrable (fun Z ↦ 2 * P Z X ^ 2) μ₃ :=
    (cInt μ₃ (ht.pow 2)).const_mul _
  have h₂ : Integrable (fun Z ↦ 2 * B Z) μ₃ := (cInt μ₃ hb).const_mul _
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul,hB] at h
  simpa only [P,sq,physical_reproduces] using h

set_option maxHeartbeats 1600000 in
-- Sum both parts of the centered square across the whole assignment space.
theorem energy_sum (X : Ω) :
    ∑ m, assignmentWeight m * energy m X ≤ density X ^ 2 * (4 * D) := by
  have h (m : Pattern) : assignmentWeight m * energy m X ≤
      density X ^ 2 * (2 * (assignmentWeight m * physicalBlock m X X) +
      2 * (assignmentWeight m * average m)) := by
    exact (mul_le_mul_of_nonneg_left (cost m X) (assignmentWeight_nn m)).trans_eq (by ring)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ ↦ h m)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [diagonal_bound_at X,average_sum])
    (sq_nonneg _)

set_option maxHeartbeats 1900000 in
-- The second-slot orthogonality is on Haar, with both densities left inside the norm.
theorem weighted (m : Pattern) (S : Finset Pattern) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    ∑ n ∈ S, actualCell m n ≤
      r * (∫ X, assignmentWeight m * energy m X ∂μ₃) := by
  have h (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  have hp : (∫ Z, ∑ n ∈ S, assignmentWeight n * mixedRow (physicalBlock m Z) n ∂μ₃) ≤
      ∫ Z, r * ∫ X, source (physicalBlock m Z) X ^ 2 ∂μ₃ ∂μ₃ := by
    have hc := cont_square_average (fun Z X ↦ source (physicalBlock m Z) X)
      (projected_source_ct m)
    refine integral_mono (integrable_finsetSum _ (fun n _ ↦ h n))
      ((cInt μ₃ hc).const_mul _) fun Z ↦ ?_
    have hf := physical_col m Z
    have hg : Continuous (source (physicalBlock m Z)) :=
      den_ct.mul (hf.sub continuous_const)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (read_sum hg S) hr)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [read_eq hf]
    exact mul_le_mul_of_nonneg_right (hw n hn) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcc : Continuous (fun p : Ω × Ω ↦ source (physicalBlock m p.1) p.2 ^ 2) :=
    (projected_source_ct m).pow 2
  rw [integral_const_mul,integral_integral_swap
    (f := fun Z X ↦ source (physicalBlock m Z) X ^ 2)
    (cInt ((μ₃).prod μ₃) hcc)] at hp
  simp_rw [actualCell_row,mul_assoc,← Finset.mul_sum]
  rw [integral_const_mul,mul_left_comm r]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  rw [integral_finsetSum _ (fun n _ ↦ h n)] at hp
  simp_rw [integral_const_mul] at hp
  exact hp

set_option maxHeartbeats 1600000 in
-- Combine the continuous energy with the density-square estimate under the integral.
theorem summed (S : Finset Pattern) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    pairAmount Finset.univ S ≤ r * (((2.66 / 1.365)^6 *
      ((1.365:ℝ)^192 / 1.124^192)^2) * (4 * D)) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ ↦ weighted m S hr hw)).trans ?_
  have hi (m : Pattern) : Integrable (fun X ↦ assignmentWeight m * energy m X) μ₃ :=
    (cInt μ₃ (energy_ct m)).const_mul (assignmentWeight m)
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun m _ ↦ hi m)]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have hd : Integrable (fun X ↦ density X ^ 2 * (4 * D)) μ₃ :=
    (cInt μ₃ (den_ct.pow 2)).mul_const (4 * D)
  have h := integral_mono (integrable_finsetSum _ (fun m _ ↦ hi m)) hd energy_sum
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right spatial_square (by positivity))

open Aperanton.WilsonHaarContraction4D.Uneven (combinedRows)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (afterStrip heavy)

private theorem threshold106 :
    ∃ S : Finset Pattern, ∀ m, m ∈ S ↔ assignmentWeight m ≤ 0.23527 ^ 106 := by
  refine ⟨Finset.univ.filter (fun m ↦ assignmentWeight m ≤ 0.23527 ^ 106),fun m ↦ ?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

def tiny : Finset Pattern := Classical.choose threshold106

private lemma weight_iff (m : Pattern) : m ∈ tiny ↔ assignmentWeight m ≤ 0.23527 ^ 106 :=
  Classical.choose_spec threshold106 m

def distant : Finset (Pattern × Pattern) :=
  (Finset.univ ×ˢ tiny) ∪ (tiny ×ˢ Finset.univ)

theorem high_degree {m : Pattern} (h : 106 ≤ labelDegree m) : m ∈ tiny := by
  apply (weight_iff m).mpr
  simpa only [show (106:ℕ) - 192 = 0 by decide,pow_zero,mul_one] using repeat_cap 106 m h

set_option maxHeartbeats 3000000 in
-- One rectangle ranges over every assignment in the first slot.
theorem rectangle : pairAmount Finset.univ tiny ≤ 0.000000005235 := by
  exact (summed tiny (show (0:ℝ) ≤ 0.23527^106 by positivity)
    (fun n h ↦ (weight_iff n).mp h)).trans (by norm_num)

set_option maxHeartbeats 1600000 in
-- Compare the union of the large rectangles with the complete directed sums.
theorem ordered : chargeOn distant ≤ 0.00000001047 := by
  have hs : pairAmount tiny Finset.univ = pairAmount Finset.univ tiny := by
    unfold pairAmount
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ actualCell_comm _ _
  have he : chargeOn distant +
      chargeOn ((Finset.univ ×ˢ tiny) ∩ (tiny ×ˢ Finset.univ)) =
      chargeOn (Finset.univ ×ˢ tiny) + chargeOn (tiny ×ˢ Finset.univ) :=
    Finset.sum_union_inter (s₁ := Finset.univ ×ˢ tiny) (s₂ := tiny ×ˢ Finset.univ)
      (f := fun p ↦ actualCell p.1 p.2)
  rw [rectangle_charge,rectangle_charge,hs] at he
  have h₀ := charge_nonneg ((Finset.univ ×ˢ tiny) ∩ (tiny ×ˢ Finset.univ))
  linarith only [he,h₀,rectangle]

open Aperanton.WilsonHaarContraction4D.ReturnedStrip (strip_subset long_pair short_contact)
open Aperanton.WilsonHaarContraction4D.Uneven (compatible)

private lemma exterior (m n : Pattern) :
    (m,n) ∈ distant ↔ n ∈ tiny ∨ m ∈ tiny := by
  simp only [distant,Finset.mem_union,Finset.mem_product,Finset.mem_univ,true_and,and_true]

def remainder := afterStrip combinedRows \ distant

def deep := heavy \ tiny

def shortRows := remainder \ (deep ×ˢ deep)

set_option maxHeartbeats 1600000 in
-- Check the two projections of the ordered set difference separately.
theorem degree_window {m n : Pattern} (h : (m, n) ∈ remainder) :
    labelDegree m < 106 ∧ labelDegree n < 106 := by
  have h₀ := (Finset.mem_sdiff.mp h).2
  exact ⟨lt_of_not_ge (fun hm ↦ h₀ ((exterior m n).mpr (Or.inr (high_degree hm)))),
    lt_of_not_ge (fun hn ↦ h₀ ((exterior m n).mpr (Or.inl (high_degree hn))))⟩

set_option maxHeartbeats 1800000 in
-- Every other entry has a short leg.
theorem shortRows_contact {m n : Pattern} (h : (m, n) ∈ shortRows) :
    (labelDegree m = 6 ∨ labelDegree m = 8) ∨
      (labelDegree n = 6 ∨ labelDegree n = 8) := by
  obtain ⟨hl,hb⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hp,ho⟩ := Finset.mem_sdiff.mp hl
  apply short_contact
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,fun he ↦ ?_⟩
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp he
  exact hb (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,fun he ↦ ho
    ((exterior m n).mpr (Or.inr he))⟩,Finset.mem_sdiff.mpr ⟨hn,fun he ↦ ho
    ((exterior m n).mpr (Or.inl he))⟩⟩)

set_option maxHeartbeats 3200000 in
-- Keep both the original projected cell and all the weights.
/-- The full deep square, its diagonal included, survives alongside every
short contact. Only the intersection with the residual uses the tail bound. -/
theorem full_charge :
    chargeOn (afterStrip combinedRows) = chargeOn (afterStrip combinedRows ∩ distant) +
      (chargeOn shortRows + pairAmount deep deep) := by
  have hi := strip_subset compatible.1 compatible.2
  have he : chargeOn (remainder ∩ (deep ×ˢ deep)) = chargeOn (deep ×ˢ deep) := by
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
    exact ((exterior m n).mp h).elim hnb hma
  have h₁ : chargeOn (remainder ∩ (deep ×ˢ deep)) + chargeOn shortRows = chargeOn remainder :=
    Finset.sum_inter_add_sum_sdiff _ _ _
  have h₂ : chargeOn (afterStrip combinedRows ∩ distant) + chargeOn remainder =
      chargeOn (afterStrip combinedRows) := Finset.sum_inter_add_sum_sdiff _ _ _
  rw [he,rectangle_charge] at h₁
  rw [← h₂,← h₁,add_comm (pairAmount deep deep)]

theorem endpoint_of_remainder
    (h : chargeOn shortRows + pairAmount deep deep ≤ 0.00034580953) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply Uneven.endpoint_of_band
  rw [full_charge]
  exact (add_le_add ((charge_mono Finset.inter_subset_right).trans ordered) h).trans
    (by norm_num)

end
end Aperanton.WilsonHaarContraction4D.ThreeSheets
