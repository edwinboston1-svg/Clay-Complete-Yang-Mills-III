/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSixReflectedSlabsAndTheUnorderedTwoFaceWilsonTrials4D

/-!
# Two-face cells on one normalized Wilson slice

A double face is a separate transfer projector. Project each of its
two components at the sites, then center the product under the full
polynomial law. The square of the joint mean appears as a subtraction
in the numerator as well as a positive trial in the denominator.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.AllSlabs
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_zero)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
  (plaqLinks3D plaquetteHolonomy3D_update_of_forall_ne)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_integral_square_moments_le_second)
open Aperanton.CutLayerLessTheFourLinkWalks4D (mem_sqLinks sqLinks)
open private sp_ct vacuum_pos cInt oneSpin block_slice_ct feature_price cell_price
  expSpatial compare_sp fluctuation_cost block_symm reflect_spin physical_invariant
  cont_pair_on from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private separated different panel_pair relative_profile relative times
  crosses separatedBy from
  Aperanton.TheSixReflectedSlabsAndTheUnorderedTwoFaceWilsonTrials4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "ν₃" => siteHaar3D SU2Group Λ
local notation "P" => Plaquette3D Λ

private lemma joined_value {D : Bits} {r n : Pattern} (hr : outside D r)
    (hn : inside D n) (X Y : Ω) :
    blockKernel (joinIndex D r n) X Y = blockKernel r X Y * blockKernel n X Y := by
  have h : paste D X X = X := by funext e; simp [paste]
  simpa only [h] using joined_kernel hr hn X X Y

set_option maxHeartbeats 2200000 in
-- Average one subset of site rotations while keeping the second factor fixed.
private lemma join_at {D : Bits} {r n : Pattern} (hr : outside D r)
    (hn : inside D n) (hv : separate r n) (X Y : Ω) (t : Γ) :
    physicalBlock (joinIndex D r n) X Y =
      ∫ g, blockKernel r (gauge3D t (gauge3D g X)) Y * blockKernel n (gauge3D g X) Y ∂ν₃ := by
  obtain ⟨c,ha,hb⟩ := hv
  let σ : Γ := fun z ↦ if c z then t z else 1
  have h₁ (U : Ω) : blockKernel r (gauge3D σ⁻¹ Y) U = blockKernel r (gauge3D t⁻¹ Y) U := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : r e = 0
    · simp [he,oneSpin,spinChar_zero]
    · obtain ⟨h₁,h₂⟩ := ha e he
      simp [gauge3D,σ,h₁,h₂]
  have h₂ (U : Ω) : blockKernel n U (gauge3D σ⁻¹ Y) = blockKernel n U Y := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : n e = 0
    · simp [he,oneSpin,spinChar_zero]
    · obtain ⟨h₁,h₂⟩ := hb e he
      simp [gauge3D,σ,h₁,h₂]
  have he : physicalBlock (joinIndex D r n) X Y =
      physicalBlock (joinIndex D r n) X (gauge3D σ⁻¹ Y) := by
    rw [physical_symmetric _ X (gauge3D _ _),physical_invariant,physical_symmetric]
  rw [he]
  unfold physicalBlock
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [joined_value hr hn,h₂,block_symm r _ (gauge3D σ⁻¹ Y),h₁,reflect_spin r t]

set_option maxHeartbeats 1500000 in
-- Use both site variables in the continuity check for Fubini.
theorem joined_projection {D : Bits} {r n : Pattern} (hr : outside D r)
    (hn : inside D n) (hv : separate r n) (X Y : Ω) :
    physicalBlock (joinIndex D r n) X Y = physicalBlock r X Y * physicalBlock n X Y := by
  let F (t g : Γ) :=
    blockKernel r (gauge3D t (gauge3D g X)) Y * blockKernel n (gauge3D g X) Y
  have hc : Continuous (fun z : Γ × Γ ↦ F z.1 z.2) := by
    have hh := continuous_gauge3D_pair SU2Group (M := Λ)
    have hg : Continuous (fun p : Γ × Γ ↦ gauge3D p.2 X) :=
      cont_pair_on (gauge3D (M := Λ) (H := SU2Group)) hh
        (fun p : Γ × Γ ↦ p.2) (fun _ ↦ X) continuous_snd continuous_const
    have ht : Continuous (fun p : Γ × Γ ↦ gauge3D p.1 (gauge3D p.2 X)) :=
      cont_pair_on (gauge3D (M := Λ) (H := SU2Group)) hh
        (fun p : Γ × Γ ↦ p.1) (fun p ↦ gauge3D p.2 X) continuous_fst hg
    have hb (m : Pattern) (u : Γ × Γ → Ω) (hu : Continuous u) :
        Continuous (fun p : Γ × Γ ↦ blockKernel m (u p) Y) := by
      simp_rw [block_symm m _ Y]
      exact (block_slice_ct m Y).comp hu
    exact (hb r (fun p ↦ gauge3D p.1 (gauge3D p.2 X)) ht).mul
      (hb n (fun p ↦ gauge3D p.2 X) hg)
  have ht (g : Γ) : (∫ t, F t g ∂ν₃) =
      physicalBlock r X Y * blockKernel n (gauge3D g X) Y := by
    unfold F
    rw [integral_mul_const]
    exact congrArg (fun u ↦ u * blockKernel n (gauge3D g X) Y) (physical_invariant r g X Y)
  calc
    _ = ∫ t, ∫ g, F t g ∂ν₃ ∂ν₃ := by
      have h (t) : (∫ g, F t g ∂ν₃) = physicalBlock (joinIndex D r n) X Y :=
        (join_at hr hn hv X Y t).symm
      simp_rw [h]
      simp
    _ = ∫ g, ∫ t, F t g ∂ν₃ ∂ν₃ :=
      integral_integral_swap (f := F) (cInt ((ν₃).prod ν₃) hc)
    _ = _ := by
      simp_rw [ht]
      rw [integral_const_mul]
      rfl

def twoTraces (p q : P) (X : Ω) : ℝ := sqChar p X * sqChar q X

private lemma two_ct (p q : P) : Continuous (twoTraces p q) :=
  (continuous_sqChar p).mul (continuous_sqChar q)

theorem two_projected {d : Side} {p q : P} (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    physicalBlock (jointIndex p q) = fun X Y ↦ twoTraces p q X * twoTraces p q Y := by
  obtain ⟨ho,hi,hv,he⟩ := separated hp hq
  funext X Y
  rw [he,joined_projection ho hi hv,squareIndex,squareIndex,physicalBlock_walk,
    physicalBlock_walk]
  change sqChar p X * sqChar p Y * (sqChar q X * sqChar q Y) = _
  unfold twoTraces
  ring

private lemma two_weight {d : Side} {p q : P} (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    assignmentWeight (jointIndex p q) = fundamental ^ 8 := by
  obtain ⟨ho,hi,_,he⟩ := separated hp hq
  rw [he,joined_weight ho hi,squareIndex,squareIndex,assignmentWeight_walk,assignmentWeight_walk]
  ring

/-- This includes coinciding and partially overlapping pairs of assignments.
Only the two faces within one assignment must be separated. -/
theorem two_cell {d e : Side} {p q a b : P}
    (hp : p ∈ half d) (hq : q ∈ half (swap d)) (ha : a ∈ half e) (hb : b ∈ half (swap e)) :
    actualCell (jointIndex p q) (jointIndex a b) = fundamental ^ 16 *
      (∫ X, source (twoTraces p q) X * twoTraces a b X ∂μ₃)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  rw [← cell_price, two_projected hp hq, two_projected ha hb, two_weight hp hq,
    two_weight ha hb, feature_price (two_ct p q) (two_ct a b)]
  ring

private lemma link_mem (p : P) (i : Fin 4) : plaqLinks3D p i ∈ sqLinks p := by
  rw [mem_sqLinks]
  fin_cases i <;> simp [plaqLinks3D]

set_option maxHeartbeats 1900000 in
-- Insert the second square as a fixed exterior test, before any comparison
-- between the exponential measure and the per-face polynomial.
private lemma joint_second {d : Side} {p q : P} (hp : p ∈ half d)
    (hq : q ∈ half (swap d)) :
    (∫ X, twoTraces p q X ^ 2 * expSpatial X ∂μ₃) ≤
      1.2011 ^ 2 * ∫ X, expSpatial X ∂μ₃ := by
  have he : ∀ i, 2 ∣ Λ i := fun _ ↦ by norm_num
  have hm : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hl : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  have hqf := (su2_integral_square_moments_le_second he hm hl hu q
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)).2.2.2
  simp only [mul_one,one_mul] at hqf
  have hpf := (su2_integral_square_moments_le_second he hm hl hu p
    (Φ := fun X ↦ sqChar q X ^ 2) ((continuous_sqChar q).pow 2)
    (by
      intro e h X u
      obtain ⟨i,rfl⟩ := Aperanton.SquareOfTheSlice4D.mem_sqLinks.mp h
      have hn (j : Fin 4) : plaqLinks3D q j ≠ plaqLinks3D p i := by
        intro hh
        exact Finset.disjoint_left.mp (different hp hq) (link_mem p i) (hh ▸ link_mem q j)
      unfold sqChar
      rw [plaquetteHolonomy3D_update_of_forall_ne X q _ u hn])
    (fun X ↦ sq_nonneg _)).2.2.2
  simp only [twoTraces,mul_pow]
  refine hpf.trans ?_
  refine (mul_le_mul_of_nonneg_left hqf (by norm_num : (0:ℝ) ≤ 12011/10000)).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  norm_num

def ceiling : ℝ := 0.000013542254

set_option maxHeartbeats 1800000 in
-- Pay one comparison in the numerator and one in the slice normalizer.
theorem weighted_second {d : Side} {p q : P}
    (hp : p ∈ half d) (hq : q ∈ half (swap d)) :
    fundamental ^ 8 * (∫ X, density X * twoTraces p q X ^ 2 ∂μ₃) ≤ ceiling := by
  have hf := two_ct p q
  have hb : 0 ≤ (1.2011 : ℝ)^2 := by norm_num
  have h₁ : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * sliceTotal := by
    unfold sliceTotal
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) (cInt _ (continuous_const.mul sp_ct.1))
      fun X ↦ (compare_sp X).2.2
  have h₂ : (∫ V, spatial V * twoTraces p q V ^ 2 ∂μ₃) ≤ (1.0000002^2 * 1.2011^2) * sliceTotal := by
    calc
      _ ≤ ∫ V, 1.0000002 * (twoTraces p q V ^ 2 * expSpatial V) ∂μ₃ := by
        refine integral_mono (cInt _ (sp_ct.1.mul (hf.pow 2)))
          (cInt _ (continuous_const.mul ((hf.pow 2).mul sp_ct.2))) fun X ↦ ?_
        rw [mul_left_comm (1.0000002:ℝ), mul_comm (spatial X)]
        exact mul_le_mul_of_nonneg_left (compare_sp X).2.1 (sq_nonneg _)
      _ ≤ 1.0000002 * (1.2011^2 * (1.0000002 * sliceTotal)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((joint_second hp hq).trans (mul_le_mul_of_nonneg_left h₁ hb)) (by norm_num)
      _ = _ := by ring
  have ha : (∫ X, density X * twoTraces p q X ^ 2 ∂μ₃) ≤ 1.0000002^2 * 1.2011^2 := by
    simp only [density,div_mul_eq_mul_div,integral_div]
    exact (div_le_iff₀ common_probability.1).mpr h₂
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  have hc := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 8
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by norm_num [ceiling])

set_option maxHeartbeats 2000000 in
-- Use relative coordinates for all three axes, including the seam of a winding coordinate.
private lemma cuts_le : ∀ a b : Plane, ∀ x y z : ZMod (2 * 2),
    (relative a b ![x,y,z]).1 ≤ 4 := by decide +kernel

private lemma times_le (p q : P) : times p q ≤ 4 := by
  have h := congrArg Prod.fst (relative_profile p.1 q.1 p.2 q.2)
  let z := q.1 - p.1
  have hh : z = ![z 0,z 1,z 2] := by funext i; fin_cases i <;> rfl
  change times p q = (relative p.2 q.2 z).1 at h
  rw [h,hh]
  exact cuts_le _ _ _ _ _

theorem assignment_count : trials.card ≤ 15264 := by
  let group := fun k ↦ crossTrials k true ∪ crossTrials k false
  have hs : trials ⊆ group 1 ∪ group 2 ∪ group 3 ∪ group 4 := by
    intro m hm
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨p,hp,q,hq,rfl⟩ := panel_pair hs
    have hpos : 0 < times p q := by
      classical
      unfold times
      apply Finset.sum_pos'
      · intro _ _; exact Nat.zero_le _
      · refine ⟨s,Finset.mem_univ _,?_⟩
        rw [ite_eq_left (show separatedBy p q s from Or.inl ⟨hp,hq⟩)]
        decide
    have ht : jointIndex p q ∈ group (times p q) := by
      have ht : jointIndex p q ∈ crossTrials (times p q) (crosses p q) :=
        Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩,rfl⟩
      cases h : crosses p q
      · rw [h] at ht
        exact Finset.mem_union_right _ ht
      · rw [h] at ht
        exact Finset.mem_union_left _ ht
    have hu := times_le p q
    simp only [Finset.mem_union]
    have hcases : times p q = 1 ∨ times p q = 2 ∨ times p q = 3 ∨ times p q = 4 := by omega
    rcases hcases with h|h|h|h <;> rw [h] at ht
    · exact Or.inl (Or.inl (Or.inl ht))
    · exact Or.inl (Or.inl (Or.inr ht))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht
  refine (Finset.card_le_card hs).trans ?_
  have h (i) : (group i).card ≤ (crossTrials i true).card + (crossTrials i false).card :=
    Finset.card_union_le _ _
  obtain ⟨a,b,c,d,e,f,g,k⟩ := pattern_table
  have h₁ := Finset.card_union_le (group 1) (group 2)
  have h₂ := Finset.card_union_le (group 1 ∪ group 2) (group 3)
  have h₃ := Finset.card_union_le (group 1 ∪ group 2 ∪ group 3) (group 4)
  refine h₃.trans ((Nat.add_le_add (h₂.trans (Nat.add_le_add
    (h₁.trans (Nat.add_le_add (h 1) (h 2))) (h 3))) (h 4)).trans ?_)
  rw [a,b,c,d,e,f,g,k]

set_option maxHeartbeats 2200000 in
-- A joint mean appears once with a minus sign when centering the product.
theorem cell_and_mean {m : Pattern} (hm : m ∈ trials) :
    sliceTotal^2 * actualCell m m + ceiling * value m ≤ sliceTotal^2 * ceiling^2 := by
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨p,hp,q,hq,rfl⟩ := panel_pair hs
  let f := twoTraces p q
  let b := fundamental ^ 8
  let y := ∫ X, density X * f X ∂μ₃
  have hz : sliceTotal * y = slabMean p q := by
    have h : y = slabMean p q / sliceTotal := by
      simp only [y,density,div_mul_eq_mul_div,integral_div]
      rfl
    rw [h,mul_div_cancel₀ _ (show sliceTotal ≠ 0 from common_probability.1.ne')]
  have hn : 0 ≤ sliceVariance f := by
    rw [← fluctuation_cost (two_ct p q)]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  have hc : 0 ≤ ceiling := by norm_num [ceiling]
  have hb : 0 ≤ b := by unfold b; positivity
  have ht : b * sliceVariance f + b * y^2 ≤ ceiling := by
    rw [← mul_add,sliceVariance]
    change b * (_ - y^2 + y^2) ≤ _
    rw [sub_add_cancel]
    exact weighted_second hp hq
  have hd : (b * sliceVariance f)^2 + ceiling * (b * y^2) ≤ ceiling^2 := by
    have hg : b * sliceVariance f ≤ ceiling := (le_add_of_nonneg_right
      (mul_nonneg hb (sq_nonneg y))).trans ht
    linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hb hn),
      mul_le_mul_of_nonneg_left ht hc]
  rw [two_cell hp hq hp hq,value,joint_gain hp hq,← hz]
  have hpair := mul_le_mul_of_nonneg_left (signed_spatial_cauchy (two_ct p q) (two_ct p q))
    (by positivity : 0 ≤ sliceTotal ^ 2 * fundamental ^ 16)
  unfold f b at hd
  linarith only [hpair, mul_le_mul_of_nonneg_left hd (sq_nonneg sliceTotal)]

set_option maxHeartbeats 2200000 in
-- The subtraction uses the true squared mean under the unshifted law.
theorem diagonal_price : (∑ m ∈ trials, actualCell m m) ≤ 0.000002713058 := by
  have h := Finset.sum_le_sum (s := trials) fun _ hm ↦ cell_and_mean hm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  have hc : (trials.card : ℝ) ≤ 15264 := by exact_mod_cast assignment_count
  have hu := mul_le_mul_of_nonneg_left strengthened_credit (by norm_num [ceiling] : 0 ≤ ceiling)
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (sliceTotal * ceiling))
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < sliceTotal from common_probability.1) 2)
  unfold unitTest at hu
  unfold ceiling at h hu hh
  linarith only [h,hu,hh,sq_nonneg sliceTotal]

open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WilsonHaarContraction4D.JointTransfer (loss)

def otherEntries := StripCover.leftover \ trials.diag

def otherAmount := ∑ p ∈ otherEntries, actualCell p.1 p.2

open scoped Classical in
private lemma book (S : Finset Pattern) (A : Finset (Pattern × Pattern)) :
    (∑ p ∈ A, actualCell p.1 p.2) =
      (∑ p ∈ A \ S.diag, actualCell p.1 p.2) +
        ∑ m ∈ S.filter (fun m ↦ (m,m) ∈ A), actualCell m m := by
  have h : A ∩ S.diag =
      (S.filter (fun m ↦ (m,m) ∈ A)).diag := by
    ext ⟨m,n⟩
    by_cases he : m = n
    · subst n
      simp [and_comm]
    · simp [he]
  have hd : A \ (A ∩ S.diag) = A \ S.diag := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hsum := Finset.sum_sdiff (show A ∩ S.diag ⊆ A
    from Finset.inter_subset_left) (f := fun p ↦ actualCell p.1 p.2)
  rw [hd, h, Finset.sum_diag] at hsum
  exact hsum.symm

open scoped Classical in
theorem once_only :
    StripCover.unpaid = otherAmount +
      ∑ m ∈ trials.filter (fun m ↦ (m,m) ∈ StripCover.leftover), actualCell m m :=
  book trials StripCover.leftover

open scoped Classical in
private lemma bound_diag (S : Finset Pattern) (A : Finset (Pattern × Pattern)) :
    (∑ m ∈ S.filter (fun m ↦ (m,m) ∈ A), actualCell m m) ≤ ∑ m ∈ S, actualCell m m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun m _ _ ↦ actualCell_nonneg m m)

theorem pay_diagonal : StripCover.unpaid ≤ otherAmount + 0.000002713058 := by
  rw [once_only]
  exact add_le_add le_rfl ((bound_diag trials StripCover.leftover).trans diagonal_price)

set_option maxHeartbeats 1700000 in
-- Only the intersection of the diagonal with the outstanding ordered set is removed.
theorem signed_after_diagonal :
    0.04884517 * (0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.409) ≤
      0.059492 * 1.409 * (vacuum ^ 2 * sliceTotal ^ 4) * (otherAmount - 0.000124655552) := by
  refine signed_slabs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [pay_diagonal]

end
end Aperanton.WilsonHaarContraction4D.AllSlabs
