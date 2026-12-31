/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSignedConditionalResiduesOfEveryPhysicalWilsonCell4D

/-!
# Optimize the two conditioned kernels on a whole directed block
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.JointWilsonFrame
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_sum_left cenForm_const_mul_left cenForm_comm
    cenForm_add_const_mul_self cenForm_self_nonneg)
open private sq_le_mul_of_forall_nonneg from
  Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open private feature_price sp_ct compare_sp physical_col from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private replace_mean from Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ


structure Frame where
  read : Pattern → Ω → ℝ
  cont : ∀ m, Continuous (read m)

def predict (F : Frame) (a : List E) : Frame :=
  ⟨fun m ↦ pred a (F.read m),fun m ↦ ct (F.cont m) _⟩

def residual (F : Frame) (a : List E) : Frame :=
  ⟨fun m ↦ JointScreen.rem a (F.read m),fun m ↦ JointScreen.rem_ct a (F.cont m)⟩

def kernel (F : Frame) (S : Finset Pattern) (X Y : Ω) :=
  ∑ m ∈ S, assignmentWeight m * (F.read m X * F.read m Y)

def entry (F G : Frame) (p : Entry) :=
  assignmentWeight p.1 * assignmentWeight p.2 * cov (F.read p.1) (G.read p.2) ^ 2

def bill (F G : Frame) (D : Finset Entry) := ∑ p ∈ D, entry F G p

private theorem kernel_ct (F : Frame) (S : Finset Pattern) :
    Continuous fun p : Ω × Ω ↦ kernel F S p.1 p.2 :=
  continuous_finsetSum S fun m _ ↦ continuous_const.mul
    (((F.cont m).comp continuous_fst).mul ((F.cont m).comp continuous_snd))

private theorem sym (F : Frame) (S : Finset Pattern) (X Y : Ω) :
    kernel F S X Y = kernel F S Y X :=
  Finset.sum_congr rfl fun _ _ ↦ congrArg (fun y ↦ _ * y) (mul_comm _ _)

set_option maxHeartbeats 1200000 in
-- Both copies carry one density each, including both mean subtractions.
theorem kernel_pair (F G : Frame) (S T : Finset Pattern) :
    cenForm μ₃ spatial (kernel F S) (kernel G T) = sliceTotal ^ 4 * bill F G (S ×ˢ T) := by
  let k (H : Frame) (m : Pattern) (X Y : Ω) :=
    assignmentWeight m * (H.read m X * H.read m Y)
  have hk (H : Frame) (m : Pattern) : Continuous fun p : Ω × Ω ↦ k H m p.1 p.2 :=
    continuous_const.mul (((H.cont m).comp continuous_fst).mul ((H.cont m).comp continuous_snd))
  rw [show kernel F S = fun X Y ↦ ∑ m ∈ S, k F m X Y from rfl,
    cenForm_sum_left μ₃ sp_ct.1 S (k F) (hk F) _ (kernel_ct G T),
    bill,Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cenForm_comm, show kernel G T = fun X Y ↦ ∑ n ∈ T, k G n X Y from rfl,
    cenForm_sum_left μ₃ sp_ct.1 T (k G) (hk G) _ (hk F m),Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold k
  rw [cenForm_const_mul_left,cenForm_comm,cenForm_const_mul_left,
    feature_price (F.cont m) (G.cont n)]
  simp only [entry,cov]
  ring

def energy (F : Frame) (S : Finset Pattern) := bill F F (S ×ˢ S)

theorem joint (F G : Frame) (S T : Finset Pattern) :
    bill F G (S ×ˢ T) ^ 2 ≤ energy F S * energy G T := by
  apply sq_le_mul_of_forall_nonneg
  intro a
  have h := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
    (fun X Y ↦ kernel F S X Y + a * kernel G T X Y)
    ((kernel_ct F S).add (continuous_const.mul (kernel_ct G T)))
    (fun X Y ↦ by rw [sym F S X Y,sym G T X Y])
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (kernel_ct F S) (kernel_ct G T),
    kernel_pair,kernel_pair,kernel_pair] at h
  apply nonneg_of_mul_nonneg_right _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  unfold energy
  linarith only [h]

def hull (D : Finset Entry) := D.image Prod.fst ×ˢ D.image Prod.snd

def optimized (F G : Frame) (D : Finset Entry) :=
  Real.sqrt (energy F (D.image Prod.fst) * energy G (D.image Prod.snd)) -
    bill F G (hull D \ D)

theorem joint_price (F G : Frame) (D : Finset Entry) :
    bill F G D ≤ optimized F G D := by
  have hs : D ⊆ hull D := fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩
  have h := joint F G (D.image Prod.fst) (D.image Prod.snd)
  have hh : bill F G (hull D \ D) + bill F G D = bill F G (hull D) :=
    Finset.sum_sdiff hs
  rw [optimized,le_sub_iff_add_le,add_comm,hh]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

def Misses (F G : Frame) (a b : List E) (D : Finset Entry) : Prop :=
  ∀ p ∈ D, held a (G.read p.2) ∧ held b (F.read p.1)

/-- The crossed faces may couple the private variables. Both one-sided projections
still give the identical total directed bill. -/
theorem unilateral (F G : Frame) {a b : List E} {D : Finset Entry} (h : Misses F G a b D) :
    bill F G D ≤ min (optimized (predict F a) G D) (optimized F (predict G b) D) := by
  refine le_min (le_trans (le_of_eq ?_) (joint_price _ _ _))
    (le_trans (le_of_eq ?_) (joint_price _ _ _))
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [entry,predict,← change_left (F.cont p.1) (G.cont p.2) (h p hp).1]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have e : cov (F.read p.1) (G.read p.2) = cov (F.read p.1) (pred b (G.read p.2)) :=
    replace_mean _ (G.cont _) (F.cont _) (h p hp).2
  simp only [entry,predict,← e]

theorem coupled (F G : Frame) {a b : List E} {D : Finset Entry}
    (h : Misses F G a b D) (ha : Apart a b) :
    bill F G D ≤ optimized (predict F a) (predict G b) D := by
  refine le_trans (le_of_eq ?_) (joint_price _ _ _)
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [entry,predict,← simultaneous (F.cont p.1) (G.cont p.2) ha (h p hp).1 (h p hp).2]


/-- The signed overlap of the two Gram matrices. -/
def overlap (F G : Frame) (a b : List E) (D : Finset Entry) :=
  ∑ p ∈ D, assignmentWeight p.1 * assignmentWeight p.2 *
    cov ((predict F a).read p.1) ((predict G b).read p.2) *
    cov ((residual F a).read p.1) ((residual G b).read p.2)

def signedCap (F G : Frame) (a b : List E) (D : Finset Entry) :=
  optimized (predict F a) (predict G b) D + optimized (residual F a) (residual G b) D -
    2 * overlap F G a b D

theorem crossed_gram (F G : Frame) {a b : List E} {D : Finset Entry}
    (h : Misses F G a b D) :
    bill F G D = bill (predict F a) (predict G b) D + bill (residual F a) (residual G b) D -
      2 * overlap F G a b D := by
  unfold bill overlap
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [entry,predict,residual]
  rw [JointScreen.crossed (F.cont p.1) (G.cont p.2) (h p hp).1 (h p hp).2]
  ring

theorem signed_joint (F G : Frame) {a b : List E} {D : Finset Entry}
    (h : Misses F G a b D) : bill F G D ≤ signedCap F G a b D := by
  rw [crossed_gram F G h,signedCap]
  exact sub_le_sub (add_le_add (joint_price _ _ _) (joint_price _ _ _)) le_rfl

def features (Z : Ω) : Frame := ⟨fun m ↦ physicalBlock m Z,fun m ↦ physical_col m Z⟩

open scoped Classical in
theorem same_updates (D : Finset Entry) (k : JointScreen.Key) (Z T : Ω) :
    Misses (features Z) (features T) k.1 k.2.1
      (D.filter (fun p ↦ JointScreen.signature p = k)) := by
  intro p hp
  rw [← (Finset.mem_filter.mp hp).2]
  exact ⟨JointScreen.fixed p.1 p.2 T,JointScreen.fixed p.2 p.1 Z⟩

/-- Covariance is split first. The off-diagonal cross term of the two
normalized Gram entries is present even if all the links are refreshed. -/
theorem shared_gram (F : Frame) (a : List E) (S : Finset Pattern) :
    energy F S = energy (predict F a) S + energy (residual F a) S +
      2 * ∑ p ∈ S ×ˢ S, assignmentWeight p.1 * assignmentWeight p.2 *
        cov ((predict F a).read p.1) ((predict F a).read p.2) *
        cov ((residual F a).read p.1) ((residual F a).read p.2) := by
  unfold energy bill
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [entry,predict,residual]
  rw [JointScreen.shared a (F.cont p.1) (F.cont p.2)]
  ring

end
end Aperanton.WilsonHaarContraction4D.JointWilsonFrame
