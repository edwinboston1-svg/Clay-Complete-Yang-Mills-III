/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheJointThreeAndFourLinkBlocksOfTheWilsonOctagonRemainder4D

/-!
# A single quadratic test for an entire directed covariance block
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.KernelChord
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.JointWilsonFrame
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_add_left cenForm_const_mul_left cenForm_const_mul_self
    cenForm_add_const_mul_self cenForm_self_nonneg)
open private kernel_ct sym from Aperanton.TheJointKernelOfTwoFamiliesOfProjectedWilsonReadings4D
open private sp_ct compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ


def spread (F H : Frame) (S : Finset Pattern) :=
  energy F S + energy H S - 2 * bill F H (S ×ˢ S)

private theorem positive (F H G : Frame) (S T : Finset Pattern) (a b c : ℝ) :
    0 ≤ a ^ 2 * energy F S + 2 * b * (a * bill F H (S ×ˢ S)) + b ^ 2 * energy H S +
      2 * c * (a * bill F G (S ×ˢ T) + b * bill H G (S ×ˢ T)) + c ^ 2 * energy G T := by
  have ha : Continuous (fun p : Ω × Ω ↦ a * kernel F S p.1 p.2) :=
    continuous_const.mul (kernel_ct F S)
  have hb : Continuous (fun p : Ω × Ω ↦ b * kernel H S p.1 p.2) :=
    continuous_const.mul (kernel_ct H S)
  have h := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
    (fun X Y ↦ (a * kernel F S X Y + b * kernel H S X Y) + c * kernel G T X Y)
    ((ha.add hb).add (continuous_const.mul (kernel_ct G T)))
    (fun X Y ↦ by rw [sym F S X Y,sym H S X Y,sym G T X Y])
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (ha.add hb) (kernel_ct G T),
    cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ ha (kernel_ct H S),
    cenForm_add_left μ₃ sp_ct.1 _ _ _ ha hb (kernel_ct G T),
    cenForm_const_mul_self] at h
  simp only [cenForm_const_mul_left,kernel_pair] at h
  apply nonneg_of_mul_nonneg_right _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  unfold energy
  exact h.trans_eq (by ring)

theorem spread_nonneg (F H : Frame) (S : Finset Pattern) : 0 ≤ spread F H S := by
  have h := positive F H F S S 1 (-1) 0
  unfold spread
  exact h.trans_eq (by ring)

/-- Omitted entries belong to this completion, with these exact two predictions. -/
def debit (F G : Frame) (D : Finset Entry) (r : ℝ) :=
  energy F (D.image Prod.fst) + r ^ 2 * energy G (D.image Prod.snd) -
    2 * r * bill F G (hull D \ D)

private lemma fill (F G : Frame) (D : Finset Entry) :
    bill F G (D.image Prod.fst ×ˢ D.image Prod.snd) =
      bill F G (hull D \ D) + bill F G D := by
  have hs : D ⊆ hull D := fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem Prod.fst hp,Finset.mem_image_of_mem Prod.snd hp⟩
  exact (Finset.sum_sdiff hs).symm

def mix (u v d t : ℝ) := (1-t)*u + t*v - t*(1-t)*d

set_option maxHeartbeats 700000 in
-- Apply positivity once to the affine difference of the three actual kernels.
theorem quadratic (F H G : Frame) (D : Finset Entry) (h : bill F G D = bill H G D)
    (r t : ℝ) :
    2 * r * bill F G D ≤
      mix (debit F G D r) (debit H G D r) (spread F H (D.image Prod.fst)) t := by
  have ht := positive F H G (D.image Prod.fst) (D.image Prod.snd) (1-t) t (-r)
  rw [fill F G,fill H G,← h] at ht
  unfold mix debit spread
  rw [← sub_nonneg]
  exact ht.trans_eq (by ring)

end
end Aperanton.WilsonHaarContraction4D.KernelChord
