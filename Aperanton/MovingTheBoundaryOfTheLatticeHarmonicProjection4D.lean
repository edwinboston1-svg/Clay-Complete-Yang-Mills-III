/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShrinkingAnInteriorLatticeCurlWithoutLosingTheCentre4D

/-!
# Stability of the harmonic projection under a change of radius

The optimal curl in the large box admits a compression preserving
all entries seen by a central test. The variational formula for the
projection pays only the increase of the squared norm. Orthogonality
then adds the losses over any number of layers. The last bound permits
comparison against a second field whose divergence vanishes in the
smaller box and which agrees approximately with the first one there.
-/

namespace Aperanton.MovingTheBoundaryOfTheLatticeHarmonicProjection4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.ShrinkingAnInteriorLatticeCurlWithoutLosingTheCentre4D
  (shrink factor factor_one loss_bound)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s t r : ℕ} {W : Forms}

theorem minimum (s : ℕ) (W : Forms) {G : Forms} (hg : G ∈ insideSpace s) :
    2 * ⟪W,G⟫ - ‖G‖ ^ 2 ≤ ‖boxProj s W‖ ^ 2 := by
  have h := real_inner_self_nonneg (x := boxProj s W - G)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (boxProj s W) G,
    box_eq hg,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem projected_square (t : ℕ) (W : Forms) : ⟪W,boxProj t W⟫ = ‖boxProj t W‖ ^ 2 := by
  rw [← box_eq (box_mem t W),real_inner_self_eq_norm_sq]

theorem difference_square (h : s ≤ t) (W : Forms) :
    ‖boxProj t W - boxProj s W‖ ^ 2 = ‖boxProj t W‖ ^ 2 - ‖boxProj s W‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm (boxProj t W) (boxProj s W),box_eq (inside_mono h (box_mem s W)),
    projected_square,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,sub_self,sub_zero]

theorem remove_layer (ht : 8 ≤ t) (hW : InBox r W) (hr : 2 * r + 2 ≤ t) :
    ‖boxProj t W‖ ^ 2 - ‖boxProj (t - 1) W‖ ^ 2 ≤ 120 / (t : ℝ) * ‖W‖ ^ 2 := by
  obtain ⟨G,hg,hc,hn⟩ := shrink ht (box_mem t W)
  have he : ⟪W,G⟫ = ‖boxProj t W‖ ^ 2 := by
    rw [← projected_square,dot_sum hW,dot_sum hW]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    have h := face_mem.mp hp
    rw [hc p (by omega)]
  have hu := minimum _ W hg
  rw [he] at hu
  have hp := mul_le_mul (loss_bound ht)
    (pow_le_pow_left₀ (norm_nonneg _) (box_norm t W) 2) (sq_nonneg _) (by positivity)
  linarith only [hu,hp,hn]

theorem remove_layers (hs : 8 ≤ s) (hst : s ≤ t) (hW : InBox r W)
    (hr : 2 * r + 2 ≤ s) :
    ‖boxProj t W - boxProj s W‖ ^ 2 ≤
      ((t : ℝ) - s) * (120 / (s : ℝ)) * ‖W‖ ^ 2 := by
  rw [difference_square hst]
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have ha := remove_layer (show 8 ≤ t + 1 by omega) hW (by omega)
    rw [Nat.add_sub_cancel] at ha
    have hh : (s : ℝ) ≤ ↑(t + 1) := by exact_mod_cast (show s ≤ t + 1 by omega)
    have hb := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 120) (by positivity) hh)
      (sq_nonneg ‖W‖)
    push_cast at ha hb ⊢
    linarith only [ha,hb,ih]

def penalty (s t : ℕ) := Real.sqrt (((t : ℝ) - s) * (120 / (s : ℝ)))

theorem move_bound (hs : 8 ≤ s) (hst : s ≤ t) (hW : InBox r W) (hr : 2 * r + 2 ≤ s) :
    ‖boxProj t W - boxProj s W‖ ≤ penalty s t * ‖W‖ := by
  have h := remove_layers hs hst hW hr
  have hp : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
  unfold penalty
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h

/-- Only the entries in the support of the smaller curl can contribute. -/
theorem nearby {G Y Z : Forms} (hg : G ∈ insideSpace s) (hz : Z ∈ (insideSpace s)ᗮ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ p ∈ faces (s + 1), |Y p - Z p| ≤ a) :
    |⟪G,Y⟫| ≤ ‖G‖ * (Real.sqrt ((faces (s + 1)).card : ℝ) * a) := by
  let V := sample (s + 1) (fun p ↦ Y p - Z p)
  have hv : ‖V‖ ≤ Real.sqrt ((faces (s + 1)).card : ℝ) * a := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold V
    rw [sample_sq,mul_pow,Real.sq_sqrt (by positivity)]
    refine (Finset.sum_le_sum (s := faces (s + 1)) (fun p hp ↦
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h p hp) 2))).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
  have he : ⟪G,Y⟫ = ⟪G,V⟫ := by
    rw [← sub_zero ⟪G,Y⟫,← hz G hg,← inner_sub_right,dot_sum (inside_in hg),
      dot_sum (inside_in hg)]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    unfold V
    rw [sample_at,ite_eq_left hp]
    rfl
  rw [he]
  exact (abs_real_inner_le_norm G V).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem compare (hs : 8 ≤ s) (hst : s ≤ t) (hW : InBox r W) (hr : 2 * r + 2 ≤ s)
    {Y Z : Forms} (hy : Y ∈ closedForms) (hz : Z ∈ (insideSpace s)ᗮ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ p ∈ faces (s + 1), |Y p - Z p| ≤ a) :
    |⟪W,Y⟫ - ⟪harmonic t W,Y⟫| ≤
      ‖W‖ * (penalty s t * ‖Y‖ + Real.sqrt ((faces (s + 1)).card : ℝ) * a) := by
  have he : ⟪W,Y⟫ = ⟪harmonic t W,Y⟫ +
      (⟪boxProj t W - boxProj s W,Y⟫ + ⟪boxProj s W,Y⟫) := by
    change _ = ⟪globalProj W - boxProj t W,Y⟫ + _
    rw [inner_sub_left,inner_sub_left,global_eq hy]
    ring
  have hn := (abs_real_inner_le_norm (boxProj t W - boxProj s W) Y).trans
    (mul_le_mul_of_nonneg_right (move_bound hs hst hW hr) (norm_nonneg _))
  have hn' := (nearby (box_mem s W) hz ha h).trans
    (mul_le_mul_of_nonneg_right (box_norm s W) (by positivity))
  rw [he,add_sub_cancel_left]
  refine (abs_add_le _ _).trans ((add_le_add hn hn').trans_eq ?_)
  ring

end
end Aperanton.MovingTheBoundaryOfTheLatticeHarmonicProjection4D
