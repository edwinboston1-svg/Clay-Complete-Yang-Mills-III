/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl
import Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D

/-!
# A linear primitive for the projection of a central face

For a face based at distance at most one from the centre, construct a
primitive of its box projection with total absolute coefficient bounded
by a constant times the radius plus one. The sum of the absolute entries
of the projection itself grows at most logarithmically.

Between the half box and the box the norm of the change of projection is
of order the inverse square of the radius. Apply the compact primitive
estimate to this change alone and sum back through successive halvings.
The argument includes radius zero.
-/

namespace Aperanton.LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D

open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TheExteriorOfAFourDimensionalLinkBox
open Aperanton.ACompactPrimitiveForALatticeCurlWithExplicitNormBound
open Aperanton.FiniteCurlTestsOnTheIntegerLattice4D
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (massBound massBound_nn spanLength
  summable_primitive)
open Aperanton.SquareSumPriceForRemovingInteriorCurlsAndTheHarmonicDiagonal4D
  (harmonic_norm_le)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

local notation "Z" => SiteZ4
local notation "I" => Fin 4
variable {s t : ℕ} {x : Z} {A : Pot} {F : Forms}

variable {p : Face} {G : Forms}
/-! ## The change of projection across one doubling -/

def shellBound : ℝ := 16 * 64 ^ 2

def change (t : ℕ) (p : Face) := boxProj t (basis p) - boxProj (t / 2) (basis p)

theorem change_inside (t : ℕ) (p : Face) : change t p ∈ insideSpace t :=
  (insideSpace t).sub_mem (box_mem _ _) (inside_mono (Nat.div_le_self _ _) (box_mem _ _))

theorem change_norm (ht : 32 ≤ t) (hp : infNormZ4 p.1 ≤ 1) :
    ((t : ℝ) + 1) ^ 2 * ‖change t p‖ ≤ shellBound := by
  let d := t / 32
  have hd : 1 ≤ d := by unfold d; omega
  have hs : infNormZ4 p.1 + 8 * d + 1 < t / 2 := by unfold d; omega
  have h : ‖change t p‖ ≤ 8 / (d : ℝ) ^ 2 + 8 / (d : ℝ) ^ 2 := by
    have he : change t p = harmonic (t/2) (basis p) - harmonic t (basis p) := by
      change boxProj t (basis p) - boxProj (t / 2) (basis p) =
        globalProj (basis p) - boxProj (t / 2) (basis p) -
          (globalProj (basis p) - boxProj t (basis p))
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (harmonic_norm_le hd hs p.2)
      (harmonic_norm_le hd (hs.trans_le (Nat.div_le_self _ _)) p.2))
  have hx : (t : ℝ) + 1 ≤ 64 * d := by
    exact_mod_cast (show t + 1 ≤ 64 * d by unfold d; omega)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx 2) h (norm_nonneg _)
    (by positivity)).trans_eq ?_
  unfold shellBound
  field_simp
  ring

theorem initial_norm (ht : t < 32) (p : Face) :
    ((t : ℝ) + 1) ^ 2 * ‖boxProj t (basis p)‖ ≤ shellBound := by
  have h : (t : ℝ) + 1 ≤ 32 := by exact_mod_cast (show t + 1 ≤ 32 by omega)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2)
    ((box_norm _ _).trans_eq (basis_norm _)) (norm_nonneg _) (by norm_num)).trans ?_
  norm_num [shellBound]

/-! ## Absolute sums on the two boxes -/

def fieldSum (t : ℕ) (F : Forms) := ∑ q ∈ faces (t+1), |F q|

def linkSum (t : ℕ) (A : Pot) := ∑ e ∈ edges t, |A e.1 e.2|

theorem field_extend (h : InBox (s + 1) F) (hs : s ≤ t) : fieldSum t F = fieldSum s F := by
  symm
  apply Finset.sum_subset
  · exact fun q hq ↦ face_mem.mpr ((face_mem.mp hq).trans (Nat.succ_le_succ hs))
  intro q _ hq
  rw [h q (lt_of_not_ge (mt face_mem.mpr hq)),abs_zero]

theorem link_extend (h : Supported s A) (hs : s ≤ t) : linkSum t A = linkSum s A := by
  symm
  apply Finset.sum_subset
  · exact fun e he ↦ edge_mem.mpr ((edge_mem.mp he).trans hs)
  intro e _ he
  rw [h e.1 (lt_of_not_ge (mt edge_mem.mpr he)),abs_zero]

theorem field_add (t : ℕ) (F G : Forms) :
    fieldSum t (F + G) ≤ fieldSum t F + fieldSum t G := by
  unfold fieldSum
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ ↦ abs_add_le (F q) (G q)

theorem link_add (t : ℕ) (A B : Pot) : linkSum t (A + B) ≤ linkSum t A + linkSum t B := by
  unfold linkSum
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ abs_add_le (A e.1 e.2) (B e.1 e.2)

theorem add_forms {B : Pot} (ha : Represents A F) (hb : Represents B G) :
    Represents (A + B) (F + G) := by
  unfold Represents at *
  funext i j y
  change ⟪blade y i j,F + G⟫ = _
  rw [inner_add_right]
  change val F i j y + val G i j y = _
  rw [ha,hb]
  simp only [fieldStrengthZ4,fwdDiffZ4,Pi.add_apply]
  ring

def faceBudget := 27 * shellBound

def linkBudget := 132 * 27 * shellBound

theorem face_step (h : ((t : ℝ) + 1) ^ 2 * ‖F‖ ≤ shellBound) :
    fieldSum t F ≤ faceBudget := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (faces (t+1)) (fun _ ↦ (1:ℝ)) (fun p ↦ |F p|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hh : ((faces (t+1)).card : ℝ) ≤ (3 * ((t : ℝ) + 1)) ^ 4 * 6 := by
    rw [faces_count]
    push_cast
    gcongr
    linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hs := mul_le_mul hh (sq_sum_le (t+1) F) (by positivity) (by positivity)
  have hb : fieldSum t F ≤ 27 * ((t : ℝ) + 1) ^ 2 * ‖F‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (hc.trans hs).trans ?_
    linarith only [show 0 ≤ ((t : ℝ) + 1)^4 * ‖F‖^2 by positivity]
  refine hb.trans ?_
  rw [faceBudget,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem link_step (hf : F ∈ insideSpace t)
    (h : ((t : ℝ) + 1) ^ 2 * ‖F‖ ≤ shellBound) :
    ∃ A, Supported t A ∧ Represents A F ∧ linkSum t A ≤ linkBudget * ((t : ℝ) + 1) := by
  obtain ⟨A,ha,he,hb⟩ := summable_primitive hf
  refine ⟨A,ha,he,hb.trans ?_⟩
  have hs : spanLength (t+1) ≤ 3 * ((t : ℝ) + 1) := by
    unfold spanLength
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hm : massBound t ≤ 132 * (3 * ((t : ℝ) + 1)) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold spanLength; positivity) hs 3)
      (by norm_num)
  refine (mul_le_mul_of_nonneg_right hm (norm_nonneg F)).trans ?_
  unfold linkBudget
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (t : ℝ) + 1 by positivity)]

/-! ## Sum back down the radii -/

def logarithmic (t : ℕ) := faceBudget * ((Nat.log 2 t : ℝ) + 1)

theorem projected_sum (t : ℕ) (hp : infNormZ4 p.1 ≤ 1) :
    fieldSum t (boxProj t (basis p)) ≤ logarithmic t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 32
    · exact (face_step (initial_norm ht p)).trans
        (le_mul_of_one_le_right (by unfold faceBudget shellBound; positivity)
          (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have hu : t / 2 < t := by omega
    have h := ih _ hu
    have he := field_add t (change t p) (boxProj (t / 2) (basis p))
    rw [field_extend (inside_in (box_mem _ _)) hu.le,
      show change t p + boxProj (t / 2) (basis p) = boxProj t (basis p) by
        unfold change; rw [sub_add_cancel]] at he
    refine he.trans ((add_le_add (face_step (change_norm (by omega) hp)) h).trans_eq ?_)
    unfold logarithmic
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ t by omega)]
    push_cast
    ring

theorem residual_sum (t : ℕ) (hp : infNormZ4 p.1 ≤ 1) :
    fieldSum t (remnant t p) ≤ 1 + logarithmic t := by
  have hm : p ∈ faces (t+1) := face_mem.mpr (hp.trans (by omega))
  have h : fieldSum t (basis p) = 1 := by
    unfold fieldSum
    rw [Finset.sum_eq_single_of_mem p hm]
    · simp [basis_apply]
    intro q _ hq
    simp [basis_apply,hq]
  refine le_trans ?_ (add_le_add h.le (projected_sum _ hp))
  unfold fieldSum
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ ↦ abs_sub (basis p q) (boxProj t (basis p) q)

def linear (t : ℕ) := 3 * linkBudget * ((t : ℝ) + 1)

theorem central (t : ℕ) (hp : infNormZ4 p.1 ≤ 1) :
    ∃ A, Supported t A ∧ Represents A (boxProj t (basis p)) ∧ linkSum t A ≤ linear t := by
  have hn : 0 ≤ linkBudget := by unfold linkBudget shellBound; positivity
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 32
    · obtain ⟨A,ha,hf,hb⟩ := link_step (box_mem _ _) (initial_norm ht p)
      exact ⟨A,ha,hf,hb.trans (mul_le_mul_of_nonneg_right
        (show linkBudget ≤ 3 * linkBudget by linarith only [hn]) (by positivity))⟩
    have hu : t / 2 < t := by omega
    obtain ⟨A,ha,he,hs⟩ := ih _ hu
    obtain ⟨B,hb,hf,hl⟩ := link_step (change_inside t p) (change_norm (by omega) hp)
    refine ⟨B+A,?_,?_,(link_add t B A).trans ?_⟩
    · intro x hx i
      simp [hb x hx i,ha x (hu.trans hx) i]
    · have h := add_forms hf he
      rwa [change,sub_add_cancel] at h
    rw [link_extend ha hu.le]
    refine (add_le_add hl hs).trans ?_
    unfold linear
    have h : 3 * (((t / 2 : ℕ) : ℝ) + 1) ≤ 2 * ((t : ℝ) + 1) := by
      exact_mod_cast (show 3 * (t/2+1) ≤ 2 * (t+1) by omega)
    linarith only [mul_le_mul_of_nonneg_left h hn]

theorem central_combination (t : ℕ) (hp : infNormZ4 p.1 ≤ 1) :
    ∃ A : Pot, (∑ e ∈ edges t, |A e.1 e.2|) ≤ linear t ∧
      boxProj t (basis p) = ∑ e ∈ edges t, A e.1 e.2 • column e.1 e.2 := by
  obtain ⟨A,ha,hf,hb⟩ := central t hp
  exact ⟨A,hb,(curl_eq ha hf).symm⟩

end
end Aperanton.LinearPrimitiveAndLogarithmicMassOfACentralCurlProjection4D
