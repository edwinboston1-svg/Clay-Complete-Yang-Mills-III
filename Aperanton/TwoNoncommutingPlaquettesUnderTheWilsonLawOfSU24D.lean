/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D

/-!
# Two noncommuting holonomies under the four-dimensional Wilson law

The action of a single plaquette on the imaginary quaternions fixes
an axis. Two plaquettes with different axes can control every
direction. Measure their commutator relative to the sum of their
imaginary lengths and the angular step. The quotient bounds from
below the cost of transporting any traceless vector around the two
loops.

At two distinct links, rotate the first holonomy off the center
if necessary. With one holonomy held fixed, rotate the other around
a Pauli axis transverse to it. One of the two choices of sign has
bounded cost in the actual measure. The initial or the rotated pair
pays the full truncated cost. The resulting Wilson integral estimate
allows any nonnegative continuous weight off both links.
-/

namespace Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes (linkMul)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (su2PauliRot)
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (quat_cont)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (basis quat_rot)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)

def bracket (A B : ℍ) := A * B - B * A

/-- Only the action on traceless vectors enters this estimate. -/
theorem two_axes (A B X : ℍ) (hx : X.re = 0) :
    ‖bracket A B‖ * ‖X‖ ≤ ‖A.im‖ * ‖bracket B X‖ + ‖B.im‖ * ‖bracket A X‖ := by
  let Z := A.im * bracket B X - B.im * bracket A X
  let W := bracket A B * X
  have hr : Z.re = 2 * W.re := by simp [Z,W,bracket,hx]; ring
  have hi : Z.im = W.im := by
    apply Quaternion.ext <;> simp [Z,W,bracket,hx] <;> ring
  have he := norm_split Z
  rw [hr,hi] at he
  have hw : ‖W‖ ≤ ‖Z‖ := by
    nlinarith only [norm_split W,he,norm_nonneg Z,sq_nonneg W.re]
  rw [← norm_mul]
  refine hw.trans ((norm_sub_le _ _).trans_eq ?_)
  rw [norm_mul,norm_mul]

theorem turn_axis (A : ℍ) : ∃ i, ‖A.im‖ ≤ ‖bracket A (basis i)‖ := by
  have hs : ‖bracket A (basis 0)‖^2 + ‖bracket A (basis 1)‖^2 +
      ‖bracket A (basis 2)‖^2 = 8 * ‖A.im‖^2 := by
    simp only [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    norm_num [basis,bracket]
    ring
  by_contra! h
  have hl (i : Fin 3) := pow_lt_pow_left₀ (h i) (norm_nonneg _) (by decide : 2 ≠ (0 : ℕ))
  linarith only [hl 0,hl 1,hl 2,hs,sq_nonneg ‖A.im‖]

def spanSize (u : G) := ‖(quat u).im‖

def misalignment (u v : G) := ‖bracket (quat u) (quat v)‖

theorem size_nn (u : G) : 0 ≤ spanSize u := norm_nonneg _

theorem gap_symm (u v : G) : misalignment u v = misalignment v u :=
  norm_sub_rev _ _

theorem size_mul (u v : G) : spanSize (u*v) ≤ spanSize u + spanSize v := by
  have he : quat (u*v) = (quat u).im * quat v + (quat u).re • quat v := by
    rw [quat_mul,← Quaternion.coe_mul_eq_smul,← add_mul,add_comm,Quaternion.re_add_im]
  have h := (projected (quat u)).1.trans_eq (quat_unit u)
  rw [spanSize,he,Quaternion.im_add,Quaternion.im_smul]
  refine (norm_add_le _ _).trans (add_le_add ((projected _).2.trans_eq ?_) ?_)
  · rw [norm_mul,quat_unit,mul_one,spanSize]
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem size_inv (u : G) : spanSize u⁻¹ = spanSize u := by
  rw [spanSize,quat_inv,Quaternion.inv_def,Quaternion.normSq_eq_norm_mul_self,quat_unit,
    one_mul,inv_one,one_smul,Quaternion.im_star,norm_neg,spanSize]

theorem size_rot (i : Fin 3) (a : ℝ) : spanSize (su2PauliRot i a) = |Real.sin a| := by
  have he : (basis i).im = basis i := by fin_cases i <;> rfl
  have hn : ‖basis i‖ = 1 := by
    have h := congrArg norm (TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D.basis_sq i)
    rw [norm_mul,norm_neg,norm_one] at h
    nlinarith only [h,norm_nonneg (basis i)]
  rw [spanSize,quat_rot,Quaternion.im_add,Quaternion.im_smul,Quaternion.im_smul,
    Quaternion.im_one,smul_zero,zero_add,he,norm_smul,Real.norm_eq_abs,hn,mul_one]

theorem hits (u : G) : ∃ i, ∀ a, |Real.sin a| * spanSize u ≤
    misalignment u (su2PauliRot i a) := by
  obtain ⟨i,h⟩ := turn_axis (quat u)
  refine ⟨i,fun a ↦ ?_⟩
  have he : bracket (quat u) (quat (su2PauliRot i a)) =
      Real.sin a • bracket (quat u) (basis i) := by
    rw [quat_rot,bracket,bracket,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
      mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_sub]
    abel
  rw [misalignment,he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem turns (u v w : G) : misalignment u v ≤ misalignment u (v*w) + misalignment u w := by
  have he : bracket (quat u) (quat v) * quat w =
      bracket (quat u) (quat (v*w)) - quat v * bracket (quat u) (quat w) := by
    rw [quat_mul]
    simp only [bracket,mul_sub,sub_mul,mul_assoc]
    abel
  rw [misalignment,← mul_one ‖_‖,← quat_unit w,← norm_mul,he]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul,quat_unit,one_mul]
  rfl

def scale (t : ℝ) := |Real.sin (angle t)|

theorem scale_sq {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 48 * (t+1) * scale t ^ 2 := by
  conv_lhs => rw [← step_eq ht]
  exact mul_le_mul_of_nonneg_left (angle_facts ht (angle_cos ht)).2.1 (by positivity)

theorem scale_pos {t : ℝ} (ht : 0 ≤ t) : 0 < scale t :=
  (angle_facts ht (angle_cos ht)).2.2

def total (t : ℝ) (u v : G) := spanSize u + spanSize v + scale t

def score (t : ℝ) (u v : G) :=
  min (12288 * (t+1) * (misalignment u v / total t u v)^2) 1

theorem total_pos {t : ℝ} (ht : 0 ≤ t) (u v : G) : 0 < total t u v :=
  add_pos_of_nonneg_of_pos (add_nonneg (size_nn u) (size_nn v)) (scale_pos ht)

theorem score_nn {t : ℝ} (ht : 0 ≤ t) (u v : G) : 0 ≤ score t u v :=
  le_min (by positivity) zero_le_one

theorem score_le (t : ℝ) (u v : G) : score t u v ≤ 1 := min_le_right _ _

theorem score_symm (t : ℝ) (u v : G) : score t u v = score t v u := by
  rw [score,score,gap_symm,total,total,add_comm (spanSize u)]

theorem score_cont {t : ℝ} (ht : 0 ≤ t) : Continuous (fun p : G × G ↦ score t p.1 p.2) := by
  have hs : Continuous spanSize := (Quaternion.continuous_im.comp quat_cont).norm
  have h₁ : Continuous (fun p : G × G ↦ quat p.1) := quat_cont.comp continuous_fst
  have h₂ : Continuous (fun p : G × G ↦ quat p.2) := quat_cont.comp continuous_snd
  have h₃ : Continuous (fun p : G × G ↦ misalignment p.1 p.2) :=
    ((h₁.mul h₂).sub (h₂.mul h₁)).norm
  have hd : Continuous (fun p : G × G ↦ total t p.1 p.2) :=
    ((hs.comp continuous_fst).add (hs.comp continuous_snd)).add continuous_const
  exact (continuous_const.mul ((h₃.div hd (fun p ↦ (total_pos ht _ _).ne')).pow 2)).min
    continuous_const

theorem score_full {t : ℝ} (ht : 0 ≤ t) {u v : G}
    (h : scale t * total t u v ≤ 16 * misalignment u v) :
    score t u v = 1 := by
  have hr : scale t / 16 ≤ misalignment u v / total t u v :=
    (le_div_iff₀ (total_pos ht u v)).mpr (by linarith only [h])
  refine min_eq_right ((scale_sq ht).trans ?_)
  have hh := pow_le_pow_left₀ (div_nonneg (scale_pos ht).le (by norm_num)) hr 2
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ t+1 by positivity)]

theorem score_cost {t : ℝ} (ht : 0 ≤ t) (u v : G) (X : ℍ) (hx : X.re = 0) :
    score t u v * ‖X‖^2 ≤ 24576 * (t+1) *
      (‖bracket (quat u) X‖^2 + ‖bracket (quat v) X‖^2) := by
  have ha := total_pos ht u v
  have hu : spanSize u ≤ total t u v := by
    unfold total
    linarith only [size_nn v,scale_pos ht]
  have hv : spanSize v ≤ total t u v := by
    unfold total
    linarith only [size_nn u,scale_pos ht]
  have he : misalignment u v / total t u v * ‖X‖ ≤
      ‖bracket (quat v) X‖ + ‖bracket (quat u) X‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm _ (total t u v),mul_add]
    exact (two_axes _ _ _ hx).trans (add_le_add
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
  have hm : 0 ≤ misalignment u v := norm_nonneg _
  have hg := pow_le_pow_left₀ (mul_nonneg (div_nonneg hm ha.le) (norm_nonneg _)) he 2
  have hg' : (misalignment u v / total t u v * ‖X‖)^2 ≤
      2 * (‖bracket (quat u) X‖^2 + ‖bracket (quat v) X‖^2) := by
    linarith only [hg,sq_nonneg (‖bracket (quat u) X‖ - ‖bracket (quat v) X‖)]
  refine (mul_le_mul_of_nonneg_right (min_le_left
    (12288 * (t+1) * (misalignment u v / total t u v)^2) 1) (sq_nonneg ‖X‖)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hg' (show 0 ≤ t+1 by positivity)]

theorem raise_pair {t : ℝ} (ht : 0 ≤ t) {u v : G}
    (hu : scale t ≤ 2 * spanSize u) (hv : spanSize v ≤ spanSize u) :
    ∃ i, ∀ a, |Real.sin a| = scale t →
      score t u v = 1 ∨ score t u (su2PauliRot i a * v) = 1 := by
  obtain ⟨i,hi⟩ := hits u
  refine ⟨i,fun a ha ↦ ?_⟩
  have hh := (hi a).trans (turns u _ v)
  rw [ha] at hh
  have hm := size_mul (su2PauliRot i a) v
  rw [size_rot,ha] at hm
  have he : total t u v + total t u (su2PauliRot i a * v) ≤ 16 * spanSize u := by
    unfold total
    linarith only [hu,hv,hm,size_nn u]
  by_cases h : scale t * total t u v ≤ 16 * misalignment u v
  · exact Or.inl (score_full ht h)
  exact Or.inr (score_full ht (by
    linarith only [h,hh,mul_le_mul_of_nonneg_left he (scale_pos ht).le]))

variable [∀ i, NeZero (N i)]
local notation "hol" => plaquetteHolonomy4D

def payment (e : Link4D N) (t : ℝ) (U : Ω) (c : Choice) :=
  -1 ≤ linkMulDeltaAction χ t e (turn t c) U

def movedBy (e : Link4D N) (t : ℝ) (U : Ω) (c : Choice) :=
  linkMul e (turn t c) U

theorem stay (e : Link4D N) (t : ℝ) (U : Ω) : payment e t U none := by
  rw [payment,turn,zero_change]
  norm_num

omit [∀ i, NeZero (N i)] in
theorem unmoved (e : Link4D N) (t : ℝ) (U : Ω) : movedBy e t U none = U :=
  zero_move _ _

theorem move_axis (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    (e : Link4D N) (U : Ω) (i : Fin 3) :
    ∃ c : Choice, payment e t U c ∧
      ∃ a, turn t c = su2PauliRot i a ∧ |Real.sin a| = scale t := by
  obtain ⟨a,h,_,h₁,_⟩ := choose_sign hN e U i ht
  rcases h with rfl|rfl
  · exact ⟨some (i,true,false),h₁,_,rfl,rfl⟩
  · exact ⟨some (i,false,false),h₁,-angle t,rfl,by rw [Real.sin_neg,abs_neg,scale]⟩

theorem move_center (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    (p : Plaquette4D N) (U : Ω) :
    ∃ c, payment (pivot p) t U c ∧
      scale t ≤ 2 * spanSize (hol (movedBy (pivot p) t U c) p) := by
  by_cases h : scale t ≤ 2 * spanSize (hol U p)
  · exact ⟨none,stay _ _ _,by rw [unmoved]; exact h⟩
  obtain ⟨c,hc,a,ha,hs⟩ := move_axis hN ht (pivot p) U 0
  have he := size_mul (su2PauliRot 0 a * hol U p) (hol U p)⁻¹
  rw [mul_inv_cancel_right,size_rot,hs,size_inv] at he
  refine ⟨c,hc,?_⟩
  rw [movedBy,ha,pivot_move hN]
  linarith only [he,h]

theorem move_transverse (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    (q : Plaquette4D N) (U : Ω) (u : G) (hu : scale t ≤ 2 * spanSize u)
    (hv : spanSize (hol U q) ≤ spanSize u) :
    ∃ c, payment (pivot q) t U c ∧
      score t u (hol (movedBy (pivot q) t U c) q) = 1 := by
  obtain ⟨i,hi⟩ := raise_pair ht hu hv
  obtain ⟨c,hc,a,ha,hs⟩ := move_axis hN ht (pivot q) U i
  rcases hi a hs with h|h
  · exact ⟨none,stay _ _ _,by rw [unmoved]; exact h⟩
  exact ⟨c,hc,by rw [movedBy,ha,pivot_move hN,h]⟩

def pairScore (p q : Plaquette4D N) (t : ℝ) (U : Ω) :=
  score t (hol U p) (hol U q)

def isolated (p q : Plaquette4D N) :=
  Free (pivot p) (fun U ↦ hol U q) ∧ Free (pivot q) (fun U ↦ hol U p)

theorem attain (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    {p q : Plaquette4D N} (h : isolated p q) (U : Ω) :
    ∃ c, payment (pivot p) t U c ∧
      ∃ d, payment (pivot q) t (movedBy (pivot p) t U c) d ∧
      pairScore p q t (movedBy (pivot q) t (movedBy (pivot p) t U c) d) = 1 := by
  by_cases hp : spanSize (hol U p) ≤ spanSize (hol U q) ∧
      scale t ≤ 2 * spanSize (hol U q)
  · obtain ⟨c,hc,he⟩ := move_transverse hN ht p U (hol U q) hp.2 hp.1
    refine ⟨c,hc,none,stay _ _ _,?_⟩
    rw [unmoved,pairScore,score_symm]
    have hz : hol (movedBy (pivot p) t U c) q = hol U q := h.1 _ _
    rw [hz,he]
  obtain ⟨c,hc,h₁,h₂⟩ : ∃ c, payment (pivot p) t U c ∧
      scale t ≤ 2 * spanSize (hol (movedBy (pivot p) t U c) p) ∧
      spanSize (hol U q) ≤ spanSize (hol (movedBy (pivot p) t U c) p) := by
    by_cases hq : scale t ≤ 2 * spanSize (hol U q)
    · refine ⟨none,stay _ _ _,?_⟩
      rw [unmoved]
      have hlt := lt_of_not_ge (fun he ↦ hp ⟨he,hq⟩)
      exact ⟨by linarith only [hq,hlt],hlt.le⟩
    obtain ⟨c,hc,hc'⟩ := move_center hN ht p U
    exact ⟨c,hc,hc',by linarith only [hc',hq]⟩
  let W := movedBy (pivot p) t U c
  have hz : hol W q = hol U q := h.1 _ _
  obtain ⟨d,hd,he⟩ := move_transverse hN ht q W (hol W p) h₁ (by rw [hz]; exact h₂)
  have hz' : hol (movedBy (pivot q) t W d) p = hol W p := h.2 _ _
  refine ⟨c,hc,d,hd,?_⟩
  change pairScore p q t (movedBy (pivot q) t W d) = 1
  rw [pairScore,hz',he]

omit [∀ i, NeZero (N i)] in
theorem pair_cont {t : ℝ} (ht : 0 ≤ t) (p q : Plaquette4D N) :
    Continuous (pairScore p q t) :=
  (score_cont ht).comp (f := fun U : Ω ↦ (hol U p,hol U q))
    ((continuous_plaquetteHolonomy4D G p).prodMk (continuous_plaquetteHolonomy4D G q))

def average (e : Link4D N) (t : ℝ) (H : Ω → ℝ) (U : Ω) :=
  ∑ c, translated t e H c U

theorem average_cont (e : Link4D N) (t : ℝ) {H : Ω → ℝ} (hH : Continuous H) :
    Continuous (average e t H) :=
  continuous_finsetSum _ fun c _ ↦ translated_cont t e hH c

theorem average_nn (e : Link4D N) (t : ℝ) {H : Ω → ℝ} (hH : ∀ U, 0 ≤ H U) (U : Ω) :
    0 ≤ average e t H U :=
  sum_nonneg fun _ _ ↦ mul_nonneg (hH _) (Real.exp_pos _).le

theorem paid {e : Link4D N} {t : ℝ} {U : Ω} {c : Choice} (hp : payment e t U c)
    {H : Ω → ℝ} (hH : ∀ W, 0 ≤ H W) :
    H (movedBy e t U c) * (1/3) ≤ average e t H U := by
  have he : 1 / 3 ≤ Real.exp (linkMulDeltaAction χ t e (turn t c) U) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hp)
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  exact (mul_le_mul_of_nonneg_left he (hH _)).trans
    (single_le_sum (f := fun d ↦ translated t e H d U)
      (fun _ _ ↦ mul_nonneg (hH _) (Real.exp_pos _).le) (mem_univ c))

def rebate (p q : Plaquette4D N) (t : ℝ) (F : Ω → ℝ) (U : Ω) :=
  F U - F U * Real.exp (-pairScore p q t U)

omit [∀ i, NeZero (N i)] in
theorem rebate_nn {t : ℝ} (ht : 0 ≤ t) (p q : Plaquette4D N)
    {F : Ω → ℝ} (hf : ∀ U, 0 ≤ F U) (U : Ω) : 0 ≤ rebate p q t F U := by
  rw [rebate,← mul_one_sub]
  exact mul_nonneg (hf U) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (score_nn ht _ _))))

theorem pair_point (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    {p q : Plaquette4D N} (h : isolated p q) {F : Ω → ℝ} (hp : Free (pivot p) F)
    (hq : Free (pivot q) F) (hf : ∀ U, 0 ≤ F U) (U : Ω) :
    (1/18) * F U ≤ average (pivot p) t (average (pivot q) t (rebate p q t F)) U := by
  obtain ⟨c,hc,d,hd,he⟩ := attain hN ht h U
  have hn := rebate_nn ht p q hf
  have h₁ := paid hd hn
  have h₂ := paid hc (average_nn (pivot q) t hn)
  rw [rebate,he] at h₁
  have hfree : F (movedBy (pivot q) t (movedBy (pivot p) t U c) d) = F U := by
    rw [movedBy,hq,movedBy,hp]
  rw [hfree] at h₁
  have he' : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he' (hf U)]

theorem pair_integral (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    {p q : Plaquette4D N} (h : isolated p q) {F : Ω → ℝ} (hp : Free (pivot p) F)
    (hq : Free (pivot q) F) (hf : ∀ U, 0 ≤ F U) (hc : Continuous F) :
    E t N (fun U ↦ F U * Real.exp (-pairScore p q t U)) ≤ 3041/3042 * E t N F := by
  have hm : Continuous (fun U ↦ F U * Real.exp (-pairScore p q t U)) :=
    hc.mul (Real.continuous_exp.comp (pair_cont ht p q).neg)
  have hr : Continuous (rebate p q t F) := hc.sub hm
  have hq' := average_cont (pivot q) t hr
  have hχ := continuous_charPlaq G su2FundRep
  have hi := ymExpect4D_mono G hχ t N (F := fun U ↦ 1/18 * F U)
    (continuous_const.mul hc) (average_cont (pivot p) t hq') (pair_point hN ht h hp hq hf)
  have h₁ : E t N (average (pivot p) t (average (pivot q) t (rebate p q t F))) =
      13 * E t N (average (pivot q) t (rebate p q t F)) := translated_sum t (pivot p) hq'
  have h₂ : E t N (average (pivot q) t (rebate p q t F)) =
      13 * E t N (rebate p q t F) := translated_sum t (pivot q) hr
  rw [ymExpect4D_const_mul,h₁,h₂] at hi
  unfold rebate at hi
  rw [ymExpect4D_sub G hχ t N hc hm] at hi
  linarith only [hi]

variable {ι : Type*}

/-- Each of the two first links is absent from every other pair. -/
def privatePair (s : Finset ι) (p q : ι → Plaquette4D N) :=
  ∀ i ∈ s, isolated (p i) (q i) ∧ ∀ j ∈ s, i ≠ j →
    (p j ∉ linkStaplePlaquettes N (pivot (p i)) ∧ q j ∉ linkStaplePlaquettes N (pivot (p i))) ∧
    (p j ∉ linkStaplePlaquettes N (pivot (q i)) ∧ q j ∉ linkStaplePlaquettes N (pivot (q i)))

theorem pair_family (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    {s : Finset ι} {p q : ι → Plaquette4D N} (hs : privatePair s p q) :
    E t N (fun U ↦ ∏ i ∈ s, Real.exp (-pairScore (p i) (q i) t U)) ≤
      (3041/3042 : ℝ)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [prod_empty,card_empty,pow_zero] using
      (ymExpect4D_one G (continuous_charPlaq G su2FundRep) t N).le
  | @insert i s hi ih =>
    have hsub : s ⊆ insert i s := subset_insert _ _
    have h' := hs i (mem_insert_self _ _)
    have hs' : privatePair s p q := fun j hj ↦
      ⟨(hs j (hsub hj)).1,fun k hk ↦ (hs j (hsub hj)).2 k (hsub hk)⟩
    let F : Ω → ℝ := fun U ↦ ∏ j ∈ s, Real.exp (-pairScore (p j) (q j) t U)
    have both (e : Link4D N) (he : ∀ j ∈ s, i ≠ j →
        p j ∉ linkStaplePlaquettes N e ∧ q j ∉ linkStaplePlaquettes N e) : Free e F := by
      intro g U
      refine prod_congr rfl fun j hj ↦ ?_
      obtain ⟨hp,hq⟩ := he j hj (fun h ↦ hi (h.symm ▸ hj))
      have hp' : hol (linkMul e g U) (p j) = hol U (p j) := free_hol e hp g U
      have hq' : hol (linkMul e g U) (q j) = hol U (q j) := free_hol e hq g U
      rw [pairScore,hp',hq',pairScore]
    have hp := both (pivot (p i)) (fun j hj h ↦ (h'.2 j (hsub hj) h).1)
    have hq := both (pivot (q i)) (fun j hj h ↦ (h'.2 j (hsub hj) h).2)
    have hf : ∀ U, 0 ≤ F U := fun _ ↦ prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hc : Continuous F := continuous_finsetProd _ fun j _ ↦
      Real.continuous_exp.comp (pair_cont ht (p j) (q j)).neg
    have h := pair_integral hN ht h'.1 hp hq hf hc
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    simp_rw [mul_comm (Real.exp (-pairScore (p i) (q i) t _))]
    exact h.trans (mul_le_mul_of_nonneg_left (ih hs') (by norm_num))

theorem pair_exponential (hN : ∀ j, 2 ≤ N j) {t : ℝ} (ht : 0 ≤ t)
    {s : Finset ι} {p q : ι → Plaquette4D N} (hs : privatePair s p q) :
    E t N (fun U ↦ Real.exp (-(∑ i ∈ s, pairScore (p i) (q i) t U))) ≤
      Real.exp (-(s.card : ℝ) / 3042) := by
  have hu : 3041 / 3042 ≤ Real.exp (-(1 : ℝ) / 3042) := by
    linarith only [Real.add_one_le_exp (-(1 : ℝ) / 3042)]
  simp_rw [← sum_neg_distrib,Real.exp_sum]
  refine le_trans (pair_family hN ht hs) ?_
  have h := pow_le_pow_left₀ (by norm_num) hu s.card
  rw [← Real.exp_nat_mul] at h
  convert h using 2
  ring

end
end Aperanton.TwoNoncommutingPlaquettesUnderTheWilsonLawOfSU24D
