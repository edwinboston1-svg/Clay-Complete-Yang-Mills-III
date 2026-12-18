/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.WeakCouplingFloor4D
import Aperanton.SwapDefectAnalytic4D

/-!
# Lower bounds for the SU(2) Wilson action variance and endpoint tangent errors
-/

/-!
## Finite link rotations and the Wilson action variance on SU(2)

A pair of opposite link rotations tests fluctuations of the total action.
The second moment of each likelihood ratio is bounded by comparing two
copies of the shift with a single shift through twice the angle.
-/

set_option autoImplicit false
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D Aperanton.LinkForceSchwingerDyson4D
open Filter Set Topology MeasureTheory

namespace Aperanton.SU2RotationVariance
noncomputable section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

abbrev s := charPlaq SU2Group su2FundRep
abbrev field (N : Fin 4 → ℕ) := Link4D N → SU2Group
abbrev av (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] := ymExpect4D SU2Group s β N

lemma cs : Continuous s := continuous_charPlaq SU2Group su2FundRep

def turn (e : Link4D N) (θ : ℝ) (U : field N) := linkMul e (su2DiagRot θ) U

def ratio (β : ℝ) (e : Link4D N) (θ : ℝ) (U : field N) :=
  Real.exp (linkMulDeltaAction s β e (su2DiagRot θ) U)

def test (β θ : ℝ) (e : Link4D N) (U : field N) :=
  2 - (ratio β e θ U + ratio β e (-θ) U)

lemma av_add (β : ℝ) {X Y : field N → ℝ} (hx : Continuous X) (hy : Continuous Y) :
    av β N (fun U ↦ X U + Y U) = av β N X + av β N Y :=
  ymExpect4D_add SU2Group cs β N hx hy

lemma av_sub (β : ℝ) {X Y : field N → ℝ} (hx : Continuous X) (hy : Continuous Y) :
    av β N (fun U ↦ X U - Y U) = av β N X - av β N Y :=
  ymExpect4D_sub SU2Group cs β N hx hy

lemma av_mul (β a : ℝ) (X : field N → ℝ) :
    av β N (fun U ↦ a * X U) = a * av β N X :=
  ymExpect4D_const_mul SU2Group s β N a X

lemma av_const (β a : ℝ) : av β N (fun _ ↦ a) = a := ymExpect4D_const SU2Group cs β N a

lemma av_sum (β : ℝ) {ι : Type*} [Fintype ι] (X : ι → field N → ℝ)
    (hx : ∀ i, Continuous (X i)) :
    av β N (fun U ↦ ∑ i, X i U) = ∑ i, av β N (X i) :=
  Peristrophe.ymExpect4D_sum cs β Finset.univ X (fun i _ ↦ hx i)

lemma av_mono (β : ℝ) {X Y : field N → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hle : ∀ U, X U ≤ Y U) : av β N X ≤ av β N Y :=
  ymExpect4D_mono SU2Group cs β N hx hy hle

omit [∀ μ, NeZero (N μ)] in
lemma ct (e : Link4D N) (θ : ℝ) : Continuous (turn e θ) :=
  continuous_linkMul_config e _

lemma cr (β : ℝ) (e : Link4D N) (θ : ℝ) : Continuous (ratio β e θ) :=
  Real.continuous_exp.comp (continuous_linkMulDeltaAction_config cs β e _)

lemma cq (β θ : ℝ) (e : Link4D N) : Continuous (test β θ e) :=
  continuous_const.sub ((cr β e θ).add (cr β e (-θ)))

omit [∀ μ, NeZero (N μ)] in
lemma turn_back (e : Link4D N) (θ : ℝ) (U : field N) :
    turn e (-θ) (turn e θ U) = U := by
  rw [turn, turn, linkMul_linkMul, su2DiagRot_mul, neg_add_cancel, su2DiagRot_zero]
  funext f
  by_cases he : f = e <;> simp [linkMul, he]

lemma back_integral (β θ : ℝ) (e : Link4D N) {X : field N → ℝ} (hx : Continuous X) :
    av β N (fun U ↦ X U * ratio β e θ U) =
      av β N (fun U ↦ X (turn e (-θ) U)) := by
  have h := (ymExpect4D_linkMul_schwingerDyson SU2Group cs β e (su2DiagRot θ)
    (F := fun U ↦ X (turn e (-θ) U)) (hx.comp (ct e (-θ)))).1
  change av β N (fun U ↦ X (turn e (-θ) (turn e θ U)) * ratio β e θ U) = _ at h
  simp_rw [turn_back] at h
  exact h

lemma ratio_mean (β θ : ℝ) (e : Link4D N) : av β N (ratio β e θ) = 1 :=
  (ymExpect4D_linkMul_schwingerDyson SU2Group cs β e (su2DiagRot θ)
    (F := fun _ ↦ (1:ℝ)) continuous_const).2.2

lemma test_pair (β θ : ℝ) (e : Link4D N) {X : field N → ℝ} (hx : Continuous X) :
    av β N (fun U ↦ X U * test β θ e U) =
      av β N (fun U ↦ 2*X U - (X (turn e (-θ) U) + X (turn e θ U))) := by
  have he : (fun U ↦ X U * test β θ e U) =
      (fun U ↦ 2 * X U - (X U * ratio β e θ U + X U * ratio β e (-θ) U)) := by
    funext U
    unfold test
    ring
  have h2 : Continuous (fun U ↦ 2 * X U) := continuous_const.mul hx
  have hp : Continuous (fun U ↦ X U * ratio β e θ U) := hx.mul (cr β e θ)
  have hm : Continuous (fun U ↦ X U * ratio β e (-θ) U) := hx.mul (cr β e (-θ))
  have hf : Continuous (fun U ↦ X (turn e θ U)) := hx.comp (ct e θ)
  have hb : Continuous (fun U ↦ X (turn e (-θ) U)) := hx.comp (ct e (-θ))
  rw [he, av_sub β h2 (Y := fun U ↦ X U * ratio β e θ U + X U * ratio β e (-θ) U) (hp.add hm),
    av_add β hp hm, back_integral β θ e hx, back_integral β (-θ) e hx, neg_neg,
    av_sub β h2 (Y := fun U ↦ X (turn e (-θ) U) + X (turn e θ U)) (hb.add hf),
    av_add β hb hf]

lemma action_turn (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) (θ : ℝ) (U : field N) :
    plaqSum s (turn e θ U) - plaqSum s U =
      (Real.cos θ - 1) * stapleSum e U - Real.sin θ * linkForce e U := by
  have h := wilsonBoltzmann4D_linkMul_eq s (1:ℝ) e (su2DiagRot θ) U
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add,
    Real.exp_injective.eq_iff, one_mul, one_mul, linkMulDeltaAction, one_mul,
    Finset.sum_sub_distrib] at h
  change plaqSum s (turn e θ U) = plaqSum s U +
    (stapleSum e (linkMul e (su2DiagRot θ) U) - stapleSum e U) at h
  rw [stapleSum_rot hN e U θ] at h
  linarith

lemma symmetric_turn (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) (θ : ℝ) (U : field N) :
    2*plaqSum s U - (plaqSum s (turn e (-θ) U) + plaqSum s (turn e θ U)) =
      2*(1 - Real.cos θ) * stapleSum e U := by
  have h := action_turn hN e (-θ) U
  rw [Real.cos_neg, Real.sin_neg] at h
  linarith only [h,action_turn hN e θ U]

lemma ratio_formula (β θ : ℝ) (e : Link4D N) (U : field N) :
    ratio β e θ U = Real.exp (β * (plaqSum s (turn e θ U) - plaqSum s U)) := by
  have h := wilsonBoltzmann4D_linkMul_eq s β e (su2DiagRot θ) U
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add,
    Real.exp_injective.eq_iff] at h
  change β * plaqSum s (turn e θ U) = β * plaqSum s U + _ at h
  rw [ratio, Real.exp_injective.eq_iff]
  linarith

lemma doubled_bound (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β θ : ℝ}
    (hb : 0 ≤ β) (hθ : 24 * β * (1 - Real.cos θ) ≤ 1) (e : Link4D N) (U : field N) :
    (ratio β e θ U)^2 ≤ Real.exp 1 * ratio β e (θ + θ) U := by
  have h := symmetric_turn hN e θ (turn e θ U)
  rw [turn_back, show turn e θ (turn e θ U) = turn e (θ+θ) U by
    unfold turn; rw [linkMul_linkMul, su2DiagRot_mul]] at h
  have hh : 2 * plaqSum s (turn e θ U) - (plaqSum s U + plaqSum s (turn e (θ+θ) U))
      ≤ 24 * (1 - Real.cos θ) := by
    rw [h]
    have hx := (abs_le.mp (abs_stapleSum_le hN e (turn e θ U))).2
    nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (Real.cos_le_one θ))]
  rw [ratio_formula, ratio_formula, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hθ,mul_le_mul_of_nonneg_left hh hb]

lemma ratio_sq_mean (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β θ : ℝ}
    (hb : 0 ≤ β) (hθ : 24 * β * (1 - Real.cos θ) ≤ 1) (e : Link4D N) :
    av β N (fun U ↦ (ratio β e θ U)^2) ≤ 3 := by
  have h := av_mono β ((cr β e θ).pow 2) (continuous_const.mul (cr β e (θ+θ)))
    (doubled_bound hN hb hθ e)
  change av β N (fun U ↦ (ratio β e θ U)^2) ≤
    av β N (fun U ↦ Real.exp 1 * ratio β e (θ+θ) U) at h
  rw [av_mul, ratio_mean, mul_one] at h
  exact h.trans (by linarith [Real.exp_one_lt_d9])

#print axioms test_pair
#print axioms symmetric_turn
#print axioms ratio_sq_mean
end
end Aperanton.SU2RotationVariance

/-! ## Finite range of the rotation tests under the interacting Wilson law -/
set_option autoImplicit false
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D Aperanton.LinkForceSchwingerDyson4D
open Filter Set Topology MeasureTheory

namespace Aperanton.SU2RotationVariance
noncomputable section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma test_sq_mean (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β θ : ℝ}
    (hb : 0 ≤ β) (hθ : 24 * β * (1 - Real.cos θ) ≤ 1) (e : Link4D N) :
    av β N (fun U ↦ (test β θ e U)^2) ≤ 8 := by
  let X := ratio β e θ
  let Y := ratio β e (-θ)
  have hx : Continuous X := cr β e θ
  have hy : Continuous Y := cr β e (-θ)
  have h := av_mono β (X := fun U ↦ (test β θ e U)^2)
    (Y := fun U ↦ (4 - 4 * (X U + Y U)) + 2 * ((X U)^2 + (Y U)^2)) ((cq β θ e).pow 2)
    ((continuous_const.sub (continuous_const.mul (hx.add hy))).add
      (continuous_const.mul ((hx.pow 2).add (hy.pow 2))))
    (fun U ↦ by
      change (2 - (X U + Y U))^2 ≤ _
      nlinarith only [sq_nonneg (X U - Y U)])
  have hsum : Continuous (fun U ↦ X U + Y U) := hx.add hy
  have hsq : Continuous (fun U ↦ (X U)^2 + (Y U)^2) := (hx.pow 2).add (hy.pow 2)
  have h₁ : Continuous (fun U ↦ (4:ℝ) - 4*(X U + Y U)) :=
    continuous_const.sub (continuous_const.mul hsum)
  have h₂ : Continuous (fun U ↦ (2:ℝ) * ((X U)^2 + (Y U)^2)) := continuous_const.mul hsq
  rw [av_add β h₁ h₂, av_sub β (continuous_const (y := (4:ℝ)))
      (show Continuous fun U ↦ (4:ℝ)*(X U + Y U) from continuous_const.mul hsum),
    av_const, av_mul, av_mul, av_add β hx hy,
    av_add β (show Continuous fun U ↦ (X U)^2 from hx.pow 2)
      (show Continuous fun U ↦ (Y U)^2 from hy.pow 2)] at h
  have ht : 24 * β * (1 - Real.cos (-θ)) ≤ 1 := by rw [Real.cos_neg]; exact hθ
  unfold X Y at h
  rw [ratio_mean, ratio_mean] at h
  linarith only [h, ratio_sq_mean hN hb hθ e, ratio_sq_mean hN hb ht e]

lemma test_product_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β θ : ℝ}
    (hb : 0 ≤ β) (hθ : 24 * β * (1 - Real.cos θ) ≤ 1) (e f : Link4D N) :
    av β N (fun U ↦ test β θ f U * test β θ e U) ≤ 8 := by
  have hx := cq β θ f
  have hy := cq β θ e
  have h := av_mono β (X := fun U ↦ (2:ℝ) * (test β θ f U * test β θ e U))
    (Y := fun U ↦ (test β θ f U)^2 + (test β θ e U)^2)
    (continuous_const.mul (hx.mul hy)) ((hx.pow 2).add (hy.pow 2))
    (fun U ↦ by nlinarith only [sq_nonneg (test β θ f U - test β θ e U)])
  rw [av_mul, av_add β (show Continuous fun U ↦ (test β θ f U)^2 from hx.pow 2)
      (show Continuous fun U ↦ (test β θ e U)^2 from hy.pow 2)] at h
  linarith only [h, test_sq_mean hN hb hθ e, test_sq_mean hN hb hθ f]

def nearby (e : Link4D N) := (linkStaplePlaquettes N e).biUnion plaqBoundary

lemma nearby_card (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) : (nearby e).card ≤ 24 := by
  unfold nearby
  refine Finset.card_biUnion_le.trans ?_
  have h4 (p : Plaquette4D N) : (plaqBoundary p).card = 4 := by
    have h := sum_plaqBoundary hN p 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one] at h
    exact_mod_cast h
  simp [h4, card_linkStaplePlaquettes hN e]

omit [∀ μ, NeZero (N μ)] in
lemma turn_comm (e f : Link4D N) (t u : ℝ) (U : field N) :
    turn f u (turn e t U) = turn e t (turn f u U) := by
  by_cases h : e = f
  · subst f
    unfold turn
    rw [linkMul_linkMul, linkMul_linkMul, su2DiagRot_mul, su2DiagRot_mul, add_comm u t]
  · funext a
    by_cases ha : a = e
    · subst a
      simp [turn, linkMul, h]
    · by_cases hb : a = f
      · subst a; simp [turn, linkMul, ha]
      · simp [turn, linkMul, ha, hb]

set_option maxHeartbeats 900000 in
-- the unfolding of the ratio into the action differences over the staple plaquettes is slow
lemma ratio_far {e f : Link4D N} (hf : f ∉ nearby e) (β θ u : ℝ) (U : field N) :
    ratio β f θ (turn e u U) = ratio β f θ U := by
  have ho (p : Plaquette4D N) (hp : p ∈ linkStaplePlaquettes N f) :
      p ∉ linkStaplePlaquettes N e :=
    fun he ↦ hf (Finset.mem_biUnion.mpr ⟨p,he,(mem_linkStaplePlaquettes_iff f p).mp hp⟩)
  unfold ratio linkMulDeltaAction
  refine congrArg Real.exp (congrArg (fun z : ℝ ↦ β * z) ?_)
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  change s (plaquetteHolonomy4D (turn f θ (turn e u U)) p) -
    s (plaquetteHolonomy4D (turn e u U) p) = _
  rw [turn_comm e f u θ U]
  exact congrArg₂ (fun x y ↦ s x - s y)
    (plaquetteHolonomy4D_linkMul_of_not_mem_staple e (su2DiagRot u) (turn f θ U) (ho p hp))
    (plaquetteHolonomy4D_linkMul_of_not_mem_staple e (su2DiagRot u) U (ho p hp))

lemma test_product_far {e f : Link4D N} (hf : f ∉ nearby e) (β θ : ℝ) :
    av β N (fun U ↦ test β θ f U * test β θ e U) = 0 := by
  have hi (u : ℝ) (U : field N) : test β θ f (turn e u U) = test β θ f U := by
    unfold test
    rw [ratio_far hf, ratio_far hf]
  rw [test_pair β θ e (cq β θ f)]
  simp_rw [hi, ← two_mul, sub_self]
  exact av_const _ _

def total (β θ : ℝ) (U : field N) := ∑ e, test β θ e U

lemma total_cont (β θ : ℝ) : Continuous (total (N := N) β θ) :=
  continuous_finsetSum _ (fun e _ ↦ cq β θ e)

theorem total_second (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β θ : ℝ}
    (hb : 0 ≤ β) (hθ : 24 * β * (1 - Real.cos θ) ≤ 1) :
    av β N (fun U ↦ (total β θ U)^2) ≤ 192 * (Fintype.card (Link4D N) : ℝ) := by
  have hrow (e : Link4D N) : av β N (fun U ↦ total β θ U * test β θ e U) ≤ 192 := by
    simp_rw [total, Finset.sum_mul]
    rw [av_sum β (fun (f : Link4D N) U ↦ test β θ f U * test β θ e U)
      (fun f ↦ (cq β θ f).mul (cq β θ e))]
    rw [← Finset.sum_subset (Finset.subset_univ (nearby e))
      (fun f _ hf ↦ test_product_far hf β θ)]
    calc
      _ ≤ ∑ _f ∈ nearby e, (8 : ℝ) := Finset.sum_le_sum fun f _ ↦ test_product_le hN hb hθ e f
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hn : ((nearby e).card : ℝ) ≤ 24 := by exact_mod_cast nearby_card hN e
        linarith
  have he (U : field N) : (total β θ U)^2 = ∑ e, total β θ U * test β θ e U := by
    rw [sq, ← Finset.mul_sum]; rfl
  simp_rw [he]
  rw [av_sum β (fun (e : Link4D N) U ↦ total β θ U * test β θ e U)
    (fun e ↦ (total_cont β θ).mul (cq β θ e))]
  calc
    _ ≤ ∑ _e : Link4D N, (192:ℝ) := Finset.sum_le_sum fun e _ ↦ hrow e
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

#print axioms test_product_far
#print axioms total_second
end
end Aperanton.SU2RotationVariance

/-!
## A lower bound proportional to the four-volume divided by β²

The loss in the mean action under an opposite rotation pair is proportional
to the local staple sum. Its sum over all links counts every plaquette four
times. The test has second moment at most 768 times the four-volume.
-/

set_option autoImplicit false
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D Aperanton.LinkForceSchwingerDyson4D
open Filter Set Topology MeasureTheory

namespace Aperanton.SU2RotationVariance
noncomputable section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

abbrev sites (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] := (Fintype.card (Site4D N) : ℝ)

lemma cp : Continuous (plaqSum s : field N → ℝ) := continuous_plaqSum cs

lemma action_test_pair (hN : ∀ μ : Fin 4, 2 ≤ N μ) (β θ m : ℝ) (e : Link4D N) :
    av β N (fun U ↦ (plaqSum s U - m) * test β θ e U) =
      2 * (1 - Real.cos θ) * av β N (stapleSum e) := by
  rw [test_pair β θ e (X := fun U ↦ plaqSum s U - m) (cp.sub continuous_const)]
  have he (U : field N) :
      2 * (plaqSum s U - m) - ((plaqSum s (turn e (-θ) U) - m) + (plaqSum s (turn e θ U) - m)) =
        2 * (1 - Real.cos θ) * stapleSum e U := by
    linarith only [symmetric_turn hN e θ U]
  simp_rw [he]
  exact av_mul _ _ _

theorem action_total_pair (hN : ∀ μ : Fin 4, 2 ≤ N μ) (β θ m : ℝ) :
    av β N (fun U ↦ (plaqSum s U - m) * total β θ U) =
      8 * (1 - Real.cos θ) * av β N (plaqSum s) := by
  simp_rw [total, Finset.mul_sum]
  rw [av_sum β (fun (e : Link4D N) U ↦ (plaqSum s U - m) * test β θ e U)
    (fun e ↦ (cp.sub continuous_const).mul (cq β θ e))]
  simp_rw [action_test_pair hN]
  rw [← Finset.mul_sum, ← av_sum β (fun (e : Link4D N) ↦ stapleSum e) continuous_stapleSum]
  have he (U : field N) : (∑ e : Link4D N, stapleSum e U) = 4 * plaqSum s U :=
    sum_staple_eq_four_mul hN (fun p ↦ s (plaquetteHolonomy4D U p))
  simp_rw [he]
  rw [av_mul]
  ring

lemma av_centered_sq (β : ℝ) :
    av β N (fun U ↦ (plaqSum s U - av β N (plaqSum s))^2) = actionVariance s β N := by
  let m := av β N (plaqSum s)
  have he (U : field N) : (plaqSum s U - m)^2 = (plaqSum s U)^2 - 2*m*plaqSum s U + m^2 :=
    by ring
  change av β N (fun U ↦ (plaqSum s U - m)^2) = _
  have hs : Continuous (fun U : field N ↦ (plaqSum s U)^2) := cp.pow 2
  have hm : Continuous (fun U : field N ↦ 2*m*plaqSum s U) := continuous_const.mul cp
  have hd : Continuous (fun U : field N ↦ (plaqSum s U)^2 - 2*m*plaqSum s U) := hs.sub hm
  simp_rw [he]
  rw [av_add β hd continuous_const, av_sub β hs hm, av_mul, av_const]
  unfold actionVariance m av
  ring

lemma square_test (β a : ℝ) {X Y : field N → ℝ} (hx : Continuous X) (hy : Continuous Y) :
    2*a * av β N (fun U ↦ X U * Y U) ≤
      a^2 * av β N (fun U ↦ (X U)^2) + av β N (fun U ↦ (Y U)^2) := by
  have hs : Continuous (fun U ↦ a^2 * (X U)^2) := continuous_const.mul (hx.pow 2)
  have ht : Continuous (fun U ↦ (Y U)^2) := hy.pow 2
  have h := av_mono β (X := fun U ↦ 2*a * (X U * Y U))
    (Y := fun U ↦ a^2 * (X U)^2 + (Y U)^2)
    (continuous_const.mul (hx.mul hy)) (hs.add ht)
    (fun U ↦ by nlinarith only [sq_nonneg (a * X U - Y U)])
  rw [av_mul, av_add β hs ht, av_mul] at h
  exact h

lemma choose_angle {β : ℝ} (hb : 1 ≤ β) :
    ∃ θ : ℝ, 24 * β * (1 - Real.cos θ) = 1 := by
  have hpos : 0 < 24 * β := by linarith
  have h1 : 0 ≤ 1 / (24 * β) := by positivity
  have h2 : 1 / (24 * β) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  refine ⟨Real.arccos (1 - 1 / (24 * β)), ?_⟩
  rw [Real.cos_arccos (by linarith) (by linarith)]
  field_simp
  ring

/-- Quantitative form at every coupling where the action averages at least
one per plaquette. The threshold in the next theorem is independent of N. -/
theorem variance_lower_of_mean (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β : ℝ}
    (hb : 1 ≤ β) (hmean : 6 * sites N ≤ av β N (plaqSum s)) :
    sites N ≤ 192 * β^2 * actionVariance s β N := by
  obtain ⟨θ,hθ⟩ := choose_angle hb
  have he := square_test β (384*β) (X := fun U : field N ↦ plaqSum s U - av β N (plaqSum s))
    (Y := total β θ) (cp.sub continuous_const) (total_cont β θ)
  rw [action_total_pair hN, av_centered_sq] at he
  have hlink : (Fintype.card (Link4D N) : ℝ) = 4 * sites N := by
    rw [sites, card_link4D, card_site4D]
    push_cast
    rfl
  have ht := total_second hN (by linarith : 0 ≤ β) hθ.le
  rw [hlink] at ht
  have hk := congrArg (fun z : ℝ ↦ z * av β N (plaqSum s)) hθ
  linarith only [he, ht, hk, hmean]

/-- Uniform in the periodic side lengths. The threshold uses only the
small-ball lower bound of WeakCouplingFloor4D for the fundamental character. -/
theorem variance_lower :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ β : ℝ, b ≤ β →
      ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (∀ μ : Fin 4, 2 ≤ N μ) →
        sites N ≤ 192 * β^2 * actionVariance s β N := by
  have h1 : s 1 = 2 := by
    unfold s charPlaq ContUnitaryRep.char
    rw [su2FundRep.ρ_one, Matrix.trace_one]
    simp
  have hmax (g : SU2Group) : s g ≤ s 1 := by
    rw [h1]; exact (abs_le.mp (su2_abs_charPlaq_le_two g)).2
  obtain ⟨b,_,h⟩ := WeakCouplingFloor4D.plaquette_floor_uniform cs hmax (ε := 1) one_pos
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  intro β hβ N _ hN
  apply variance_lower_of_mean hN ((le_max_left _ _).trans hβ)
  have hf := h β ((le_max_right _ _).trans hβ) N
  rw [h1, show (2:ℝ)-1 = 1 by norm_num, one_mul, card_plaquette4D,
    Nat.cast_mul, Nat.cast_ofNat] at hf
  rw [sites, card_site4D]
  exact hf

#print axioms action_total_pair
#print axioms variance_lower_of_mean
#print axioms variance_lower
end
end Aperanton.SU2RotationVariance

/-! ## Quantitative separation of both Wilson endpoint tangents -/

set_option autoImplicit false
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D Aperanton.LinkForceSchwingerDyson4D
open Filter Set Topology MeasureTheory

namespace Aperanton.SU2RotationVariance
noncomputable section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma tangent_separation (z m v : ℝ → ℝ)
    (hz : ∀ t, HasDerivAt z (m t) t) (hm : ∀ t, HasDerivAt m (v t) t)
    {y h K : ℝ} (hh : 0 < h) (hv : ∀ t ∈ Icc y (y + h), K ≤ v t) :
    h * m y + K / 2 * h^2 ≤ z (y+h) - z y ∧
    z (y+h) - z y ≤ h * m (y+h) - K / 2 * h^2 := by
  let f := fun a t ↦ z t + (a-t)*m t + K/2 * (a-t)^2
  let g := fun (a t : ℝ) ↦ (a-t) * (v t - K)
  have hd (a t : ℝ) : HasDerivAt (f a) (g a t) t := by
    have ha : HasDerivAt (fun u : ℝ ↦ a-u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub a
    exact ((hz t |>.add (ha.mul (hm t))).add ((ha.pow 2).const_mul (K/2))).congr_deriv
      (by dsimp [g]; ring)
  have hstep (a : ℝ) : ∃ r ∈ Ioo y (y+h), f a (y+h) - f a y = g a r * h := by
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (f a) (g a) (lt_add_of_pos_right y hh)
      (fun t _ ↦ (hd a t).continuousAt.continuousWithinAt) (fun t _ ↦ hd a t)
    rw [add_sub_cancel_left] at he
    exact ⟨r,hr,(eq_div_iff hh.ne').mp he |>.symm⟩
  constructor
  · obtain ⟨r,hr,he⟩ := hstep (y+h)
    have hp : 0 ≤ g (y+h) r * h :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le)
        (sub_nonneg.mpr (hv r ⟨hr.1.le,hr.2.le⟩))) hh.le
    have he' := hp.trans he.ge
    unfold f at he'
    linarith only [he']
  · obtain ⟨r,hr,he⟩ := hstep y
    have hp : g y r * h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1.le)
        (sub_nonneg.mpr (hv r ⟨hr.1.le,hr.2.le⟩))) hh.le
    have he' := he.le.trans hp
    unfold f at he'
    linarith only [he']

def logZ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (t : ℝ) :=
  Real.log (wilsonPartition4D SU2Group s t N)

def mean (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (t : ℝ) := av t N (plaqSum s)

def penalty (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (y h : ℝ) :=
  sites N / (192 * (y+h)^2) / 2 * h^2

/-- Both endpoint tangents miss the log ratio by at least the displayed
volume term. The threshold b is uniform in the box and in the increment h. -/
theorem su2_tangent_separation :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ y h : ℝ, b ≤ y → 0 < h →
      ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (∀ μ : Fin 4, 2 ≤ N μ) →
      h * mean N y + penalty N y h ≤ logZ N (y+h) - logZ N y ∧
      logZ N (y+h) - logZ N y ≤ h * mean N (y+h) - penalty N y h := by
  obtain ⟨b,hb,h⟩ := variance_lower
  refine ⟨b,hb,?_⟩
  intro y u hy hu N _ hN
  refine tangent_separation (logZ N) (mean N) (fun t ↦ actionVariance s t N)
    (fun t ↦ hasDerivAt_log_wilsonPartition4D cs t N)
    (fun t ↦ hasDerivAt_ymExpect4D_plaqSum cs t N)
    (K := sites N / (192 * (y+u)^2)) hu ?_
  intro t ht
  have htp : 0 < t := by linarith [ht.1]
  have ht' : 0 < y+u := htp.trans_le ht.2
  have hvol : 0 ≤ sites N := by unfold sites; positivity
  calc
    _ ≤ sites N / (192 * t^2) :=
      div_le_div_of_nonneg_left hvol (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htp.le ht.2 2) (by norm_num))
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 192 * t^2), mul_comm]
      exact h t (hy.trans ht.1) N hN

#print axioms tangent_separation
#print axioms su2_tangent_separation
end
end Aperanton.SU2RotationVariance

