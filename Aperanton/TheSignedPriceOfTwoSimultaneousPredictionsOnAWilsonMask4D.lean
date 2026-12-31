/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AQuadraticJointTestOnWholeOrderedWilsonCovarianceBlocks4D

/-!
# The exact minimum over a common signed coefficient for two private predictions
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.KernelChordPrice
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.JointWilsonFrame
open Aperanton.WilsonHaarContraction4D.KernelChord
open private replace_mean from Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ


def coefficient (u v d : ℝ) := (u + d - v) / (2*d)

theorem difference (u v d t : ℝ) (hd : d ≠ 0) :
    mix u v d t = mix u v d (coefficient u v d) + d * (t - coefficient u v d)^2 := by
  unfold mix coefficient
  field_simp
  ring

private lemma flat (u v z : ℝ) (h : ∀ t, z ≤ mix u v 0 t) : v = u := by
  by_contra hv
  have ht := h ((z - u - 1)/(v-u))
  have he : mix u v 0 ((z-u-1)/(v-u)) = z - 1 := by
    unfold mix
    have hn := sub_ne_zero.mpr hv
    field_simp
    ring
  linarith only [ht,he]

theorem optimum {u v d z : ℝ} (hd : 0 ≤ d) (h : ∀ t, z ≤ mix u v d t) (t : ℝ) :
    z ≤ mix u v d (coefficient u v d) ∧ mix u v d (coefficient u v d) ≤ mix u v d t := by
  refine ⟨h _,?_⟩
  by_cases he : d = 0
  · subst d
    rw [flat u v z h]
    unfold mix
    exact le_of_eq (by ring)
  rw [difference u v d t he]
  exact le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))

def cost (F H G : Frame) (D : Finset Entry) (r : ℝ) :=
  let u := debit F G D r
  let v := debit H G D r
  let d := spread F H (D.image Prod.fst)
  mix u v d (coefficient u v d) / (2*r)

theorem price (F H G : Frame) (D : Finset Entry) (h : bill F G D = bill H G D)
    {r : ℝ} (hr : 0 < r) :
    bill F G D ≤ cost F H G D r ∧
    ∀ t, cost F H G D r ≤
      mix (debit F G D r) (debit H G D r) (spread F H (D.image Prod.fst)) t / (2*r) := by
  have hc := optimum (spread_nonneg F H (D.image Prod.fst)) (quadratic F H G D h r)
  exact ⟨(le_div_iff₀ (by positivity : 0 < 2*r)).mpr
    (by rw [mul_comm]; exact (hc 0).1),fun t ↦
    div_le_div_of_nonneg_right (hc t).2 (by positivity)⟩

theorem savings (F H G : Frame) (D : Finset Entry) (h : bill F G D = bill H G D) :
    cost F H G D 1 ≤ min (debit F G D 1 / 2) (debit H G D 1 / 2) ∧
    cost F H G D 1 ≤ (debit F G D 1 + debit H G D 1) / 4 -
      spread F H (D.image Prod.fst) / 8 := by
  have ht := (price F H G D h (by norm_num : (0:ℝ) < 1)).2
  refine ⟨le_min ((ht 0).trans_eq ?_) ((ht 1).trans_eq ?_), (ht (1/2)).trans_eq ?_⟩ <;>
    unfold mix <;> ring

theorem once (F G : Frame) (a : List E) (D : Finset Entry)
    (ha : ∀ p ∈ D, held a (G.read p.2)) :
    bill (predict F a) G D = bill F G D := by
  apply Finset.sum_congr rfl
  intro p hp
  simp only [entry,predict,← change_left (F.cont p.1) (G.cont p.2) (ha p hp)]

theorem both (F G : Frame) {a b : List E} {D : Finset Entry}
    (h : Misses F G a b D) (ha : Apart a b) :
    bill (predict F a) (predict G b) D = bill F G D := by
  apply Finset.sum_congr rfl
  intro p hp
  simp only [entry,predict,← simultaneous (F.cont p.1) (G.cont p.2) ha
    (h p hp).1 (h p hp).2]

end
end Aperanton.WilsonHaarContraction4D.KernelChordPrice
