/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSignedPriceOfTwoSimultaneousPredictionsOnAWilsonMask4D

/-!
# Two private prediction kernels on each surviving strip and contact group
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.StripChord
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.JointWilsonFrame
open Aperanton.WilsonHaarContraction4D.KernelChordPrice (cost price savings once both)
open Aperanton.WilsonHaarContraction4D.OctagonGram
  (Certified Priv Tag envelope block_price traces trace_cell ignores stripTag groupedCost)
open Aperanton.WilsonHaarContraction4D.WindStratum (strips)
open private on_strip from
  Aperanton.TheSimultaneousPredictionBlocksOfTheOrderedWilsonOctagonSquare4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ


abbrev Plan := List E × Tag
def admissible (p : Entry) (k : Plan) := Certified p ∧ Priv p k.2 ∧
  ∀ e ∈ k.1, e ∉ support p.2

open scoped Classical in
def jointCost (R : Finset Entry) (k : Plan) (r : ℝ) :=
  let u := predict traces k.1
  let v := predict traces k.2.1
  let b := k.2.2.1
  let y := if Apart k.1 b ∧ Apart k.2.1 b then predict traces b else traces
  min (cost u v y R r) (envelope k.2 R)

theorem exact_bill (R : Finset Entry) (k : Plan) (h : ∀ p ∈ R, admissible p k) :
    chargeOn R = bill traces traces R ∧
      Misses traces traces k.1 k.2.2.1 R ∧ Misses traces traces k.2.1 k.2.2.1 R := by
  exact ⟨Finset.sum_congr rfl fun p hp ↦ trace_cell (h p hp).1.1 (h p hp).1.2,
    fun p hp ↦ ⟨ignores (h p hp).2.2,ignores (h p hp).2.1.2⟩,
    fun p hp ↦ ⟨ignores (h p hp).2.1.1,ignores (h p hp).2.1.2⟩⟩

theorem coupled (R : Finset Entry) (k : Plan) (h : ∀ p ∈ R, admissible p k)
    {r : ℝ} (hr : 0 < r) : chargeOn R ≤ jointCost R k r := by
  obtain ⟨he,h₁,h₂⟩ := exact_bill R k h
  classical
  unfold jointCost
  dsimp only
  refine le_min ?_ (block_price R k.2 (fun p hp ↦ ⟨(h p hp).1,(h p hp).2.1⟩))
  rw [he]
  split
  · rename_i hu
    have hf := both traces traces h₁ hu.1
    have hg := both traces traces h₂ hu.2
    exact hf.symm.le.trans (price _ _ _ R (hf.trans hg.symm) hr).1
  have hf := once traces traces k.1 R fun p hp ↦ (h₁ p hp).1
  have hg := once traces traces k.2.1 R fun p hp ↦ (h₂ p hp).1
  exact hf.symm.le.trans (price _ _ _ R (hf.trans hg.symm) hr).1

open scoped Classical in
def aggregate (D : Finset Entry) (plan : Entry → Plan) (r : Plan → ℝ) :=
  ∑ k ∈ D.image plan, jointCost (D.filter (fun p ↦ plan p = k)) k (r k)

theorem cost_le (D : Finset Entry) (plan : Entry → Plan) (r : Plan → ℝ)
    (hr : ∀ k, 0 < r k) (h : ∀ p ∈ D, admissible p (plan p)) :
    chargeOn D ≤ aggregate D plan r := by
  classical
  unfold aggregate chargeOn
  rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := D.image plan)
    (g := plan) (fun _ hp ↦ Finset.mem_image_of_mem plan hp) (fun p ↦ actualCell p.1 p.2)]
  refine Finset.sum_le_sum fun k _ ↦ coupled _ _ ?_ (hr k)
  intro p hp
  obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
  exact hk ▸ h p hp

/-- Each cell is assigned one group. Two distinct coefficients of that group's
test do not represent two copies of any physical assignment. -/
def plan (p : Entry) : Plan :=
  let a := (JointScreen.signature p).1
  let b := (JointScreen.signature p).2.1
  (a.take 1,a.reverse.take 1,b.take 1,(JointScreen.signature p).2.2.length)

theorem legal {p : Entry} (h : Certified p) : admissible p (plan p) := by
  refine ⟨h,⟨?_,?_⟩,?_⟩
  · exact fun _ he ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp
      (List.mem_reverse.mp (List.mem_of_mem_take he)))).2
  · exact fun _ he ↦ (Finset.mem_sdiff.mp
      (Finset.mem_toList.mp (List.mem_of_mem_take he))).2
  exact fun _ he ↦ (Finset.mem_sdiff.mp
    (Finset.mem_toList.mp (List.mem_of_mem_take he))).2

def envelopeStrip :=
  min (aggregate strips plan (fun _ ↦ 1)) (groupedCost strips stripTag)

theorem strip : chargeOn strips ≤ envelopeStrip := by
  refine le_min (cost_le _ _ _ (fun _ ↦ zero_lt_one) ?_) OctagonGram.strip_price
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hp).2
  exact legal ⟨on_strip hm,on_strip hn⟩

end
end Aperanton.WilsonHaarContraction4D.StripChord
