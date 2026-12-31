/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreeOrFourPrivateLinksInTheRemainingWilsonOctagonPredictions4D

/-!
# A joint price for the three and four link parts of the directed octagon mask
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OctagonLedger
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.PairSumFourSix4D (rep mem_sites64 shiftD shiftD_zero_coords length_sites64)
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree plaqLinks3D)
open Aperanton.WilsonHaarContraction4D.JointDiagonal (keys)
open Aperanton.WilsonHaarContraction4D.WindOct (book book_good Four)
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open Aperanton.WilsonHaarContraction4D.OctagonAxis (colour Colour)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.OctagonGram (reserve chosen Tag Certified Priv
  block_price envelope)
open Aperanton.WilsonHaarContraction4D.OctagonThin (narrow shortBook zero)
open Aperanton.WilsonHaarContraction4D.PrivateOctagon (classSet admits cost tag tagged located
  fee tariff)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (charge_nonneg)
open Aperanton.WilsonHaarContraction4D.WindStratum (strips)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

local notation "J" => descChoice 11


def width (s : Bool) : ℕ := if s then 8448 else 4800

theorem size (s : Bool) : (classSet s).card ≤ width s := by
  cases s
  · change (keys (narrow zero)).card ≤ 4800
    exact (List.toFinset_card_le _).trans (by
      rw [List.length_map,OctagonThin.size]
      exact le_rfl)
  change (keys shortBook).card ≤ 8448
  exact (List.toFinset_card_le _).trans (by rw [List.length_map,OctagonThin.short_size])

def clip (D : Finset Entry) (s t : Bool) :=
  ∑ k ∈ D.image (tag s t),
    let R := D.filter (fun p ↦ tag s t p = k)
    min (envelope k R) (R.card * tariff s t)

theorem rate (D : Finset Entry) (s t : Bool) (ha : s = true ∨ t = true)
    (h : ∀ p ∈ D, admits s t p) :
    chargeOn D ≤ clip D s t ∧ clip D s t ≤
      ((width s : ℝ) * width t) * tariff s t := by
  have e := fun (f : Entry → ℝ) ↦ Finset.sum_fiberwise_of_maps_to (s := D)
    (t := D.image (tag s t)) (g := tag s t)
    (fun _ h ↦ Finset.mem_image_of_mem (tag s t) h) f
  have he (R : Finset Entry) : (R.card : ℝ) * tariff s t = ∑ _ ∈ R, tariff s t := by
    rw [Finset.sum_const,nsmul_eq_mul]
  constructor
  · unfold chargeOn clip
    rw [← e]
    refine Finset.sum_le_sum fun k _ ↦ le_min (block_price _ _ ?_) ?_
    · intro p hp
      obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
      exact hk ▸ (tagged (h p hp)).1
    rw [he]
    exact Finset.sum_le_sum fun p hp ↦ cost (h p (Finset.mem_filter.mp hp).1)
  have hs : D ⊆ classSet s ×ˢ classSet t := fun p hp ↦ located ha (h p hp)
  have hu := Finset.card_le_card hs
  rw [Finset.card_product] at hu
  have hn : (D.card : ℝ) ≤ width s * (width t : ℝ) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul (size s) (size t))
  have hp : 0 ≤ tariff s t := by cases s <;> cases t <;> norm_num [tariff,fee]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hp)
  rw [he,← e]
  apply Finset.sum_le_sum
  intro k _
  exact (min_le_right _ _).trans_eq (he _)

open scoped Classical in
def takeRows (D : Finset Entry) (s t : Bool) := D.filter (admits s t)

def forward := takeRows reserve true false
def reverse := takeRows (reserve \ forward) false true
def triples := takeRows ((reserve \ forward) \ reverse) true true
def beyond := ((reserve \ forward) \ reverse) \ triples

theorem mask (p : Entry) : p ∈ beyond ↔ p ∈ reserve ∧
    ¬ admits true false p ∧ ¬ admits false true p ∧ ¬ admits true true p := by
  simp only [beyond,triples,reverse,forward,takeRows,Finset.mem_sdiff,Finset.mem_filter]
  tauto

private theorem extracted (D : Finset Entry) (s t : Bool) :
    takeRows D s t ⊆ D ∧ ∀ p ∈ takeRows D s t, admits s t p := by
  classical
  exact ⟨Finset.filter_subset _ _,fun _ hp ↦ (Finset.mem_filter.mp hp).2⟩

private lemma cut {α : Type} [DecidableEq α] (D W : Finset α) (h : W ⊆ D) (f : α → ℝ) :
    (∑ p ∈ D, f p) = (∑ p ∈ W, f p) + (∑ p ∈ D \ W, f p) := by
  rw [add_comm,Finset.sum_sdiff h]

private theorem directed (D W : Finset Entry) (h : W ⊆ D) :
    Disjoint W (D \ W) ∧ chargeOn D = chargeOn W + chargeOn (D \ W) := by
  refine ⟨Finset.disjoint_left.mpr fun _ hp hq ↦ (Finset.mem_sdiff.mp hq).2 hp,?_⟩
  exact cut D W h (fun p ↦ actualCell p.1 p.2)

theorem disjoint :
    Disjoint forward (reserve \ forward) ∧
    Disjoint reverse ((reserve \ forward) \ reverse) ∧
    Disjoint triples beyond :=
  ⟨(directed _ _ (extracted reserve true false).1).1,
    (directed _ _ (extracted (reserve \ forward) false true).1).1,
    (directed _ _ (extracted ((reserve \ forward) \ reverse) true true).1).1⟩

theorem partition : chargeOn reserve =
    chargeOn forward + (chargeOn reverse + (chargeOn triples + chargeOn beyond)) := by
  have h₁ := (directed _ _ (extracted reserve true false).1).2
  have h₂ := (directed _ _ (extracted (reserve \ forward) false true).1).2
  have h₃ := (directed _ _ (extracted ((reserve \ forward) \ reverse) true true).1).2
  change chargeOn reserve = chargeOn forward + chargeOn (reserve \ forward) at h₁
  change chargeOn (reserve \ forward) =
    chargeOn reverse + chargeOn ((reserve \ forward) \ reverse) at h₂
  rw [h₁,h₂,h₃]
  rfl

def total := OctagonGram.clipped + (clip forward true false +
  (clip reverse false true + clip triples true true))

theorem cover : chargeOn chosen + (chargeOn forward + (chargeOn reverse + chargeOn triples))
    ≤ total ∧ 0.77745 * total < 0.000069815526 := by
  have h₁ := rate forward true false (.inl rfl) (extracted reserve true false).2
  have h₂ := rate reverse false true (.inr rfl) (extracted (reserve \ forward) false true).2
  have h₃ := rate triples true true (.inl rfl)
    (extracted ((reserve \ forward) \ reverse) true true).2
  refine ⟨add_le_add OctagonGram.budget.1
    (add_le_add h₁.1 (add_le_add h₂.1 h₃.1)),?_⟩
  have ht := add_le_add OctagonThin.upper.le (add_le_add h₁.2 (add_le_add h₂.2 h₃.2))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 0.77745)).trans_lt
    (by norm_num [tariff,fee,width])

def balance := 0.77745 * (chargeOn strips + chargeOn beyond) +
  chargeOn (RepeatedRows.sixUp Rooted.square)

private theorem regroup (u a b c d w x z : ℝ)
    (h : u = 0.77745 * a + (0.77745 * (x + (b + (c + (d + w)))) + z)) :
    u = 0.77745 * (a + (b + (c + d))) + (0.77745 * (x + w) + z) := by
  rw [h]
  ring

theorem ledger : OctagonWindow.unpaid =
    0.77745 * (chargeOn chosen + (chargeOn forward + (chargeOn reverse + chargeOn triples))) +
    balance := by
  have h := OctagonGram.ledger
  rw [OctagonGram.residual,partition] at h
  exact regroup _ _ _ _ _ _ _ _ h

theorem upper : OctagonWindow.unpaid < 0.000069815526 + balance := by
  rw [ledger]
  exact add_lt_add_of_lt_of_le
    ((mul_le_mul_of_nonneg_left cover.1 (by norm_num : (0:ℝ) ≤ 0.77745)).trans_lt cover.2) le_rfl

end
end Aperanton.WilsonHaarContraction4D.OctagonLedger
