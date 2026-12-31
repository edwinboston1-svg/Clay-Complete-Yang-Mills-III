/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSmallerCutSectorsForFourSimultaneousWilsonUpdates4D

/-!
# Mixed update counts on the common normalized polynomial law
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.PrivateOctagon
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
open Aperanton.WilsonHaarContraction4D.OctagonThin (narrow shortBook zero)
open Aperanton.WilsonHaarContraction4D.OctagonGram (Priv Certified Tag)
open Aperanton.WilsonHaarContraction4D.JointDiagonal (walk_cell readWalk)
open private read_ct from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixes from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

local notation "J" => descChoice 11

local notation "χ" => charPlaq SU2Group su2FundRep


theorem triple_price (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (T : Finset E) (h : T.card = 3) (hsep : MutuallyFree T)
    (hmem : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    sliceVariance (condList SU2Group endpointPlane T.toList
      (fun U ↦ χ (walkVal g U))) ≤ 0.091865 := by
  have hπ := OuterThree.walk_price g hg T (by omega) h.le hsep hmem
  simpa only [h,OuterThree.cap,ite_true] using hπ

def fee (s : Bool) : ℝ := if s then 0.091865 else 0.030128

structure Active (d : Desc) (A : Finset E) (s : Bool) : Prop where
  listed : d ∈ book
  three : s = true → d ∈ shortBook ∧ A.card = 3
  four : s = false → A.card = 4
  free : MutuallyFree A
  seen : ∀ e ∈ A, e ∈ (walkD d).map Prod.fst

theorem variance {d : Desc} {A : Finset E} {s : Bool} (h : Active d A s) :
    sliceVariance (pred A.toList (readWalk d)) ≤ fee s := by
  have hl := nodup_links_walkD (book_good h.listed).1
  cases s
  · exact FourthPrivate.walk_price _ hl A (h.four rfl) h.free h.seen
  exact triple_price _ hl A (h.three rfl).2 h.free h.seen

structure Witness (p : Entry) (s t : Bool) (d g : Desc) (A B : Finset E) : Prop where
  fst : Active d A s
  snd : Active g B t
  row : J d = p.1
  col : J g = p.2
  miss : ∀ e ∈ A, e ∉ support (J g)
  miss' : ∀ e ∈ B, e ∉ support (J d)
  apart : Apart A.toList B.toList

def admits (s t : Bool) (p : Entry) :=
  compatible p ∧ ∃ d g A B, Witness p s t d g A B

def classSet (s : Bool) := if s then keys shortBook else keys (narrow zero)

private lemma placement {d : Desc} {A : Finset E} {s : Bool}
    (h : Active d A s) (hz : colour d = zero) : J d ∈ classSet s := by
  cases s
  · have ht := OctagonThin.restrict h.listed (h.four rfl) h.free h.seen
    rw [hz] at ht
    exact ht
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,(h.three rfl).1,rfl⟩)

theorem located {s t : Bool} {p : Entry} (hu : s = true ∨ t = true) (h : admits s t p) :
    p ∈ classSet s ×ˢ classSet t := by
  obtain ⟨hc,d,g,A,B,a⟩ := h
  have hp : p = (J d, J g) := Prod.ext a.row.symm a.col.symm
  rw [hp] at hc ⊢
  have he := OctagonAxis.same a.fst.listed a.snd.listed hc
  have hz : colour d = zero := hu.elim
    (fun hs ↦ OctagonThin.short_colour (a.fst.three hs).1)
    (fun ht ↦ he.trans (OctagonThin.short_colour (a.snd.three ht).1))
  exact Finset.mem_product.mpr ⟨placement a.fst hz,placement a.snd (he.symm.trans hz)⟩

def tariff (s t : Bool) := 0.23527 ^ 16 * (fee s * fee t)

set_option maxHeartbeats 650000 in
-- Include the two first-harmonic weights after the separate vertex projections.
theorem cost {p : Entry} {s t : Bool} (ha : admits s t p) :
    actualCell p.1 p.2 ≤ tariff s t := by
  obtain ⟨_,d,g,A,B,h⟩ := ha
  obtain ⟨hi,hd',hl⟩ := book_good h.fst.listed
  obtain ⟨hj,hg',hl'⟩ := book_good h.snd.listed
  have hu : |cov (readWalk d) (readWalk g)| ≤ Real.sqrt (fee s * fee t) := by
    rw [simultaneous (read_ct d) (read_ct g) h.apart
      (fixes (fun e he ↦ h.miss e (Finset.mem_toList.mp he)))
      (fixes (fun e he ↦ h.miss' e (Finset.mem_toList.mp he)))]
    exact cs (ct (read_ct d) _) (ct (read_ct g) _) (variance h.fst) (variance h.snd)
  have hn (z : Bool) : 0 ≤ fee z := by cases z <;> norm_num [fee]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt (mul_nonneg (hn s) (hn t))] at hs
  rw [← h.row,← h.col,walk_cell hi hj hd' hg',hl,hl',← pow_add,tariff]
  have hf : 0 ≤ fundamental :=
    (by norm_num : (0:ℝ) ≤ 0.23526).trans fundamental_window.1
  exact mul_le_mul (pow_le_pow_left₀ hf fundamental_window.2 16) hs (sq_nonneg _) (by positivity)

open scoped Classical in
def tag (s t : Bool) (p : Entry) : Tag :=
  if h : admits s t p then
    let b := h.2.choose_spec.choose_spec
    (b.choose.toList,b.choose_spec.choose.toList,(JointScreen.signature p).2.2.length)
  else ([],[],0)

theorem tagged {s t : Bool} {p : Entry} (h : admits s t p) :
    (Certified p ∧ Priv p (tag s t p)) ∧ Apart (tag s t p).1 (tag s t p).2.1 := by
  rw [tag,dite_eq_left h]
  have hf := h.2.choose_spec.choose_spec.choose_spec.choose_spec
  have hi := book_good hf.fst.listed
  have hj := book_good hf.snd.listed
  refine ⟨⟨⟨⟨_,hi.1,hi.2.1,hf.row⟩,⟨_,hj.1,hj.2.1,hf.col⟩⟩,?_,?_⟩,hf.apart⟩
  · intro e he
    rw [← hf.col]
    exact hf.miss _ (Finset.mem_toList.mp he)
  intro e he
  rw [← hf.row]
  exact hf.miss' _ (Finset.mem_toList.mp he)

end
end Aperanton.WilsonHaarContraction4D.PrivateOctagon
