/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSimultaneousPredictionBlocksOfTheOrderedWilsonOctagonSquare4D

/-!
# Three actual action faces cover each octagon listed with three free links
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OctagonCover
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
open Aperanton.WalksByMovesOnTheTorus4D (siteOf lcode)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.WilsonHaarContraction4D.SkewFrame (bits bit origin shifted loop)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

local notation "J" => descChoice 11

local notation "P" => Plaquette3D Λ
local notation "Shape" => (List ℕ × List ℕ)

def smallShapes := shapesO.filter (fun s ↦ s.2.length == 3)

/-- Three base-192 digits. Each digit gives a site and one plane. -/
private def pins : List ℕ := [
    36866, 2408514, 320, 368, 196, 260, 4755712, 308, 6525232, 36869,
    36933, 2408578, 36981, 443917, 444940, 5200384, 444988, 6969904, 480972, 481613,
    2408590, 481661, 2371904, 2371916, 2362433, 4755521, 2364737, 5200193, 2371856, 2399488,
    36994, 2401792, 2408529, 4138097, 6525041, 4140401, 6969713, 4147313, 4175152, 37042,
    4177456, 4184368, 4767813, 4718724, 6488244, 4718608, 4718611, 4718732, 4718736, 6488115,
    6488252, 6488224, 896, 944, 147588, 147636, 147464, 147528, 2506885, 4767877,
    147576, 4276405, 2506884, 13232, 2506772, 147589, 2384001, 2384204, 5200257, 2374785,
    2506836, 4767889, 4276404, 22400, 4276276, 147637, 6969777, 4147377, 4276324, 6546593,
    5210189, 297288, 2804105, 5210249, 297336, 4573625, 2804104, 457148, 2384013, 2386317,
    4755597, 2374797, 297353, 2804060, 5210269, 4573624, 466316, 6525117, 4147389, 297401,
    4573548, 6988973, 4730948, 4731012, 4731056, 5173384, 5173436, 4731024, 5173404, 602196,
    24705, 24944, 22401, 1044572, 466317, 2961552, 2961564, 2374784, 2374796, 4755601,
    2961504, 24753, 33969, 13233, 457149, 6525089, 4890760, 4744080, 4890772, 6518964,
    6667184, 5333152]

private def plane (n : ℕ) : P :=
  let v := siteOf (n%4) (n/4%4) (n/16%4)
  if n/64%3 = 0 then (v,⟨(0,1),by decide⟩)
  else if n/64%3 = 1 then (v,⟨(0,2),by decide⟩)
  else (v,⟨(1,2),by decide⟩)

private def sides (p : P) : List E := [0,1,2,3].map (plaqLinks3D p)
private def panels (n : ℕ) :=
  sides (plane n) ++ sides (plane (n/192)) ++ sides (plane (n/192/192))

private def covers (s : Shape) (n : ℕ) :=
  (loop s.1).all (fun e ↦ (bits (panels n)).testBit (lcode e))

private def verify : List Shape → List ℕ → Bool
  | [], [] => true
  | s::ss, n::ns => covers s n && verify ss ns
  | _, _ => false

set_option maxRecDepth 45000 in
set_option maxHeartbeats 20000000 in
-- Check literal positive links and both periodic orientations at the origin.
private theorem check_all : verify smallShapes pins = true := by decide +kernel

private lemma lookup {ss : List Shape} {ns : List ℕ} (h : verify ss ns = true)
    {s : Shape} (hs : s ∈ ss) : ∃ n, covers s n = true := by
  induction ss generalizing ns with
  | nil => simp at hs
  | cons t ss ih =>
    cases ns with
    | nil => simp [verify] at h
    | cons n ns =>
      obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hs with rfl|hm
      · exact ⟨n,ht⟩
      exact ih hr hm

private lemma move_side {p : P} {e : E} (v : Site3D Λ) (h : e ∈ sides p) :
    trL v e ∈ sides (trP v p) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨i,hi,plaqLinks3D_trP v p i⟩

theorem translates {d : Desc} (hd : d ∈ ofShapes smallShapes) :
    ∃ p q r : P, ∀ e ∈ (walkD d).map Prod.fst, e ∈ sides p ∨ e ∈ sides q ∨ e ∈ sides r := by
  obtain ⟨s,hs,_,_,rfl⟩ := mem_ofShapes hd
  obtain ⟨n,h⟩ := lookup check_all hs
  rw [shifted]
  generalize origin _ = v
  refine ⟨trP v (plane n),trP v (plane (n/192)),trP v (plane (n/192/192)),?_⟩
  intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  have hx := (bit (panels n) u).mp (List.all_eq_true.mp h u hu)
  simp only [panels,List.mem_append,or_assoc] at hx
  exact hx.imp (move_side v) (fun t ↦ t.imp (move_side v) (move_side v))

private def onPanel (A : Finset E) (p : P) := A.filter (fun e ↦ e ∈ sides p)

private theorem at_most_one {A : Finset E} (hf : MutuallyFree A) (p : P) :
    (onPanel A p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hF
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp he
  obtain ⟨hb,hF⟩ := Finset.mem_filter.mp hF
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hF
  exact congrArg (plaqLinks3D p) (hf p i j ha hb)

theorem three {d : Desc} (hd : d ∈ ofShapes smallShapes)
    (A : Finset E) (hf : MutuallyFree A) (ha : ∀ e ∈ A, e ∈ (walkD d).map Prod.fst) :
    A.card ≤ 3 := by
  obtain ⟨p,q,r,h⟩ := translates hd
  have hs : A ⊆ onPanel A p ∪ (onPanel A q ∪ onPanel A r) := by
    intro e he
    simpa only [onPanel,Finset.mem_union,Finset.mem_filter,and_iff_right he] using
      (show e ∈ sides p ∨ e ∈ sides q ∨ e ∈ sides r from h e (ha e he))
  have hd := Finset.card_le_card hs
  have h₁ := Finset.card_union_le (onPanel A p) (onPanel A q ∪ onPanel A r)
  have h₂ := Finset.card_union_le (onPanel A q) (onPanel A r)
  have hp := at_most_one hf p
  have hq := at_most_one hf q
  have hr := at_most_one hf r
  omega

theorem not_four {d : Desc} (hd : d ∈ ofShapes smallShapes)
    {g : Desc} {A B : Finset E} (h : Four d g A B) : False := by
  have ha := three hd A h.free h.read
  rw [h.size] at ha
  omega

end
end Aperanton.WilsonHaarContraction4D.OctagonCover
