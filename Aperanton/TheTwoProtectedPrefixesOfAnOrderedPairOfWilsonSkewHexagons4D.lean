/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheUnusedLinksOfAFreeWilsonTripleInTheSquaredConditionalPrediction4D
import Aperanton.TheTwoExactCountsOfTheDisjointSkewRowsAndTheReadHinges4D

/-!
# Resolve pairs of skew walks with a common number of private links

The unused members of each free triple enter the corresponding energy
estimate. They may belong to the opposite walk. Only the links actually
refreshed must avoid the opposite walk and its update.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SkewPairs
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.SkewFrame (available origin triple)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (trL_injective)
open Aperanton.RunsOfAWalk4D (Apart)
open private read_ct sixAt six_valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixes from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11

def cap (n : ℕ) : ℝ := if n = 1 then 0.33861 else if n = 2 then 0.140311 else 0.091865

structure Chain (d : Desc) (a b c : E) : Prop where
  nd : [a,b,c].Nodup
  sep : MutuallyFree ({a,b,c} : Finset E)
  seen : ∀ e ∈ [a,b,c], e ∈ (walkD d).map Prod.fst

def used (n : ℕ) (a b c : E) := ([a,b,c].take n).toFinset

private theorem isolated {a b : E} {T : Finset E} (hs : MutuallyFree T)
    (ha : a ∈ T) (hb : b ∈ T) (hn : a ≠ b) : Apart [a] [b] := by
  constructor
  · intro x h h'
    exact hn ((List.mem_singleton.mp h).symm.trans (List.mem_singleton.mp h'))
  intro p i j hi hj
  rw [List.mem_singleton] at hi hj
  have he := hs p i j (hi.symm ▸ ha) (hj.symm ▸ hb)
  subst j
  exact hn (hi.symm.trans hj)

theorem pricing {a b c : E} {d : Desc} (hd : goodD d = true) (h : Chain d a b c)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 3) :
    sliceVariance (pred (used n a b c).toList (readWalk d)) ≤ cap n := by
  have hnd := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at hnd
  have ha : a ∈ ({a,b,c} : Finset E) := by simp
  have hb : b ∈ ({a,b,c} : Finset E) := by simp
  have hc : c ∈ ({a,b,c} : Finset E) := by simp
  have ht := SpareLinks.walk_transfer (isolated h.sep ha hc hnd.1.2.1)
    (isolated h.sep hb hc hnd.2.1.1) (isolated h.sep ha hb hnd.1.1)
    (walkD d) (nodup_links_walkD hd) (h.seen _ (by simp)) (h.seen _ (by simp))
    (h.seen _ (by simp)) (used n a b c).toList (Finset.nodup_toList _)
    (show a ∈ (used n a b c).toList by interval_cases n <;> simp [used])
  interval_cases n
  · exact ht.1
  · exact ht.2 (by simp [used])
  have hu : ({a,b,c} : Finset E).card = 3 := by
    simpa using List.toFinset_card_of_nodup h.nd
  have hw := OuterThree.walk_price (walkD d) (nodup_links_walkD hd) {a,b,c}
    (by omega) hu.le h.sep (fun e he ↦ h.seen _ (by simpa using he))
  rw [hu] at hw
  rw [show used 3 a b c = {a,b,c} by simp [used]]
  exact hw

private lemma six_length {d : Desc} (hd : d ∈ sixAt 3) : d.mvs.length = 6 := by
  have h := List.all_eq_true.mp descsH_shape d (List.mem_filter.mp hd).1
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1

set_option maxHeartbeats 1400000 in
-- Check the common-law predictor cost in each prefix length.
theorem pair {d g : Desc} (hd : d ∈ sixAt 3) (hg : g ∈ sixAt 3)
    {a b c e j k : E} (h : Chain d a b c) (h' : Chain g e j k)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 3)
    (hf : ∀ l ∈ (used n a b c).toList, l ∉ support (J g))
    (hf' : ∀ l ∈ (used n e j k).toList, l ∉ support (J d))
    (ht : Apart (used n a b c).toList (used n e j k).toList) :
    actualCell (J d) (J g) ≤ 0.23527^12 * cap n ^ 2 := by
  have hi := (six_valid 3 d hd).1
  have hj := (six_valid 3 g hg).1
  have hd' := nodup_sites_walkD hi (List.all_eq_true.mp descsH_sites d (List.mem_filter.mp hd).1)
  have hg' := nodup_sites_walkD hj (List.all_eq_true.mp descsH_sites g (List.mem_filter.mp hg).1)
  have hu : |cov (readWalk d) (readWalk g)| ≤ Real.sqrt (cap n * cap n) := by
    rw [simultaneous (read_ct d) (read_ct g) ht (fixes hf) (fixes hf')]
    exact cs (ct (read_ct d) _) (ct (read_ct g) _) (pricing hi h hn hn') (pricing hj h' hn hn')
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt (mul_self_nonneg _),← sq] at hs
  rw [walk_cell hi hj hd' hg',six_length hd,six_length hg]
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 6
  have hl := mul_self_le_mul_self (pow_nonneg ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) _) hw
  rw [← pow_add (0.23527:ℝ)] at hl
  exact mul_le_mul hl hs (sq_nonneg _) (by positivity)

end
end Aperanton.WilsonHaarContraction4D.SkewPairs
