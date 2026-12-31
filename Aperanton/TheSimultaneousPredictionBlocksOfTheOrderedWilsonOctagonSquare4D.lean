/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheThreeCutCountsOfAllListedWilsonOctagons4D

/-!
# Joint prices on the surviving strips and the simultaneous octagon blocks
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OctagonGram
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.JointWilsonFrame (Frame Misses predict optimized)
open Aperanton.WilsonHaarContraction4D.WindOct (book book_good Four)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.WindStratum (strips)
open Aperanton.WilsonHaarContraction4D.OctagonWindow (rest)
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open private required from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private read_ct sixAt six_valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixes from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

local notation "J" => descChoice 11

def Simple (m : Pattern) :=
  ∃ d : Desc, goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧ J d = m

open scoped Classical in
def traceRead (m : Pattern) := if h : Simple m then readWalk h.choose else fun _ : Ω ↦ (0:ℝ)

def traces : Frame := ⟨traceRead,fun m ↦ by
  unfold traceRead
  split
  · exact read_ct _
  exact continuous_const⟩

theorem trace_cell {m n : Pattern} (hm : Simple m) (hn : Simple n) :
    actualCell m n = JointWilsonFrame.entry traces traces (m,n) := by
  obtain ⟨a,b,c⟩ := hm.choose_spec
  obtain ⟨d,e,f⟩ := hn.choose_spec
  have h := walk_cell a d b e
  rw [← walk_weight a,← walk_weight d,c,f] at h
  simpa only [JointWilsonFrame.entry,traces,traceRead,dite_eq_left hm,dite_eq_left hn,cov] using h

theorem ignores {m : Pattern} {l : List E} (h : ∀ e ∈ l, e ∉ support m) :
    held l (traces.read m) := by
  change held l (traceRead m)
  unfold traceRead
  split
  · rename_i hs
    apply fixes
    rw [hs.choose_spec.2.2]
    exact h
  exact fun _ _ _ _ ↦ rfl

abbrev Tag := List E × List E × ℕ

def Priv (p : Entry) (k : Tag) : Prop :=
  (∀ e ∈ k.1, e ∉ support p.2) ∧ (∀ e ∈ k.2.1, e ∉ support p.1)

def Certified (p : Entry) : Prop :=
  Simple p.1 ∧ Simple p.2

open scoped Classical in
def envelope (k : Tag) (D : Finset Entry) :=
  let a := predict traces k.1
  let b := predict traces k.2.1
  let u := min (optimized a traces D) (optimized traces b D)
  if Apart k.1 k.2.1 then min (optimized a b D) u else
    min (JointWilsonFrame.signedCap traces traces k.1 k.2.1 D) u

theorem block_price (D : Finset Entry) (k : Tag)
    (h : ∀ p ∈ D, Certified p ∧ Priv p k) : chargeOn D ≤ envelope k D := by
  have he : chargeOn D = JointWilsonFrame.bill traces traces D :=
    Finset.sum_congr rfl fun p hp ↦ trace_cell (h _ hp).1.1 (h _ hp).1.2
  have hx : Misses traces traces k.1 k.2.1 D :=
    fun p hp ↦ ⟨ignores (h p hp).2.1,ignores (h p hp).2.2⟩
  rw [he]
  have hu := JointWilsonFrame.unilateral traces traces hx
  unfold envelope
  split
  · rename_i ha
    exact le_min (JointWilsonFrame.coupled traces traces hx ha) hu
  exact le_min (JointWilsonFrame.signed_joint traces traces hx) hu

def groupedCost (D : Finset Entry) (tag : Entry → Tag) :=
  ∑ k ∈ D.image tag, envelope k (D.filter (fun p ↦ tag p = k))

theorem coupled_price (D : Finset Entry) (tag : Entry → Tag)
    (h : ∀ p ∈ D, Certified p ∧ Priv p (tag p)) : chargeOn D ≤ groupedCost D tag := by
  unfold groupedCost chargeOn
  rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := D.image tag)
    (g := tag) (fun _ h ↦ Finset.mem_image_of_mem tag h) (fun p ↦ actualCell p.1 p.2)]
  refine Finset.sum_le_sum fun k _ ↦ block_price _ _ ?_
  intro p hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  exact he ▸ h p hp

private lemma on_strip {m : Pattern} (h : m ∈ signedStrip) : Simple m := by
  rw [signedStrip_eq] at h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have hi := six_valid 2 d hd
  exact ⟨d,hi.1,hi.2.1,rfl⟩

/-- Group strips by up to three private links at each end and the exact
number of common visible links. Coupled action faces keep both unilateral tests. -/
def stripTag (p : Entry) : Tag :=
  ((JointScreen.signature p).1.take 3,(JointScreen.signature p).2.1.take 3,
    (JointScreen.signature p).2.2.length)

theorem strip_price : chargeOn strips ≤ groupedCost strips stripTag := by
  apply coupled_price
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hp).2
  exact ⟨⟨on_strip hm,on_strip hn⟩,
    fun _ he ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.mem_of_mem_take he))).2,
    fun _ he ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.mem_of_mem_take he))).2⟩

def Both (p : Entry) (A B : Finset E) :=
  ∃ d ∈ book, ∃ g ∈ book, J d = p.1 ∧ J g = p.2 ∧ Four d g A B

def Eligible (p : Entry) := compatible p ∧ ∃ A B, Both p A B

open scoped Classical in
def live (D : Finset Entry) := D.filter Eligible

def chosen := live rest
def reserve := rest \ chosen

open scoped Classical in
def selected (p : Entry) : Tag :=
  if h : ∃ A B, Both p A B then
    (h.choose.toList,h.choose_spec.choose.toList,(JointScreen.signature p).2.2.length)
  else ([],[],0)

private lemma selected_spec {p : Entry} (hp : Eligible p) :
    (Certified p ∧ Priv p (selected p)) ∧ Apart (selected p).1 (selected p).2.1 := by
  have h := hp.2
  rw [selected,dite_eq_left h]
  obtain ⟨d,hd,g,hg,hm,hn,hf⟩ := h.choose_spec.choose_spec
  refine ⟨⟨⟨⟨d,(book_good hd).1,(book_good hd).2.1,hm⟩,
    ⟨g,(book_good hg).1,(book_good hg).2.1,hn⟩⟩,?_,?_⟩,hf.apart⟩
  · intro e he
    rw [← hn]
    exact hf.skip _ (Finset.mem_toList.mp he)
  intro e he
  rw [← hm]
  exact hf.skip' _ (Finset.mem_toList.mp he)

theorem selected_price : chargeOn chosen ≤ groupedCost chosen selected := by
  classical
  apply coupled_price
  intro p hp
  exact (selected_spec (Finset.mem_filter.mp hp).2).1

theorem directions {m n : Pattern} (h : actualCell m n ≠ 0) :
    (m,n) ∈ chosen ↔ (m,n) ∈ rest ∧ ∃ A B, Both (m,n) A B := by
  classical
  exact (Finset.mem_filter.trans (and_congr_right fun _ ↦ and_iff_right (required h)))

theorem count : chosen.card ≤ 364366848 := by
  classical
  apply OctagonAxis.count
  rintro ⟨m,n⟩ hp
  obtain ⟨hc,_,_,d,hd,g,hg,hm,hn,_⟩ := (Finset.mem_filter.mp hp).2
  change J d = m at hm
  change J g = n at hn
  subst m n
  refine ⟨OctagonAxis.colour d,Finset.mem_product.mpr ⟨OctagonAxis.member hd,?_⟩⟩
  rw [OctagonAxis.same hd hg hc]
  exact OctagonAxis.member hg

def rate : ℝ := 0.23527 ^ 16 * 0.030128 ^ 2

set_option maxHeartbeats 570000 in
-- A ceiling on the kernel price is obtained independently on all admitted entries.
theorem ceiling {p : Entry} (hp : Eligible p) : actualCell p.1 p.2 ≤ rate := by
  obtain ⟨A,B,d,hd,g,hg,hm,hn,h⟩ := hp.2
  obtain ⟨hi,hd',hl⟩ := book_good hd
  obtain ⟨hj,hg',hl'⟩ := book_good hg
  have hu : |cov (readWalk d) (readWalk g)| ≤ Real.sqrt (0.030128*0.030128) := by
    rw [simultaneous (read_ct d) (read_ct g) h.apart
      (fixes (fun e he ↦ h.skip e (Finset.mem_toList.mp he)))
      (fixes (fun e he ↦ h.skip' e (Finset.mem_toList.mp he)))]
    exact cs (ct (read_ct d) _) (ct (read_ct g) _)
      (FourthPrivate.walk_price _ (nodup_links_walkD hi) A h.size h.free h.read)
      (FourthPrivate.walk_price _ (nodup_links_walkD hj) B h.size' h.free' h.read')
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,Real.sq_sqrt (by norm_num),← sq] at hs
  rw [← hm,← hn,walk_cell hi hj hd' hg',hl,hl',← pow_add,rate]
  have hf : 0 ≤ fundamental :=
    (by norm_num : (0:ℝ) ≤ 0.23526).trans fundamental_window.1
  exact mul_le_mul (pow_le_pow_left₀ hf fundamental_window.2 16) hs (sq_nonneg _) (by positivity)

def clipped :=
  ∑ k ∈ chosen.image selected,
    let D := chosen.filter (fun p ↦ selected p = k)
    min (envelope k D) (D.card * rate)

private theorem clip (S : Finset Entry) (h : ∀ p ∈ S, Eligible p) :
    chargeOn S ≤ (∑ k ∈ S.image selected,
      let D := S.filter (fun p ↦ selected p = k)
      min (envelope k D) (D.card * rate)) ∧
    (∑ k ∈ S.image selected,
      let D := S.filter (fun p ↦ selected p = k)
      min (envelope k D) (D.card * rate)) ≤ (S.card : ℝ) * rate := by
  have e := fun (f : Entry → ℝ) ↦ Finset.sum_fiberwise_of_maps_to (s := S)
    (t := S.image selected) (g := selected) (fun _ h ↦ Finset.mem_image_of_mem selected h) f
  have he (D : Finset Entry) : (D.card : ℝ) * rate = ∑ _ ∈ D, rate := by
    rw [Finset.sum_const,nsmul_eq_mul]
  constructor
  · unfold chargeOn
    rw [← e]
    refine Finset.sum_le_sum fun k _ ↦ le_min (block_price _ _ ?_) ?_
    · intro p hp
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
      exact he ▸ (selected_spec (h p hp)).1
    rw [he]
    exact Finset.sum_le_sum fun p hp ↦ ceiling (h p (Finset.mem_filter.mp hp).1)
  rw [he,← e]
  apply Finset.sum_le_sum
  intro k _
  exact (min_le_right _ _).trans_eq (he _)

theorem budget : chargeOn chosen ≤ clipped ∧ clipped < 0.000029143675 := by
  classical
  have h := clip chosen fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hc : (chosen.card : ℝ) ≤ 364366848 := by exact_mod_cast count
  exact ⟨h.1,h.2.trans_lt ((mul_le_mul_of_nonneg_right hc
    (show 0 ≤ rate by unfold rate; positivity)).trans_lt (by norm_num [rate]))⟩

theorem distinct : Disjoint chosen reserve ∧ Disjoint chosen strips ∧
    Disjoint chosen OctagonWindow.part := by
  classical
  have hs : chosen ⊆ rest := Finset.filter_subset Eligible rest
  exact ⟨Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx,
    WindStratum.separate.symm.mono_left (hs.trans Finset.sdiff_subset),
    OctagonWindow.disjoint.1.symm.mono_left hs⟩

def residual := 0.77745 * (chargeOn strips + chargeOn reserve) +
  chargeOn (RepeatedRows.sixUp Rooted.square)

private lemma account {α : Type} [DecidableEq α] (D W : Finset α)
    (hs : W ⊆ D) (x z : ℝ) (f : α → ℝ) :
    0.77745 * (x + ∑ p ∈ D, f p) + z =
      0.77745 * (∑ p ∈ W, f p) + (0.77745 * (x + ∑ p ∈ D \ W, f p) + z) := by
  rw [← Finset.sum_sdiff hs (f := f)]
  ring

theorem ledger : OctagonWindow.unpaid = 0.77745 * chargeOn chosen + residual := by
  have hs : chosen ⊆ rest := by
    classical
    exact Finset.filter_subset Eligible rest
  unfold OctagonWindow.unpaid residual reserve
  exact account rest chosen hs
    (chargeOn strips) (chargeOn (RepeatedRows.sixUp Rooted.square)) (fun p ↦ actualCell p.1 p.2)

private lemma rounded {x y : ℝ} (z : ℝ) (h : x ≤ y) (hy : y < 0.000029143675) :
    0.77745 * x + z < 0.000022657751 + z := by linarith only [h,hy]

theorem unpaid_bound : OctagonWindow.unpaid < 0.000022657751 + residual :=
  ledger.trans_lt (rounded residual budget.1 budget.2)

end
end Aperanton.WilsonHaarContraction4D.OctagonGram
