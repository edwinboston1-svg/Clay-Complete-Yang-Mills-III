/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheCompatibleWindingRowsAgainstAnyListedWilsonOctagon4D

/-!
# The two ordered four-update masks cost one charge each
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OctagonWindow
open Aperanton.WilsonHaarContraction4D.SkewDisplacement
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.SkewFrame
open Aperanton.WilsonHaarContraction4D.SkewPairs (used Chain cap)
open Aperanton.WilsonHaarContraction4D.SkewCost (in_loop)
open Aperanton.WalksByMovesOnTheTorus4D (lcode siteOf)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (trL_injective)
open Aperanton.RunsOfAWalk4D (Apart)
open private read_ct sixAt six_valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixes from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
open Aperanton.WilsonHaarContraction4D.HingeRows (skewRows directed forwardSet reverseSet)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn charge_mono)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts square)
open Aperanton.WilsonHaarContraction4D.RepeatedRows (sixUp weight)
open Aperanton.WilsonHaarContraction4D.DisjointSkew (unpriced endpoint_of_remaining)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.WindEnergy (coeff)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (separated doubleRows)
open private fits from Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK spec_of_mem_descsK length_descsK
  spec_of_mem_filter)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel panel_size)
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open private required from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open Aperanton.WilsonHaarContraction4D.WindOct (admits)
open Aperanton.WilsonHaarContraction4D.WindColumn (rows of_cell)
open Aperanton.WilsonHaarContraction4D.WindStratum (other strips balance)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11



def reverseRows := rows.image Prod.swap

theorem reverse_iff {m n : Pattern} : (m, n) ∈ reverseRows ↔ (n, m) ∈ rows := by
  rw [reverseRows,Finset.mem_image]
  exact ⟨fun ⟨p,hp,h⟩ ↦ (show (n, m) = p from (congrArg Prod.swap h).symm).symm ▸ hp,
    fun h ↦ ⟨_,h,rfl⟩⟩

theorem forward {m n : Pattern} (h : (m, n) ∈ rows) : admits m n := by
  exact ((WindColumn.row_iff m n).mp h).2

theorem separated : Disjoint rows reverseRows := by
  rw [Finset.disjoint_left]
  rintro ⟨m,n⟩ h h'
  have a := WindOct.degrees (forward h)
  have b := WindOct.degrees (forward (reverse_iff.mp h'))
  omega

def part := other ∩ (rows ∪ reverseRows)
def rest := other \ (rows ∪ reverseRows)

theorem coverage {m n : Pattern} (hc : actualCell m n ≠ 0) :
    (m, n) ∈ part ↔ (m, n) ∈ other ∧ (admits m n ∨ admits n m) := by
  rw [part,Finset.mem_inter,Finset.mem_union,reverse_iff]
  exact and_congr_right fun _ ↦ or_congr
    ⟨forward, fun h ↦ of_cell h hc⟩ ⟨forward,fun h ↦ of_cell h (by rwa [actualCell_comm])⟩

private theorem two_pieces {α : Type} [DecidableEq α] (U D T : Finset α)
    (h : Disjoint D U) : Disjoint (U ∩ T) (U \ T) ∧ Disjoint (U ∩ T) D :=
  ⟨Finset.disjoint_left.mpr fun _ hp hr ↦
    (Finset.mem_sdiff.mp hr).2 (Finset.mem_inter.mp hp).2,
    h.symm.mono_left Finset.inter_subset_left⟩

theorem disjoint : Disjoint part rest ∧ Disjoint part strips :=
  two_pieces other strips (rows ∪ reverseRows) WindStratum.separate

theorem count : part.card ≤ 30597120 := by
  have h : reverseRows.card ≤ rows.card := Finset.card_image_le
  have h' : part.card ≤ (rows ∪ reverseRows).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_union_of_disjoint separated] at h'
  have h₀ := WindColumn.count
  omega

theorem upper : chargeOn part < 0.000044213296 := by
  have h (p : Pattern × Pattern) (hp : p ∈ part) : actualCell p.1 p.2 ≤ WindOct.rate := by
    rcases p with ⟨m,n⟩
    change actualCell m n ≤ WindOct.rate
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hp).2 with h|h
    · exact WindOct.cost (forward h)
    rw [actualCell_comm]
    exact WindOct.cost (forward (reverse_iff.mp h))
  refine (Finset.sum_le_sum (s := part) h).trans_lt ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hn : (part.card : ℝ) ≤ 30597120 := by exact_mod_cast count
  exact (mul_le_mul_of_nonneg_right hn (by unfold WindOct.rate; positivity)).trans_lt
    (by norm_num [WindOct.rate])

def unpaid := 0.77745 * (chargeOn strips + chargeOn rest) + chargeOn (sixUp square)

private theorem cutout {α : Type} [DecidableEq α] (A B : Finset α) :
    A \ (A ∩ B) = A \ B := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem exact_price : balance = 0.77745 * chargeOn part + unpaid := by
  have h : chargeOn rest + chargeOn part = chargeOn other := by
    have h₀ : part ⊆ other := Finset.inter_subset_left
    have h := Finset.sum_sdiff h₀ (f := fun p ↦ actualCell p.1 p.2)
    have he : other \ part = rest := cutout other (rows ∪ reverseRows)
    rw [he] at h
    exact h
  unfold balance unpaid
  rw [← h]
  ring

theorem image : SkewStripBound.remaining =
    0.77745 * chargeOn WindWindow.entries + (0.77745 * chargeOn part + unpaid) := by
  rw [← exact_price,WindStratum.exact_balance]
  unfold balance
  ring

theorem endpoint_of_unpaid (h : unpaid ≤ 0.000083701398) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply SkewStripBound.endpoint_of_balance
  rw [image]
  linarith only [WindBalance.charge,upper,h]

end
end Aperanton.WilsonHaarContraction4D.OctagonWindow
