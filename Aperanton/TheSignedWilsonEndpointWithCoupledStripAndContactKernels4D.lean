/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoDirectionsOfRefreshmentAcrossTheWholeWilsonStripRemainder4D

/-!
# The surviving strip and contact groups in the signed full-period comparison
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WilsonBlockLedger
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.WilsonHaarContraction4D.JointScreen (Entry)
open Aperanton.WilsonHaarContraction4D.JointWilsonFrame
open Aperanton.WilsonHaarContraction4D.OctagonGram (Certified)
open Aperanton.WilsonHaarContraction4D.OctagonLedger (beyond)
open Aperanton.WilsonHaarContraction4D.StripChord (plan aggregate cost_le legal envelopeStrip)
open Aperanton.WilsonHaarContraction4D.WindStratum (strips)
open Aperanton.WilsonHaarContraction4D.AllSlabs (surplus)
open Aperanton.WilsonHaarContraction4D.JointTransfer (loss)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ


open scoped Classical in
def simplePart := beyond.filter Certified

def allOther := beyond \ simplePart

/-- The second clause contains every repeated or unlisted sector that has
no simple description. The third clause has coefficient one. -/
def unexpanded :=
  0.77745 * (envelopeStrip + aggregate simplePart plan (fun _ ↦ 1) +
    JointScreen.grouped allOther (fun _ ↦ false)) +
    JointScreen.grouped (RepeatedRows.sixUp Rooted.square) (fun _ ↦ true)

def upperCost := 0.77745 * OctagonLedger.total + unexpanded

theorem masks (p : Entry) :
    (p ∈ simplePart ↔ p ∈ beyond ∧ Certified p) ∧
    (p ∈ allOther ↔ p ∈ beyond ∧ ¬ Certified p) := by
  classical
  simp only [simplePart,allOther,Finset.mem_sdiff,Finset.mem_filter]
  tauto

theorem separate : Disjoint simplePart allOther ∧ Disjoint strips beyond := by
  have ht : beyond ⊆ WindStratum.other :=
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans
      (Finset.sdiff_subset.trans Finset.sdiff_subset)))
  exact ⟨Finset.disjoint_left.mpr fun _ hp hq ↦ (Finset.mem_sdiff.mp hq).2 hp,
    WindStratum.separate.mono_right ht⟩

private lemma cut {α : Type} [DecidableEq α] (D W : Finset α) (h : W ⊆ D) (f : α → ℝ) :
    (∑ p ∈ D, f p) = (∑ p ∈ W, f p) + (∑ p ∈ D \ W, f p) := by
  rw [add_comm,Finset.sum_sdiff h]

theorem balance : OctagonLedger.balance ≤ unexpanded := by
  classical
  have hc : chargeOn beyond = chargeOn simplePart + chargeOn allOther :=
    cut beyond simplePart (Finset.filter_subset _ _) (fun p ↦ actualCell p.1 p.2)
  have hx : chargeOn simplePart ≤ aggregate simplePart plan (fun _ ↦ 1) :=
    cost_le _ _ _ (fun _ ↦ zero_lt_one) fun p hp ↦ legal (((masks p).1.mp hp).2)
  rw [OctagonLedger.balance,unexpanded,JointScreen.total,JointScreen.total,hc,← add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add StripChord.strip hx) le_rfl) (by norm_num)) le_rfl

theorem bound : OctagonWindow.unpaid ≤ upperCost := by
  rw [OctagonLedger.ledger,upperCost]
  exact add_le_add (mul_le_mul_of_nonneg_left OctagonLedger.cover.1 (by norm_num)) balance

theorem ceiling : upperCost < 0.000069815526 + unexpanded :=
  add_lt_add_of_lt_of_le OctagonLedger.cover.2 le_rfl

private lemma carry :
    WindStratum.balance - 0.000118075025 ≤ upperCost - 0.000083701398 := by
  rw [OctagonWindow.exact_price]
  linarith only [OctagonWindow.upper,bound]

/-- Full-period denominator and the same mismatch square, with no reuse of the
earlier subtraction. The sign of the upper bound remains to be established. -/
theorem signed_image :
    0.0652384720077 * (0.06605317 * (0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.598)) ≤
      0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (1.28627 * (0.06605717 * (upperCost - 0.000083701398))) := by
  refine WindStratum.signed_image.trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left carry (by norm_num)) (by norm_num)) (by positivity)

end
end Aperanton.WilsonHaarContraction4D.WilsonBlockLedger
