/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheFourUpdatePartOfBothOrderedWindingAndOctagonContacts4D

/-!
# Signed conditional residues on the two physical columns
-/
set_option autoImplicit false
set_option maxRecDepth 640
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.JointScreen
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.SquareOfTheSlice4D (condList_update_of_mem)
open private cInt sp_ct physical_col fluctuation_cost fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private fix_links from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private swap replace_mean from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ


def rem (a : List E) (f : Ω → ℝ) := fun X ↦ f X - pred a f X

theorem rem_ct (a : List E) {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (rem a f) := hf.sub (ct hf a)

theorem pred_held (a : List E) (f : Ω → ℝ) : held a (pred a f) :=
  fun _ he V x ↦ condList_update_of_mem SU2Group endpointPlane a f he V x

theorem flip {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cov f g = cov g f := swap hf hg

theorem self {f : Ω → ℝ} (hf : Continuous f) : cov f f = sliceVariance f :=
  (fluctuation_pair hf hf).symm.trans (fluctuation_cost hf)

private lemma split_right (a : List E) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cov f (rem a g) = cov f g - cov f (pred a g) := by
  have hd : Continuous density := sp_ct.1.div_const _
  have hs : Continuous (source f) := hd.mul (hf.sub continuous_const)
  unfold cov rem
  simp only [mul_sub]
  exact integral_sub (cInt μ₃ (hs.mul hg)) (cInt μ₃ (hs.mul (ct hg a)))

private lemma split_left (a : List E) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cov (rem a f) g = cov f g - cov (pred a f) g := by
  rw [flip (rem_ct _ hf) hg,split_right _ hg hf,flip hf hg,flip (ct hf a) hg]

theorem orthogonal {a : List E} {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : held a g) : cov (rem a f) g = 0 := by
  rw [split_left _ hf hg,← change_left hf hg h,sub_self]

theorem shared (a : List E) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cov f g = cov (pred a f) (pred a g) + cov (rem a f) (rem a g) := by
  rw [split_right a (rem_ct a hf) hg,orthogonal hf (ct hg a) (pred_held _ _),sub_zero,
    split_left a hf hg]
  have h : cov (pred a f) g = cov (pred a f) (pred a g) :=
    replace_mean _ hg (ct hf a) (pred_held a f)
  rw [← h]
  ring

theorem variance (a : List E) {f : Ω → ℝ} (hf : Continuous f) :
    sliceVariance f = sliceVariance (pred a f) + sliceVariance (rem a f) := by
  rw [← self hf, shared a hf hf,self (ct hf _),self (rem_ct _ hf)]

/-- Either private set can meet action faces of the other. -/
theorem crossed {a b : List E} {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : held a g) (hb : held b f) :
    cov f g = cov (pred a f) (pred b g) - cov (rem a f) (rem b g) := by
  have h : cov f g = cov f (pred b g) := replace_mean _ hg hf hb
  rw [split_left a hf (rem_ct b hg),split_right b hf hg,← h,split_right b (ct hf _) hg,
    ← change_left hf hg ha]
  ring

theorem no_join {a b : List E} {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : held a g) (hb : held b f) (h : Apart a b) :
    cov (rem a f) (rem b g) = 0 := by
  linarith only [crossed hf hg ha hb,simultaneous hf hg h ha hb]

abbrev Entry := Pattern × Pattern
abbrev Key := List E × List E × List E

def signature (p : Entry) : Key :=
  ((support p.1 \ support p.2).toList,(support p.2 \ support p.1).toList,
   (support p.1 ∩ support p.2).toList)

theorem fixed (m n : Pattern) (T : Ω) :
    held (signature (m,n)).1 (physicalBlock n T) := by
  apply fix_links
  intro e he
  by_contra h
  exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

/-- Square after joining the mean and the innovation under the same law. -/
def signedPair (k : Key) (useShared : Bool) (f g : Ω → ℝ) : ℝ :=
  if useShared then
    cov (pred k.2.2 f) (pred k.2.2 g) + cov (rem k.2.2 f) (rem k.2.2 g)
  else
    cov (pred k.1 f) (pred k.2.1 g) - cov (rem k.1 f) (rem k.2.1 g)

def joined (k : Key) (b : Bool) (p : Entry) :=
  assignmentWeight p.1 * assignmentWeight p.2 *
    ∫ Z, ∫ T, signedPair k b (physicalBlock p.1 Z) (physicalBlock p.2 T) ^ 2 ∂μ₃ ∂μ₃

theorem joined_eq (p : Entry) (b : Bool) :
    joined (signature p) b p = actualCell p.1 p.2 := by
  rcases p with ⟨m,n⟩
  have h (Z T : Ω) :
      signedPair (signature (m,n)) b (physicalBlock m Z) (physicalBlock n T) =
        cov (physicalBlock m Z) (physicalBlock n T) := by
    cases b
    · exact (crossed (physical_col m Z) (physical_col n T) (fixed m n T) (fixed n m Z)).symm
    exact (shared _ (physical_col m Z) (physical_col n T)).symm
  simp only [joined,h,actualCell,cov]

open scoped Classical in
def grouped (S : Finset Entry) (choice : Key → Bool) :=
  ∑ k ∈ S.image signature, ∑ p ∈ S.filter (fun p ↦ signature p = k), joined k (choice k) p

theorem total (S : Finset Entry) (choice : Key → Bool) :
    grouped S choice = chargeOn S := by
  classical
  unfold grouped chargeOn
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image signature)
    (g := signature) (fun _ h ↦ Finset.mem_image_of_mem signature h)
    (fun p ↦ actualCell p.1 p.2)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← (Finset.mem_filter.mp hp).2, joined_eq]

theorem unpaid_grouped (choice : Key → Bool) :
    OctagonWindow.unpaid =
      0.77745 * (grouped WindStratum.strips choice + grouped OctagonWindow.rest choice) +
        grouped (RepeatedRows.sixUp Rooted.square) choice := by
  rw [total,total,total,OctagonWindow.unpaid]

end
end Aperanton.WilsonHaarContraction4D.JointScreen
