/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.PairedSweepsAndTheTotalVariationOfTheSignedWilsonSeamSeries4D
import Aperanton.SimpleChronologicalPathsInTheSignedWilsonSeamPropagation4D

/-!
# One-sided sweeps in the Wilson seam series

The original series transports only the cut. The static test pays its
conditional variance at every relevant visit. Over all complete rounds
the sum of squares of the signed terms is bounded by the initial variance
of the cut times one round of that static cost. This bound allows arbitrarily
many returns to each link. The law is fixed within each individual box.

A selector that reads the field before choosing a link can change the Gibbs
mean. We give the obstruction whenever a visible link has positive conditional
variance and a second link is invisible to the test.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonStaticVisits
open MeasureTheory Finset
open Aperanton.Measure
open Aperanton.WilsonPropagation
open Aperanton.WilsonPairedSweeps
open Aperanton.CutSlabHeatBathCrossover4D
open private add_cross from
  Aperanton.PairedSweepsAndTheTotalVariationOfTheSignedWilsonSeamSeries4D

section Histories
variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
  (W : (S → G) → ℝ)

local notation "Y" => (S → G) → ℝ
local notation "P" => (Measure.condExp μ W)
local notation "C" => (gibbsCov μ W)
local notation "R" => (Measure.sweep μ W)
local notation "E" => (Measure.gibbs μ W)

def cost (g : Y) : List S → ℝ
  | [] => 0
  | e :: H => hit μ W e g g + cost g H

def selectTest (e j : S) (g : Y) (ω : S → G) : ℝ :=
  P (if P e g ω ≤ P j g ω then j else e) g ω

variable {W} {m M : ℝ} (hw : Measure.Weight W m M) {f g : (S → G) → ℝ} {K J : ℝ}
  (hf : Measure.Obs f K) (hg : Measure.Obs g J)

include hw hg in
theorem visit_nonneg (e : S) : 0 ≤ hit μ W e g g := by
  have hd := obs_sub hg (Measure.condExp_obs (μ := μ) hw e hg)
  simpa only [hit, ← sq] using gibbs_nonneg (μ := μ) hw (obs_sq hd) (fun _ ↦ sq_nonneg _)

include hw hg in
theorem cost_nonneg (H : List S) : 0 ≤ cost μ W g H := by
  induction H with
  | nil => exact le_rfl
  | cons e H ih => exact add_nonneg (visit_nonneg μ hw hg e) ih

omit [IsProbabilityMeasure μ] [Nonempty G] in
theorem cost_repeat (n : ℕ) : cost μ W g (fullSweeps S n) =
    (n : ℝ) * cost μ W g univ.toList := by
  have h (A B : List S) : cost μ W g (A ++ B) = cost μ W g A + cost μ W g B := by
    induction A with
    | nil => simp [cost]
    | cons e A ih => simp only [List.cons_append, cost, ih, add_assoc]
  induction n with
  | zero => simp [cost, fullSweeps]
  | succ n ih =>
    rw [fullSweeps, h, ih, Nat.cast_succ]
    ring

include hw hf hg in
theorem static_loss (H : List S) :
    (through μ W H f g) ^ 2 ≤ (C f f - C (R H f) (R H f)) * cost μ W g H := by
  induction H generalizing f with
  | nil => simp [through, cost]
  | cons e H ih =>
    have hp := Measure.condExp_obs (μ := μ) hw e hf
    have hd := obs_sub hf hp
    have he := obs_sub hg (Measure.condExp_obs (μ := μ) hw e hg)
    have hc : hit μ W e f g ^ 2 ≤ hit μ W e f f * hit μ W e g g := by
      simpa only [hit, ← sq] using gibbs_cauchy_schwarz μ hw hd he
    have h := add_cross (visit_nonneg μ hw hf e) (visit_nonneg μ hw hg e)
      (sharp_loss μ hw hp hp H).1 (cost_nonneg μ hw hg H) hc (ih hp)
    rw [paired_hit μ hw hf hf, sub_add_sub_cancel] at h
    rw [through, cost, Measure.sweep]
    exact h

include hw hf hg in
theorem round_squares :
    Summable (fun n ↦ (term μ W f g n) ^ 2) ∧
      (∑' n, (term μ W f g n) ^ 2) ≤ C f f * cost μ W g univ.toList := by
  have hs := (expansion μ hw hf hf).mul_right (cost μ W g univ.toList)
  have hb (n : ℕ) : (term μ W f g n) ^ 2 ≤
      step μ W id f f n * cost μ W g univ.toList := by
    have hp := Measure.sweep_obs (μ := μ) hw (fullSweeps S n) hf
    unfold term step
    rw [paired_eq μ hw hp hp]
    exact static_loss μ hw hp hg _
  have hsum : Summable (fun n ↦ (term μ W f g n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hb hs.summable
  exact ⟨hsum, hasSum_le hb hsum.hasSum hs⟩

include hw hg in
/-- Choosing the more favorable projection on each field breaks stationarity
as soon as one link sees the test and another leaves it unchanged. -/
theorem selected_mean (e j : S) (he : 0 < hit μ W e g g) (hj : P j g = g) :
    E g < E (selectTest μ W e j g) := by
  let a := P e g
  let b := selectTest μ W e j g
  have ha : Measure.Obs a J := Measure.condExp_obs hw e hg
  have hb' (ω : S → G) : b ω = max (a ω) (g ω) := by
    unfold b selectTest a
    rw [hj]
    split
    next h => rw [hj, max_eq_right h]
    next h => exact (max_eq_left (le_of_not_ge h)).symm
  have hb : Measure.Obs b J := by
    have h : b = fun ω ↦ max (a ω) (g ω) := funext hb'
    rw [h]
    exact ⟨ha.meas.max hg.meas, fun ω ↦ by
      rcases le_total (a ω) (g ω) with h₁ | h₁
      · rw [max_eq_right h₁]; exact hg.bd ω
      · rw [max_eq_left h₁]; exact ha.bd ω⟩
  have hd := obs_sub hg ha
  have hu := obs_smul (2 * J) (obs_sub (obs_sub (obs_smul 2 hb) ha) hg)
  have hc : 0 ≤ E (fun ω ↦
      2 * J * (2 * b ω - a ω - g ω) - (g ω - a ω) ^ 2) := by
    apply gibbs_nonneg hw (obs_sub hu (obs_sq hd))
    intro ω
    rw [hb']
    have hm : |g ω - a ω| ≤ 2 * J := by simpa only [two_mul] using hd.bd ω
    have hh := mul_le_mul_of_nonneg_right hm (abs_nonneg (g ω - a ω))
    rw [← sq, sq_abs] at hh
    rcases le_total (a ω) (g ω) with h | h
    · rw [max_eq_right h]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
      linarith only [hh]
    · rw [max_eq_left h]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
      linarith only [hh]
  rw [Measure.gibbs_sub hw hu (obs_sq hd), gibbs_smul,
    Measure.gibbs_sub hw (obs_sub (obs_smul 2 hb) ha) hg,
    Measure.gibbs_sub hw (obs_smul 2 hb) ha, gibbs_smul] at hc
  have ea : E a = E g := Measure.gibbs_condExp hw e hg
  rw [ea] at hc
  have hp : 0 < E (fun ω ↦ (g ω - a ω) ^ 2) := by simpa only [hit, a, sq] using he
  change E g < E b
  by_contra! hn
  have hle : 2 * E b - E g - E g ≤ 0 := by linarith
  linarith only [hc, hp, mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg.nonneg_K) hle]

end Histories

section Seam
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DefectSlopeLocalShift4D
open private cutMidSlab_weight from Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelFun continuous_levelFun)
open Aperanton.WeightedMoveCurvature4D (weightedMove)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

open private unchanged from
  Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D

theorem middle_invisible {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) (τ u : ℝ) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (e : Link4D N)
    (he : ∀ p ∈ midSlabPlaquettes4D N L, e ∉ plaqBoundary p) :
    Measure.condExp (probHaar G) (cutMidSlabBoltzmann4D L s β τ u) e
      (middle L s β N) = middle L s β N := by
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  obtain ⟨m, M, hw⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  exact funext (unchanged hw s β e _ he)

theorem middle_cost_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) (τ u : ℝ) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (e : Link4D N)
    (he : ∀ p ∈ midSlabPlaquettes4D N L, e ∉ plaqBoundary p) :
    hit (probHaar G) (cutMidSlabBoltzmann4D L s β τ u) e
      (middle L s β N) (middle L s β N) = 0 := by
  unfold hit
  simp_rw [middle_invisible hs β L τ u e he, sub_self, mul_zero]
  exact Measure.gibbs_zero_fun _

/-- The one-sided terms used by weightedMove_seam_series, in their original order. -/
theorem seam_round_squares {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) (τ u : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
    let f := cut L s β N
    let g := middle L s β N
    Summable (fun n ↦ (term (probHaar G) W f g n) ^ 2) ∧
      (∑' n, (term (probHaar G) W f g n) ^ 2) ≤
        gibbsCov (probHaar G) W f f * cost (probHaar G) W g univ.toList := by
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  obtain ⟨m, M, hw⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  exact round_squares (probHaar G) hw
    (obs_smul β (obs_finset_sum (cutPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p))
    (obs_smul β (obs_finset_sum (midSlabPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p))

/-- In the two-seam law itself, already a single link carrying a
nonconstant continuous test permits field-dependent selection to bias the mean. -/
theorem adaptive_link {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) (τ u : ℝ) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    {e j : Link4D N} (hej : e ≠ j) {a : G → ℝ} (ha : Continuous a)
    {x y : G} (hxy : a x ≠ a y) :
    let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
    let g := fun U : Link4D N → G ↦ a (U e)
    Measure.gibbs (probHaar G) W g <
      Measure.gibbs (probHaar G) W (selectTest (probHaar G) W e j g) := by
  let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
  let g := fun U : Link4D N → G ↦ a (U e)
  let q := Measure.condExp (probHaar G) W e g
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ z, |s z| ≤ b := fun z ↦ hb (Set.mem_range_self z)
  obtain ⟨m, M, hw⟩ : ∃ m M, Measure.Weight W m M :=
    cutMidSlab_weight (N := N) L hs hb β τ u
  have hW : Continuous W := by
    unfold W cutMidSlabBoltzmann4D
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦ ?_)
    exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hc : Continuous g := ha.comp (continuous_apply e)
  obtain ⟨K, hK⟩ := (isCompact_range hc.abs).bddAbove
  have hg : Measure.Obs g K :=
    ⟨hc.measurable, fun U ↦ hK (Set.mem_range_self U)⟩
  apply selected_mean (probHaar G) hw hg e j
  · have hu : Continuous (fun p : (Link4D N → G) × G ↦ Function.update p.1 e p.2) :=
      continuous_fst.update e continuous_snd
    have hz : Continuous (Measure.zsite (probHaar G) W e) :=
      continuous_integral_compact (probHaar G) (fun U z ↦ W (Function.update U e z)) (hW.comp hu)
    have hq : Continuous q := by
      refine continuous_integral_compact (probHaar G)
        (fun U z ↦ Measure.cond (probHaar G) W e U z * g (Function.update U e z)) ?_
      exact ((hW.comp hu).div (hz.comp continuous_fst)
        (fun p ↦ (Measure.zsite_pos hw e p.1).ne')).mul (hc.comp hu)
    have ht : ∃ U, g U ≠ q U := by
      by_contra! heq
      have h (z : G) : a z = q (fun _ ↦ 1) := by
        have h₁ := heq (Function.update (fun _ ↦ 1) e z)
        simpa only [g, Function.update_self, q, Measure.condExp_update] using h₁
      exact hxy ((h x).trans (h y).symm)
    obtain ⟨U, hU⟩ := ht
    have hμ : (Measure.conf (S := Link4D N) (probHaar G)).IsOpenPosMeasure := by
      unfold Measure.conf
      infer_instance
    have hcont := hW.mul ((hc.sub hq).mul (hc.sub hq))
    have hd := obs_sub hg (Measure.condExp_obs (μ := probHaar G) hw e hg)
    unfold hit Measure.gibbs
    apply div_pos _ (Measure.integral_W_pos hw)
    exact integral_pos_of_integrable_nonneg_nonzero (x := U) hcont
      (Measure.integrable_W_mul hw (obs_mul hd hd))
      (fun V ↦ mul_nonneg (hw.pos V).le (mul_self_nonneg _))
      (mul_ne_zero (hw.pos U).ne' (mul_ne_zero (sub_ne_zero.mpr hU) (sub_ne_zero.mpr hU)))
  · funext U
    unfold Measure.condExp
    have hi (z : G) : g (Function.update U j z) = g U := by
      simp only [g, Function.update_of_ne hej]
    simp_rw [hi]
    rw [integral_mul_const, Measure.cond_integral hw, one_mul]

end Seam
end Aperanton.WilsonStaticVisits
