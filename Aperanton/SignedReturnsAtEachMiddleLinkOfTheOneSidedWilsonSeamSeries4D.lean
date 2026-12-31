/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.StaticTestLossAndFieldDependentSelectionInTheOriginalWilsonSeamSeries4D

/-!
# Signed returns to each link of the middle seam

Keep the original forward sweep of the cut. Sum the innovations on every
return to a particular link as functions of the same field. Pair this sum
once with the static middle innovation before using Cauchy-Schwarz.
This retains cancellation between visits and charges the static variance
only once per link over the whole history. Only middle links are needed.

At a fixed finite box the original series converges. Thus even a cofinal
bound on the grouped energies suffices, with no multiplicity cutoff or
uniform-in-volume convergence of the sweep.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonSignedReturns
open MeasureTheory Finset Filter
open Aperanton.Measure
open Aperanton.WilsonPropagation
open Aperanton.WilsonStaticVisits
open Aperanton.CutSlabHeatBathCrossover4D
open private add_cross from
  Aperanton.PairedSweepsAndTheTotalVariationOfTheSignedWilsonSeamSeries4D

section Returns
variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
  (W : (S → G) → ℝ)
local notation "Y" => (S → G) → ℝ
local notation "P" => (Measure.condExp μ W)
local notation "E" => (Measure.gibbs μ W)
local notation "C" => (gibbsCov μ W)

def collected : List S → Y → S → Y
  | [], _, _ => fun _ ↦ 0
  | e :: H, f, a => fun ω ↦ (if a = e then f ω - P e f ω else 0) +
      collected H (P e f) a ω

def cross (H : List S) (f g : Y) (a : S) : ℝ :=
  E (fun ω ↦ collected μ W H f a ω * (g ω - P a g ω))

def charge (H : List S) (f : Y) (a : S) : ℝ :=
  E (fun ω ↦ (collected μ W H f a ω) ^ 2)

variable {W} {m M : ℝ} (hw : Measure.Weight W m M) {f g : (S → G) → ℝ} {K J : ℝ}
  (hf : Measure.Obs f K) (hg : Measure.Obs g J)

omit [Fintype S] in
include hw hf in
private lemma bounded [Finite S] (H : List S) (a : S) :
    ∃ B, Measure.Obs (collected μ W H f a) B := by
  let _ := Fintype.ofFinite S
  induction H generalizing f with
  | nil => exact ⟨_, obs_const 0⟩
  | cons e H ih =>
    have hp := Measure.condExp_obs (μ := μ) hw e hf
    obtain ⟨B,hB⟩ := ih hp
    by_cases ha : a = e
    · simp only [collected, ite_eq_left ha]
      exact ⟨_, obs_add (obs_sub hf hp) hB⟩
    · simp only [collected, ite_eq_right ha, zero_add]
      exact ⟨_, hB⟩

include hw hf hg in
theorem group_by_link (H : List S) :
    through μ W H f g = ∑ a, cross μ W H f g a := by
  induction H generalizing f with
  | nil => simp [through, cross, collected, Measure.gibbs_zero_fun]
  | cons e H ih =>
    have hp := Measure.condExp_obs (μ := μ) hw e hf
    have h (a : S) : cross μ W (e :: H) f g a =
        (if a = e then hit μ W e f g else 0) + cross μ W H (P e f) g a := by
      by_cases ha : a = e
      · subst a
        obtain ⟨B,hB⟩ := bounded μ hw hp H e
        have hd := obs_sub hg (Measure.condExp_obs (μ := μ) hw e hg)
        simp only [cross, collected, ite_true, hit, add_mul]
        exact gibbs_add hw (obs_mul (obs_sub hf hp) hd) (obs_mul hB hd)
      · simp only [cross, collected, ite_eq_right ha, zero_add]
    rw [through, ih hp, sum_congr rfl (fun a _ ↦ h a), sum_add_distrib]
    simp

include hw hf hg in
private lemma grouped_cs (H : List S) (A : Finset S) :
    0 ≤ ∑ a ∈ A, charge μ W H f a ∧
    0 ≤ ∑ a ∈ A, hit μ W a g g ∧
    (∑ a ∈ A, |cross μ W H f g a|) ^ 2 ≤
      (∑ a ∈ A, charge μ W H f a) * ∑ a ∈ A, hit μ W a g g := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    obtain ⟨B,hB⟩ := bounded μ hw hf H a
    have hd := obs_sub hg (Measure.condExp_obs (μ := μ) hw a hg)
    have hx : 0 ≤ charge μ W H f a := gibbs_nonneg hw (obs_sq hB) (fun _ ↦ sq_nonneg _)
    have hy := visit_nonneg μ hw hg a
    have hc : |cross μ W H f g a| ^ 2 ≤ charge μ W H f a * hit μ W a g g := by
      simpa only [cross, charge, hit, sq_abs, ← sq] using gibbs_cauchy_schwarz μ hw hB hd
    simp only [sum_insert ha]
    exact ⟨add_nonneg hx ih.1, add_nonneg hy ih.2.1,
      add_cross hx hy ih.1 ih.2.1 hc ih.2.2⟩

include hw hf hg in
theorem localized (H : List S) (A : Finset S) (ha : ∀ a ∉ A, P a g = g) :
    |through μ W H f g| ≤ Real.sqrt
      ((∑ a ∈ A, charge μ W H f a) * ∑ a ∈ A, hit μ W a g g) := by
  have ht : (∑ a ∈ A, cross μ W H f g a) = ∑ a, cross μ W H f g a := by
    apply sum_subset (subset_univ _)
    intro a _ h
    simp only [cross, ha a h, sub_self, mul_zero, Measure.gibbs_zero_fun]
  rw [group_by_link μ hw hf hg, ← ht]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Real.le_sqrt_of_sq_le (grouped_cs μ hw hf hg H A).2.2)

include hw hf hg in
theorem limit_through :
    Tendsto (fun r ↦ through μ W (fullSweeps S r) f g) atTop (nhds (C f g)) := by
  have he (r : ℕ) : (∑ n ∈ range r, term μ W f g n) =
      through μ W (fullSweeps S r) f g := by
    induction r with
    | zero => simp [fullSweeps, through]
    | succ r ih =>
      rw [sum_range_succ, ih, term_eq μ hw hf hg, through_eq μ hw hf hg,
        through_eq μ hw hf hg]
      ring
  simpa only [he] using (propagation μ hw hf hg).tendsto_sum_nat

end Returns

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


/-- All links that can influence the static test. -/
def band (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (L : ℕ) : Finset (Link4D N) :=
  (midSlabPlaquettes4D N L).biUnion plaqBoundary

def bound (s : G → ℝ) (β : ℝ) (L : ℕ) (τ u : ℝ)
    (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (r : ℕ) : ℝ :=
  let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
  let g := middle L s β N
  Real.sqrt ((∑ a ∈ band N L, charge (probHaar G) W
    (fullSweeps (Link4D N) r) (cut L s β N) a) *
    ∑ a ∈ band N L, hit (probHaar G) W a g g)

def pairBound (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (τ u : ℝ) (r : ℕ) : ℝ :=
  2 * bound s β L τ u (boxHalf4D L) r + bound s β L τ u (boxFull4D L) r

theorem finite_box {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) (τ u : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
    let f := cut L s β N
    let g := middle L s β N
    ∃ z : ℕ → ℝ, Tendsto z atTop (nhds (gibbsCov (probHaar G) W f g)) ∧
      ∀ r, |z r| ≤ bound s β L τ u N r := by
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  obtain ⟨m, M, hw⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  have hf := obs_smul β (obs_finset_sum (cutPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p)
  have hg := obs_smul β (obs_finset_sum (midSlabPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p)
  refine ⟨_, limit_through (probHaar G) hw hf hg, fun r ↦
    localized (probHaar G) hw hf hg _ (band N L) ?_⟩
  intro a ha
  exact middle_invisible hs β L τ u a fun p hp h ↦ ha (mem_biUnion.mpr ⟨p,hp,h⟩)

theorem finite_pair {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (τ u : ℝ) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (nhds (seamResponse s β L τ u)) ∧
      ∀ r, |z r| ≤ pairBound s β L τ u r := by
  obtain ⟨x,hx,h₁⟩ := finite_box hs β L τ u (boxHalf4D L)
  obtain ⟨y,hy,h₂⟩ := finite_box hs β L τ u (boxFull4D L)
  refine ⟨_, ((tendsto_const_nhds (x := (2 : ℝ))).mul hx).sub hy, fun r ↦ ?_⟩
  refine (abs_sub _ _).trans (add_le_add ?_ (h₂ r))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (h₁ r) (by norm_num)

/-- Only cofinally many finite horizons are needed at each pair of seam
parameters. No limit exchange in the side, the level or the coupling. -/
theorem weightedMove_of_returns {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (k N : ℕ) [NeZero N] (hN : 6 ≤ N)
    (h : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ∃ᶠ r : ℕ in atTop,
        pairBound (levelFun s β (k+1)) (levelSet β (k+1)) N τ u r +
        pairBound (levelFun s β k) (levelSet β k) (2*N) τ u r ≤ 3/20) :
    -(3/20 : ℝ) ≤ weightedMove s β k N := by
  obtain ⟨τ,ht,u,hu,he⟩ := weightedMove_separated hs hsc hβ k N hN
  obtain ⟨x,hx,h₁⟩ := finite_pair (continuous_levelFun hs β (k+1))
    (levelSet β (k+1)) N τ u
  obtain ⟨y,hy,h₂⟩ := finite_pair (continuous_levelFun hs β k)
    (levelSet β k) (2*N) τ u
  rw [he]
  by_contra! hlt
  have hsmall := (hx.sub hy).eventually (gt_mem_nhds hlt)
  obtain ⟨r,hr,hbad⟩ := ((h τ ht u hu).and_eventually hsmall).exists
  change x r - y r < _ at hbad
  linarith only [hr,hbad,neg_le_of_abs_le (h₁ r), le_of_abs_le (h₂ r)]

end Seam
end Aperanton.WilsonSignedReturns
