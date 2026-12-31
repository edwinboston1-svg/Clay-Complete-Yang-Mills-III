/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D

/-!
# Repeated links in the actual seam covariance

Apply each conditional projection to both tests. One step removes exactly the
same signed hit as projecting just the first test at that step. The entire
history on both tests enters the next step. Every revisit spends variance
from the two remaining tests. This bounds the sum of the absolute values of
all individual hits by the geometric mean of the variance losses for every
finite history and by half the initial variance sum through infinitely
many sweeps. The bound retains the box dependence of the two variances.

The four series for the Wilson move use a common pair of seam parameters,
including at nonlinear levels. Their signs are preserved before summation.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonPairedSweeps
open MeasureTheory Finset
open Aperanton.Measure
open Aperanton.WilsonPropagation
open Aperanton.CutSlabHeatBathCrossover4D

section Pairs
variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
  (W : (S → G) → ℝ)

local notation "Y" => (S → G) → ℝ
local notation "P" => (Measure.condExp μ W)
local notation "C" => (gibbsCov μ W)
local notation "R" => (Measure.sweep μ W)

/-- With φ = id this adds the signed hits. With φ = abs this charges each
individual hit before summing. -/
def paired (φ : ℝ → ℝ) : List S → Y → Y → ℝ
  | [], _, _ => 0
  | e :: H, f, g => φ (hit μ W e f g) + paired φ H (P e f) (P e g)

def step (φ : ℝ → ℝ) (f g : Y) (n : ℕ) : ℝ :=
  paired μ W φ univ.toList (R (fullSweeps S n) f) (R (fullSweeps S n) g)

variable {W} {m M : ℝ} (hw : Measure.Weight W m M) {f g : (S → G) → ℝ} {K J : ℝ}
  (hf : Measure.Obs f K) (hg : Measure.Obs g J)

omit [DecidableEq S] [IsProbabilityMeasure μ] [Nonempty G] in
private lemma flip (a b : Y) : C a b = C b a := by
  unfold gibbsCov
  exact congrArg (Measure.gibbs μ W) (funext fun _ ↦ mul_comm _ _)

include hw hf hg in
theorem paired_hit (e : S) :
    hit μ W e f g = C f g - C (P e f) (P e g) := by
  have hp := Measure.condExp_obs (μ := μ) hw e hf
  have hz := hit_eq μ hw hg hp e
  have h0 : hit μ W e g (P e f) = 0 := by
    unfold hit
    simp_rw [condExp_condExp_obs hw, sub_self, mul_zero]
    exact gibbs_const μ hw 0
  rw [h0, flip μ g, flip μ (P e g)] at hz
  rw [hit_eq μ hw hf hg, sub_eq_zero.mp hz.symm]

include hw hf hg in
theorem paired_eq (H : List S) :
    paired μ W id H f g = C f g - C (R H f) (R H g) := by
  induction H generalizing f g with
  | nil => simp [paired, Measure.sweep]
  | cons e H ih =>
    rw [paired, id_eq, paired_hit μ hw hf hg,
      ih (Measure.condExp_obs hw e hf) (Measure.condExp_obs hw e hg), Measure.sweep,
      Measure.sweep]
    ring

include hw hf hg in
theorem adjoint_link (e : S) : C (P e f) g = C f (P e g) := by
  have h := hit_eq μ hw hf hg e
  have k := hit_eq μ hw hg hf e
  have hsym : hit μ W e g f = hit μ W e f g :=
    congrArg (Measure.gibbs μ W) (funext fun _ ↦ mul_comm _ _)
  rw [hsym, flip μ g f, flip μ (P e g) f] at k
  linarith only [h, k]

include hw hf hg in
theorem adjoint_history (H : List S) : C (R H f) g = C f (R H.reverse g) := by
  induction H generalizing f with
  | nil => rfl
  | cons e H ih =>
    rw [Measure.sweep, ih (Measure.condExp_obs hw e hf), List.reverse_cons,
      sweep_append_lists, adjoint_link μ hw hf (Measure.sweep_obs hw _ hg),
      Measure.sweep, Measure.sweep]

include hw hf hg in
/-- Moving the second history to the first side reverses its order. -/
theorem through_palindrome (H : List S) :
    paired μ W id H f g = through μ W (H ++ H.reverse) f g := by
  rw [paired_eq μ hw hf hg, through_eq μ hw hf hg, sweep_append_lists,
    adjoint_history μ hw (Measure.sweep_obs hw _ hf) hg, List.reverse_reverse]

private lemma add_cross {a b x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a ^ 2 ≤ x * y) (hb : b ^ 2 ≤ u * v) :
    (a + b) ^ 2 ≤ (x + u) * (y + v) := by
  have h : 2 * a * b ≤ x * v + y * u := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hx hv) (mul_nonneg hy hu))
    have hmul := mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hx hy)
    nlinarith only [hmul, sq_nonneg (x * v - y * u)]
  nlinarith only [ha, hb, h]

include hw hf hg in
/-- Sharp loss bound, with absolute values inside the sum of mixed defects. -/
theorem sharp_loss (H : List S) :
    0 ≤ C f f - C (R H f) (R H f) ∧
    0 ≤ C g g - C (R H g) (R H g) ∧
    (paired μ W abs H f g) ^ 2 ≤
      (C f f - C (R H f) (R H f)) * (C g g - C (R H g) (R H g)) := by
  induction H generalizing f g with
  | nil => simp [paired, Measure.sweep]
  | cons e H ih =>
    have hp := Measure.condExp_obs (μ := μ) hw e hf
    have hq := Measure.condExp_obs (μ := μ) hw e hg
    obtain ⟨hu, hv, hb⟩ := ih hp hq
    have ha := obs_sub hf hp
    have hd := obs_sub hg hq
    have hx : 0 ≤ hit μ W e f f := by
      simpa only [hit, ← sq] using gibbs_nonneg (μ := μ) hw (obs_sq ha) (fun _ ↦ sq_nonneg _)
    have hy : 0 ≤ hit μ W e g g := by
      simpa only [hit, ← sq] using gibbs_nonneg (μ := μ) hw (obs_sq hd) (fun _ ↦ sq_nonneg _)
    have h : |hit μ W e f g| ^ 2 ≤ hit μ W e f f * hit μ W e g g := by
      simpa only [sq_abs, hit, ← sq] using gibbs_cauchy_schwarz μ hw ha hd
    have hsum := add_cross hx hy hu hv h hb
    rw [paired_hit μ hw hf hf] at hx hsum
    rw [paired_hit μ hw hg hg] at hy hsum
    rw [paired, Measure.sweep, Measure.sweep]
    exact ⟨by linarith only [hx, hu], by linarith only [hy, hv],
      by simpa only [sub_add_sub_cancel] using hsum⟩

include hw hf hg in
theorem total_variation (H : List S) :
    2 * paired μ W abs H f g ≤
      (C f f - C (R H f) (R H f)) + (C g g - C (R H g) (R H g)) := by
  obtain ⟨hx, hy, h⟩ := sharp_loss μ hw hf hg H
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  nlinarith only [h, sq_nonneg ((C f f - C (R H f) (R H f)) - (C g g - C (R H g) (R H g)))]

include hw hf hg in
theorem covariance_loss (H : List S) :
    |C f g - C (R H f) (R H g)| ≤ Real.sqrt
      ((C f f - C (R H f) (R H f)) * (C g g - C (R H g) (R H g))) := by
  have h (H : List S) (a b : Y) :
      |paired μ W id H a b| ≤ paired μ W abs H a b := by
    induction H generalizing a b with
    | nil => simp [paired]
    | cons e H ih =>
      rw [paired, paired, id_eq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (ih _ _))
  rw [← paired_eq μ hw hf hg]
  exact (h H f g).trans (Real.le_sqrt_of_sq_le (sharp_loss μ hw hf hg H).2.2)

omit [DecidableEq S] in
private lemma nextRound (n : ℕ) :
    fullSweeps S (n + 1) = fullSweeps S n ++ univ.toList := by
  induction n with
  | zero => simp [fullSweeps]
  | succ n ih =>
    change univ.toList ++ fullSweeps S (n + 1) = (univ.toList ++ fullSweeps S n) ++ univ.toList
    rw [ih, List.append_assoc]

include hw hf hg in
theorem expansion : HasSum (step μ W id f g) (C f g) := by
  let q := 1 - (m / M) ^ (univ : Finset S).toList.length
  let E (n : ℕ) := C (R (fullSweeps S n) f) (R (fullSweeps S n) g)
  let ω : S → G := fun _ ↦ Classical.arbitrary G
  have hM : 0 < M := (hw.pos ω).trans_le (hw.hi ω)
  have h₀ : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (div_nonneg hw.mpos.le hM.le)
    ((div_le_one hM).mpr ((hw.lo ω).trans (hw.hi ω))))
  have h₁ : q < 1 := sub_lt_self _ (pow_pos (div_pos hw.mpos hM) _)
  have hr : Summable E := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one h₀ h₁).mul_right (2 * K)).mul_right (2 * J)) ?_
    intro n
    rw [Real.norm_eq_abs]
    exact remainder_le μ hw hf (Measure.sweep_obs hw _ hg) n
  have hu := hr.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hr.hasSum)
  rw [sum_range_one, sub_sub_cancel] at hu
  have ht : step μ W id f g = fun n ↦ E n - E (n+1) := by
    funext n
    unfold step E
    rw [paired_eq μ hw (Measure.sweep_obs hw _ hf) (Measure.sweep_obs hw _ hg),
      nextRound, sweep_append_lists, sweep_append_lists]
  rw [ht]
  exact hu

include hw hf hg in
theorem all_visits :
    Summable (step μ W abs f g) ∧
    2 * ∑' n, step μ W abs f g n ≤ C f f + C g g := by
  have h0 (H : List S) (a b : Y) : 0 ≤ paired μ W abs H a b := by
    induction H generalizing a b with
    | nil => exact le_rfl
    | cons e H ih => exact add_nonneg (abs_nonneg _) (ih _ _)
  have hs := (expansion μ hw hf hf).add (expansion μ hw hg hg)
  have hb (n : ℕ) : 2 * step μ W abs f g n ≤ step μ W id f f n + step μ W id g g n := by
    unfold step
    rw [paired_eq μ hw (Measure.sweep_obs hw _ hf) (Measure.sweep_obs hw _ hf),
      paired_eq μ hw (Measure.sweep_obs hw _ hg) (Measure.sweep_obs hw _ hg)]
    exact total_variation μ hw (Measure.sweep_obs hw _ hf) (Measure.sweep_obs hw _ hg) _
  have hsum : Summable (step μ W abs f g) :=
    Summable.of_nonneg_of_le (fun _ ↦ h0 _ _ _) (fun n ↦
      (show step μ W abs f g n ≤ 2 * step μ W abs f g n by
        linarith [show 0 ≤ step μ W abs f g n from h0 _ _ _]).trans (hb n)) hs.summable
  exact ⟨hsum, hasSum_le hb (hsum.hasSum.mul_left 2) hs⟩

end Pairs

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

def seam (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (τ u : ℝ) (n : ℕ) : ℝ :=
  2 * step (probHaar G) (cutMidSlabBoltzmann4D L s β τ u) id
    (cut L s β (boxHalf4D L)) (middle L s β (boxHalf4D L)) n -
    step (probHaar G) (cutMidSlabBoltzmann4D L s β τ u) id
      (cut L s β (boxFull4D L)) (middle L s β (boxFull4D L)) n

/-- Absolute summability before any cancellation among individual link hits,
with the variance cost assessed only once for the entire infinite sequence. -/
theorem seam_visits {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (τ u : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
    let f := cut L s β N
    let g := middle L s β N
    HasSum (step (probHaar G) W id f g) (gibbsCov (probHaar G) W f g) ∧
    Summable (step (probHaar G) W abs f g) ∧
    2 * ∑' n, step (probHaar G) W abs f g n ≤
      gibbsCov (probHaar G) W f f + gibbsCov (probHaar G) W g g := by
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  obtain ⟨m, M, hw⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  have hf := obs_smul β (obs_finset_sum (cutPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p)
  have hg := obs_smul β (obs_finset_sum (midSlabPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p)
  exact ⟨expansion (probHaar G) hw hf hg, all_visits (probHaar G) hw hf hg⟩

theorem seam_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (τ u : ℝ) :
    HasSum (seam s β L τ u) (seamResponse s β L τ u) := by
  exact ((seam_visits hs β L τ u (boxHalf4D L)).1.mul_left (2 : ℝ)).sub
    (seam_visits hs β L τ u (boxFull4D L)).1

theorem weightedMove_paired {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (k N : ℕ) [NeZero N] (hN : 6 ≤ N) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n ↦
        seam (levelFun s β (k + 1)) (levelSet β (k + 1)) N τ u n -
          seam (levelFun s β k) (levelSet β k) (2 * N) τ u n)
        (weightedMove s β k N) := by
  obtain ⟨τ, ht, u, hu, he⟩ := weightedMove_separated hs hsc hβ k N hN
  refine ⟨τ, ht, u, hu, ?_⟩
  rw [he]
  exact (seam_sum (continuous_levelFun hs β (k + 1)) _ N τ u).sub
    (seam_sum (continuous_levelFun hs β k) _ (2 * N) τ u)

end Seam
end Aperanton.WilsonPairedSweeps
