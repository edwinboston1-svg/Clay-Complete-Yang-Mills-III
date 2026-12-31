/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedWilsonComparisonBelowAnInverseBlockingThresholdOfSU24D
import Aperanton.ColdSetStructure4D
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.PerfectDecimation
import Aperanton.SU2StapledNormalizer4D

/-!
# A common cold side through every SU(2) blocking in the decimation window

The normalized Haar integral of exp(t χ) controls both the range of the first
convolution square and the height of the fourth power at the identity. Its
logarithm is at most t²/2. The second square then places the first blocked
log weight in an interval of length 512 β⁴. Every later level contracts.

Together with the decimation estimate on the original lattice this bounds
the signed integral through every level with a common starting side. The
normalized coarse peak remains above the inverse threshold throughout an
interval where the coarse box defect goes to zero.
-/

set_option autoImplicit false

open MeasureTheory Real Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.EachZoom4D
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelDefect levelDefect_zero)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open Aperanton.SU2StapledNormalizer4D (peak peak_deriv)
open Aperanton.SU2HaarBesselEnclosure4D (su2CharRatio1_two_sided_bounds)
open Aperanton.BondMoveDecimation4D (hconv)
open Aperanton.WilsonTransverseBoundary (halfLog)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (convLog conv4)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (integral_comp_mul_inv abs_hconv_self_le)
open private itg actual follow common_side to_all_sides half_range from
  Aperanton.SignedWilsonComparisonBelowAnInverseBlockingThresholdOfSU24D

namespace Aperanton.WilsonInverseStep
noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

/-- The Haar logarithmic moment of the trace in the defining representation. -/
theorem log_haar_char_le {t : ℝ} (ht : 0 ≤ t) :
    log (∫ x, exp (t * χ x) ∂μ₀) ≤ t ^ 2 / 2 := by
  let F (s : ℝ) := peak s + s ^ 2 / 2 - 2 * s
  have hd (s : ℝ) : HasDerivAt F
      (s - 2 * SU2HaarBesselEnclosure4D.su2CharRatio1 (2 * s)) s := by
    refine (((peak_deriv s).add ((hasDerivAt_pow 2 s).div_const 2)).sub
      ((hasDerivAt_id' s).const_mul 2)).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hd x).deriv]
    linarith only [(su2CharRatio1_two_sided_bounds (by positivity : 0 < 2 * x)).2.1]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : F 0 = 0 := by simp [F, peak]
  rw [hz] at h
  unfold F peak at h
  linarith

private lemma half_range_wilson {β : ℝ} (hb : 0 ≤ β) (x y : G) :
    halfLog (fun z ↦ 4 * (β * χ z)) x - halfLog (fun z ↦ 4 * (β * χ z)) y ≤
      32 * β ^ 2 := by
  let W := fun z ↦ 4 * (β * χ z)
  let f := fun z ↦ exp (W z)
  have hw : Continuous W := continuous_const.mul
    (continuous_const.mul (continuous_charPlaq G su2FundRep))
  have hf : Continuous f := Real.continuous_exp.comp hw
  have hzero : ∫ z, W z ∂μ₀ = 0 := by
    unfold W
    rw [integral_const_mul, integral_const_mul, Psychrotes.integral_charPlaq_eq_zero
      (by norm_num) su2FundRep su2FundRep_isSubspaceIrreducible]
    ring
  have hmin (p : G) : 1 ≤ hconv G f f p := by
    have hc : Continuous fun z ↦ W (p * z⁻¹) := hw.comp (continuous_const.mul continuous_inv)
    have hh : Continuous fun z ↦ f (p * z⁻¹) := hf.comp (continuous_const.mul continuous_inv)
    have ha := integral_mono (μ := μ₀)
      (itg (show Continuous fun z ↦ W (p * z⁻¹) + W z + 1 from
        (hc.add hw).add continuous_const))
      (itg (show Continuous fun z ↦ f (p * z⁻¹) * f z from hh.mul hf))
      (fun z ↦ by
        dsimp only [f]
        rw [← exp_add]
        exact add_one_le_exp _)
    rw [integral_add (f := fun z ↦ W (p * z⁻¹) + W z) (itg (hc.add hw))
      (integrable_const _),
      integral_add (itg hc) (itg hw), integral_comp_mul_inv W p, hzero, integral_const,
      probReal_univ, one_smul, zero_add, zero_add] at ha
    exact ha
  have hmax := (le_abs_self _).trans (abs_hconv_self_le hf x)
  have hsq (z : G) : f z ^ 2 = exp (8 * β * χ z) := by
    unfold f W
    rw [sq, ← exp_add]
    congr 1
    ring
  simp_rw [hsq] at hmax
  have hu := (log_le_log (lt_of_lt_of_le zero_lt_one (hmin x)) hmax).trans
    (log_haar_char_le (by positivity : 0 ≤ 8 * β))
  change log (hconv G f f x) - log (hconv G f f y) ≤ _
  linarith only [hu, log_nonneg (hmin y)]

/-- The first blocked Wilson log weight has oscillation at most 512 β⁴. -/
theorem first_range {β : ℝ} (hb : 0 ≤ β) (x y : G) :
    energy β 1 x - energy β 1 y ≤ 512 * β ^ 4 := by
  let W := fun z ↦ 4 * (β * χ z)
  let U := halfLog W
  have hw : Reached fun z ↦ exp (W z) := (actual hb 0).four
  have he : (fun z ↦ exp (U z)) = hconv G (fun z ↦ exp (W z)) (fun z ↦ exp (W z)) := by
    funext z
    exact exp_log (hw.conv.pos z)
  have hu : Reached fun z ↦ exp (U z) := by rw [he]; exact hw.conv
  have eq (p : G) : halfLog U p = energy β 1 p := by
    rw [halfLog, he]
    change _ = convLog (fun z ↦ β * χ z) 4 0 p
    simp only [convLog, conv4, W, zero_mul, add_zero]
  rw [← eq, ← eq]
  exact (half_range hu (half_range_wilson hb) x y).trans_eq (by ring)

/-- From 1/38 onwards the coarse peak test cannot certify the initial level. -/
theorem coarse_peak_visible {β : ℝ} (hl : 1 / 38 ≤ β) :
    threshold (budget β 0) ≤ excess (energy β 1) := by
  have hb : 0 ≤ β := by linarith
  have hr := actual hb 0
  have hs := follow hb 0
  refine peak_survives_blocking hr hs.2 hs.1 ?_
  have hi : Integrable (fun x : G ↦ exp (4 * β * χ x)) μ₀ :=
    itg (Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G su2FundRep)))
  have hm : Monotone peak := by
    refine monotone_of_deriv_nonneg (fun t ↦ (peak_deriv t).differentiableAt) fun t ↦ ?_
    rw [(peak_deriv t).deriv]
    linarith only [(SU2HaarBesselEnclosure4D.su2WeylI0_pos_and_ratio_lt_one (2 * t)).2.2]
  have hlog := log_haar_char_le (by norm_num : (0 : ℝ) ≤ 4 * (1 / 38))
  have hv := hm (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 4))
  unfold peak at hv
  change 6 / 5 ≤ (∫ x, exp (4 * (β * χ x)) ∂μ₀)⁻¹ * exp (4 * (β * χ 1))
  simp_rw [← mul_assoc, CentreFluxSU2Sectors4D.charPlaq_one]
  rw [inv_mul_eq_div, ← exp_log (integral_exp_pos hi), ← exp_sub]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [hv, hlog]

/-- The signed integral and the box comparison decay at the same rate at every level. -/
theorem uniform_cold_at_all_levels :
    ∃ M : ℕ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 → ∀ k j N : ℕ, ∀ [NeZero N],
      2 ^ j * M ≤ N →
        |weightedMove χ β k N| ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) ∧
        levelDefect χ β k N ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) := by
  obtain ⟨M, hm, hs⟩ := common_side
  obtain ⟨T, ht⟩ := PerfectCoverDecimation4D.su2_cold_window_le_241
  refine ⟨M + T, by omega, fun β hb hu k j N _ hn ↦ ?_⟩
  have hd (l : ℕ) : ∀ x y, energy β (l + 1) x - energy β (l + 1) y ≤ 11 / 100 := by
    induction l with
    | zero =>
      have hp := pow_le_pow_left₀ hb hu 4
      exact fun x y ↦ (first_range hb x y).trans (by linarith only [hp])
    | succ l ih =>
      exact fun x y ↦ (blocking_range (actual hb (l + 1)) ih x y).trans (by norm_num)
  have hbox (l n : ℕ) (h : 2 ^ j * (M + T) ≤ n) :
      0 ≤ levelDefect χ β l n ∧ levelDefect χ β l n ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) := by
    cases l with
    | zero =>
      apply to_all_sides hb 0 (M := M + T) (by omega) _ j n h
      rw [levelDefect_zero]
      exact ht _ (by omega) _ hb (by linarith)
    | succ l =>
      apply to_all_sides hb (l + 1) hm _ j n
        ((Nat.mul_le_mul_left _ (Nat.le_add_right M T)).trans h)
      rw [levelDefect_eq χ hb]
      exact hs _ (actual hb _).cont_energy (hd l)
  have h1 := hbox k (2 * N) (by omega)
  have h2 := hbox (k + 1) N hn
  rw [weightedMove_eq (continuous_charPlaq G su2FundRep) (charPlaq_conj G su2FundRep) hb]
  exact ⟨abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩,
    (hbox k N hn).2⟩

/-- All levels satisfy the cold test at the same side. In particular there is
no index with a hot fine level on every side followed by a cold coarse level. -/
theorem no_hot_level_in_window :
    ∃ N : ℕ, 0 < N ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 → ∀ k : ℕ,
      levelDefect χ β k N ≤ 1 / 80 := by
  obtain ⟨M, hm, hs⟩ := uniform_cold_at_all_levels
  have hn : 0 < 2 ^ 2 * M := by positivity
  let _ : NeZero (2 ^ 2 * M) := ⟨hn.ne'⟩
  exact ⟨_, hn, fun β hb hu k ↦ (hs β hb hu k 2 _ le_rfl).2.trans (by norm_num)⟩

/-- Throughout this interval the next box defect tends to zero even though
the next normalized peak is at least as high as the inverse threshold. -/
theorem coarse_cold_with_visible_peak {β : ℝ} (hl : 1 / 38 ≤ β) (hu : β ≤ 241 / 2000) :
    Tendsto (fun N : ℕ ↦ levelDefect χ β 1 N) atTop (𝓝 0) ∧
      threshold (budget β 0) ≤ excess (energy β 1) := by
  refine ⟨?_, coarse_peak_visible hl⟩
  have hb : 0 ≤ β := by linarith
  obtain ⟨N, hn, hs⟩ := no_hot_level_in_window
  have h := hs β hb hu 1
  simp_rw [levelDefect_eq χ hb] at h ⊢
  exact Cold.dies (actual hb 1) ⟨_, hn, h.trans_lt (by norm_num)⟩

end
end Aperanton.WilsonInverseStep
