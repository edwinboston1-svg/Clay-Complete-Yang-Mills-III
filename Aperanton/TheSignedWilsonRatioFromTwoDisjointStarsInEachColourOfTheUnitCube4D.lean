/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedWilsonRatioThroughTheSixthMomentOfTheFirstBlockedWeightOfSU24D

/-!
# Two disjoint stars in each colour of the unit spatial cube

Partition directed links by the antipodal pair containing their source. Each class
has six distinct leaves, separate from the two centres. Integration at the leaves
gives the fourth Haar moment to the sixth power for each class. This controls
the signed partition ratio of the actual first blocked Wilson weight.

For β ≤ 41/200, its unit defect is at most 67/500. Six doublings give a
cold box at side 64. The estimate of the energy range after a second
blocking then covers all subsequent levels. The level-zero estimate
continues to use the Wilson row through 1870267/10000000.
-/

set_option autoImplicit false
open Aperanton.FifteenDoubles4D (turn)

open MeasureTheory Real Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.EachZoom4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D (far far_ne_of_two_le atS card_atS_le)
open Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D (abs_integral_prod_le)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (integral_comp_mul_inv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelDefect)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open private actual range_at normalized_peak thick_facts from
  Aperanton.SignedWilsonComparisonBelowAnInverseBlockingThresholdOfSU24D

namespace Aperanton.WilsonInverseStep
noncomputable section
open private ci moment_pos spatial slice_lower from
  Aperanton.TheSignedPartitionRatiosOnOneSliceOfTheSU2WilsonHierarchy4D
section
local notation "M" => (fun _ : Fin 3 ↦ (2 : ℕ))
local notation "C" => (ZMod 2 × ZMod 2)
private def colour (e : Link3D M) : C := (e.1 1 - e.1 0, e.1 2 - e.1 0)

set_option maxHeartbeats 1000000 in
-- The 24 × 24 ordered pairs of links on the unit slice.
private lemma leaves : ∀ e f : Link3D M, colour e = colour f →
    f.1 ≠ far e ∧ (far f = far e → f = e) := by decide +kernel

private lemma six : ∀ c : C,
    (Finset.univ.filter (fun e : Link3D M ↦ colour e = c)).card = 6 := by decide +kernel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
local notation "μ₀" => probHaar G

private def starMoment (f : G → ℝ) (j : ℕ) := ∫ x, f x ^ j ∂μ₀

set_option maxHeartbeats 800000 in
-- Integrate the six leaves of each pair of stars and combine four colours by Hölder.
omit [T2Space G] in
private lemma gauge_four (W : Ways G) (V : Link3D M → G) :
    (∫ g, ∏ e, W.wt (V e * (gauge3D g V e)⁻¹) ∂siteHaar3D G M) ≤
      starMoment W.wt 4 ^ 6 := by
  let F (e : Link3D M) (g : Site3D M → G) := W.wt (V e * (gauge3D g V e)⁻¹)
  have hc (e : Link3D M) : Continuous (F e) := by
    unfold F gauge3D
    exact W.cont_wt.comp (continuous_const.mul
      (((continuous_apply e.1).mul continuous_const).mul (continuous_apply (far e)).inv).inv)
  let P (S : Finset (Link3D M)) (g : Site3D M → G) := ∏ e ∈ S, F e g ^ 4
  have hP (S) : Continuous (P S) := continuous_finsetProd _ fun e _ ↦ (hc e).pow 4
  have leaf (c : C) (S : Finset (Link3D M)) (hs : ∀ f ∈ S, colour f = c) :
      (∫ g, P S g ∂siteHaar3D G M) = starMoment W.wt 4 ^ S.card := by
    induction S using Finset.induction_on with
    | empty => simp [P]
    | @insert e S hn ih =>
      have he := hs e (Finset.mem_insert_self _ _)
      have hr (f) (hf : f ∈ S) := hs f (Finset.mem_insert_of_mem hf)
      have hd (g : Site3D M → G) (z : G) : P S (Function.update g (far e) z) = P S g := by
        refine Finset.prod_congr rfl fun f hf ↦ ?_
        have hh := leaves e f (he.trans (hr f hf).symm)
        have hx : far f ≠ far e := fun h ↦ hn ((hh.2 h) ▸ hf)
        simp only [F, gauge3D, show shiftSite3D f.1 f.2 = far f from rfl,
          Function.update_of_ne hh.1, Function.update_of_ne hx]
      have hi (g : Site3D M → G) :
          (∫ z, F e (Function.update g (far e) z) ^ 4 ∂μ₀) = starMoment W.wt 4 := by
        unfold starMoment
        rw [← integral_mul_right_eq_self (μ := μ₀) (fun x ↦ W.wt x ^ 4) ((V e)⁻¹ * (g e.1)⁻¹),
          ← integral_mul_left_eq_self (μ := μ₀)
            (fun z ↦ W.wt (z * ((V e)⁻¹ * (g e.1)⁻¹)) ^ 4) (V e)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [F, gauge3D, show shiftSite3D e.1 e.2 = far e from rfl,
          Function.update_of_ne (leaves e e rfl).1, Function.update_self, mul_inv_rev, inv_inv,
          mul_assoc]
      rw [siteHaar3D, integral_eq_integral_integral_update μ₀ (far e)
        (hP (insert e S)).measurable (ci (hP (insert e S)))]
      have hh (x : Site3D M → G) : P (insert e S) x = F e x ^ 4 * P S x := Finset.prod_insert hn
      simp_rw [hh, hd, integral_mul_const, hi, integral_const_mul]
      rw [Finset.card_insert_of_notMem hn, pow_succ']
      exact congrArg (starMoment W.wt 4 * ·) (ih hr)
  let A (c : C) := Finset.univ.filter (fun e : Link3D M ↦ colour e = c)
  let H (c : C) (g : Site3D M → G) := ∏ e ∈ A c, F e g
  have hH (c) : Continuous (H c) := continuous_finsetProd _ fun e _ ↦ hc e
  have hi (c) :
      (∫ g, |H c g| ^ 4 ∂(Measure.pi fun _ : Site3D M ↦ μ₀)) = starMoment W.wt 4 ^ 6 := by
    have he (g) : |H c g| ^ 4 = P (A c) g := by
      rw [abs_of_pos (show 0 < H c g from Finset.prod_pos fun e _ ↦ W.pos _)]
      exact (Finset.prod_pow (A c) 4 (fun e ↦ F e g)).symm
    simp_rw [he]
    rw [← six c]
    exact leaf c (A c) fun _ h ↦ (Finset.mem_filter.mp h).2
  have hk (i : Site3D M) :
      (Finset.univ.filter (fun _ : C ↦ i ∈ (Finset.univ : Finset (Site3D M)))).card ≤ 4 := by
    simp
  have h := abs_integral_prod_le μ₀ Finset.univ (fun _ : C ↦ Finset.univ) (f := H)
    (fun c _ ↦ (hH c).measurable)
    (fun c _ x y hy ↦ congrArg _ (funext fun i ↦ hy i (Finset.mem_univ _)))
    (m := 4) (by decide) hk (fun c _ ↦ ci ((hH c).abs.pow 4))
  have he (g) : (∏ c, H c g) = ∏ e, F e g := Finset.prod_fiberwise _ colour (fun e ↦ F e g)
  simp_rw [he, hi, Finset.prod_const, Finset.card_univ] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [show Fintype.card C = 4 by simp, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

set_option maxHeartbeats 440000 in
-- Exchange of two compact integrals with the full sum over slice labels.
private lemma slice_star (W : Ways G) :
    (step M W).trace ≤ spatial M W *
      starMoment W.wt 4 ^ 6 := by
  change (∑ i, step M W i i) ≤ _
  simp_rw [← integral_feat_mul_freeFeat]
  have h (i : SliceWay M W) : Continuous (fun V ↦ feat W i V * freeFeat W i V) :=
    (continuous_feat W i).mul (continuous_freeFeat W i)
  unfold spatial
  rw [← integral_finsetSum _ (fun i _ ↦ ci (h i)), ← integral_mul_const]
  refine integral_mono (ci (continuous_finsetSum _ fun i _ ↦ h i))
    (ci (((continuous_rootFaces W).pow 2).mul continuous_const)) fun V ↦ ?_
  have hc (i : SliceWay M W) :
      Continuous (fun g ↦ feat W i V * feat W i (gauge3D g V)) :=
    continuous_const.mul ((continuous_feat W i).comp
      ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const)))
  simp only [freeFeat, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ ↦ ci (hc i))]
  have he (g : Site3D M → G) :
      (∑ i, feat W i V * feat W i (gauge3D g V)) =
        rootFaces W V ^ 2 * ∏ e, W.wt (V e * (gauge3D g V e)⁻¹) := by
    simp_rw [W.split]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [feat, rootFaces_gauge, Finset.prod_mul_distrib]
    ring
  simp_rw [he, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (gauge_four W V) (sq_nonneg _)

set_option maxHeartbeats 440000 in
-- Logarithms of both traces and normalization by the common spatial factor.
private lemma star_two (W : Ways G) :
    2 * log (totOf W.wt 1 M 0) - log (totOf W.wt 2 M 0) ≤
      12 * (log (starMoment W.wt 4) - 4 * log (starMoment W.wt 1)) := by
  classical
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  have hu : totOf W.wt 1 M 0 ≤ spatial M W *
      starMoment W.wt 4 ^ 6 := by
    rw [totOf_eq_trace_pow W, ht, turnOf_zero, Matrix.mul_one, pow_one]
    exact slice_star W
  have hl : (spatial M W * starMoment W.wt 1 ^ Fintype.card (Link3D M)) ^ 2 ≤
      totOf W.wt 2 M 0 := by
    rw [totOf_eq_trace_pow W, ht, turnOf_zero, Matrix.mul_one]
    exact slice_lower M W
  have hp := totOf_pos W.cont_wt W.pos 1 M 0
  have h4 : 0 < starMoment W.wt 4 := moment_pos W.cont_wt W.pos 4
  have h1 : 0 < starMoment W.wt 1 := moment_pos W.cont_wt W.pos 1
  have hs : 0 < spatial M W := pos_of_mul_pos_left (hp.trans_le hu) (by positivity)
  have hu' := log_le_log hp hu
  have hl' := log_le_log (by positivity) hl
  rw [log_mul hs.ne' (by positivity), log_pow] at hu'
  rw [log_pow, log_mul hs.ne' (by positivity), log_pow] at hl'
  rw [show Fintype.card (Link3D M) = 24 by simp [Link3D, Site3D]] at hl'
  push_cast at hl' hu'
  linarith only [hu', hl']

/-- The spatial integral cancels, and each colour factors into six Haar moments. -/
theorem unit_defect_four {V : G → ℝ} (hr : Reached fun x ↦ exp (V x)) :
    swapDefect4D G V 1 1 ≤ 12 * (log (∫ x, exp (V x) ^ 4 ∂μ₀) - 4 * log (∫ x, exp (V x) ∂μ₀)) := by
  obtain ⟨W, B, hB, hW⟩ := hr.near
  have hl (n : ℕ) : Tendsto (fun i ↦ log (starMoment (W i).wt n)) atTop
      (𝓝 (log (starMoment (fun x ↦ exp (V x)) n))) := by
    apply (Real.continuousAt_log (moment_pos hr.cont hr.pos n).ne').tendsto.comp
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ n)
      (fun i ↦ (show Continuous (fun x ↦ (W i).wt x ^ n) from
        (W i).cont_wt.pow n).aestronglyMeasurable) (integrable_const _)
      (fun i ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ (hW x).pow n)
    rw [Real.norm_of_nonneg (pow_nonneg ((W i).pos x).le n)]
    exact pow_le_pow_left₀ ((W i).pos x).le (hB i x) n
  have ht := le_of_tendsto_of_tendsto' (tendsto_keptOf hr.cont hr.pos hB hW 1)
    (((hl 4).sub ((hl 1).const_mul 4)).const_mul 12)
    (fun i ↦ star_two (W i))
  simpa only [keptOf_exp, starMoment, pow_one] using ht

end

open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D (spinChar_tilted_inv)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D
  (integral_hconv_eq_mul)
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (conv4 convLog)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (conv4_const_mul)
open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D (su2_window_1870267)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelDefect levelDefect_zero)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open private actual common_side to_all_sides itg from
  Aperanton.SignedWilsonComparisonBelowAnInverseBlockingThresholdOfSU24D

open private law_cont law_pos from
  Aperanton.TheFourConvolvedSpinsAndTheSignedWilsonRatioThroughAllLevelsOfSU24D

open private spin_mean four_pos_scale from
  Aperanton.TheSignedWilsonRatioThroughTheSixthMomentOfTheFirstBlockedWeightOfSU24D

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

set_option maxHeartbeats 1800000 in
-- Exact rational evaluation of the two ballot columns and the tail.
private lemma moment_rows {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 41 / 50) :
    |spinLevel 1 t| ≤ 372 / 1000 ∧ |spinLevel 2 t| ≤ 1 / 10 ∧
      ∀ m : ℕ, 3 ≤ m → |spinLevel m t| ≤ 27 / 1000 := by
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · rw [abs_of_nonneg (spinLevel_one_nonneg ht)]
    exact spinLevel_one_le (K := 12) ht hu (by norm_num)
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · exact spinLevel_two_le (K := 12) ht hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
  · by_cases h : 6 ≤ m
    · have he : tiltPoly 6 m (41 / 50) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [ballot_eq_zero ((Finset.mem_range.mp hn).trans_le h), Nat.cast_zero, mul_zero]
      refine (abs_spinLevel_le m (K := 6) ht hu (by norm_num)).trans ?_
      rw [he, div_le_iff₀ (by positivity)]
      have he' : (6 : ℝ) ≤ m := by exact_mod_cast h
      norm_num [Nat.factorial]
      linarith
    · interval_cases m <;>
        refine (abs_spinLevel_le _ (K := 10) ht hu (by norm_num)).trans ?_ <;>
        norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial]

private def tailRow (m : ℕ) : ℝ :=
  if m = 2 then 1 / 10 else 27 / 1000

set_option maxHeartbeats 700000 in
-- Sum the eleven rational bounds including the uniform truncation error.
/-- Uniform distance of the normalized convolution from its first two characters. -/
theorem star_remainder {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 41 / 50) (p : G) :
    |conv4 (spinDensity t) p - 1 - 2 * spinLevel 1 t ^ 4 * spinChar 1 p| ≤ 15 / 10000 := by
  obtain ⟨-, h2, hm⟩ := moment_rows ht hu
  have hrow (n : ℕ) : |spinLevel (n + 2) t| ≤ tailRow (n + 2) := by
    unfold tailRow
    split_ifs with he
    · rwa [he]
    · exact hm _ (by omega)
  have h := spin_cut_four (N := 12) (t := t)
    (by rw [abs_of_nonneg ht]; norm_num; linarith) p
  let F (m : ℕ) := ((m : ℝ) + 1) * spinLevel m t ^ 4 * spinChar m p
  let B (n : ℕ) := ((↑(n + 2) : ℝ) + 1) ^ 2 * tailRow (n + 2) ^ 4
  have he (n : ℕ) : |F (n + 2)| ≤ B n := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hrow n) 4
    have hq := abs_spinChar_le (n + 2) p
    unfold F B
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 2) + 1)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hs : |∑ n ∈ Finset.range 11, F (n + 2)| ≤ ∑ n ∈ Finset.range 11, B n :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ he n)
  have hc : cutErr (12 + 1) t ≤ cutErr (12 + 1) (41 / 50) := by
    unfold cutErr
    rw [abs_of_nonneg ht, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 50)]
    gcongr
  have hn : cutErr (12 + 1) (41 / 50) + ∑ n ∈ Finset.range 11, B n ≤ 15 / 10000 := by
    norm_num [cutErr, B, tailRow, Finset.sum_range_succ, Nat.factorial]
  change |conv4 (spinDensity t) p - ∑ m : Fin (12 + 1), F m| ≤ _ at h
  rw [Fin.sum_univ_eq_sum_range F, Finset.sum_range_succ',
    Finset.sum_range_succ' (fun n ↦ F (n + 1)) 11,
    show F 0 = 1 by simp [F, spinLevel_zero, spinChar_zero],
    show F (0 + 1) = 2 * spinLevel 1 t ^ 4 * spinChar 1 p by norm_num [F]] at h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1, (abs_le.mp hs).1, hn, hc],
    by linarith only [(abs_le.mp h).2, (abs_le.mp hs).2, hn, hc]⟩

private lemma fourth_poly {x z : ℝ} (hz : |z| ≤ 77 / 1000)
    (hr : |x - z| ≤ 15 / 10000) :
    (1 + x) ^ 4 ≤ 1 + 4 * x + (64 / 10) * (z ^ 2 + 24 / 100000) := by
  have hx : |x| ≤ 8 / 100 := by
    rw [abs_le] at hz hr ⊢
    constructor <;> linarith
  have hs : x ^ 2 ≤ z ^ 2 + 24 / 100000 := by
    have h := mul_le_mul hr ((abs_add_le x z).trans (add_le_add hx hz))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    linarith only [(abs_le.mp h).2]
  have hp : x ^ 2 ≤ (8 / 100 : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hh : 6 + 4 * x + x ^ 2 ≤ 64 / 10 := by linarith only [(abs_le.mp hx).2, hp]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x), hs]

private lemma spin_main {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 41 / 50) :
    0 ≤ 2 * spinLevel 1 t ^ 4 ∧ 2 * spinLevel 1 t ^ 4 ≤ 384 / 10000 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (moment_rows ht hu).1 4
  rw [← abs_pow] at h
  exact ⟨by positivity, by linarith only [(abs_le.mp h).2]⟩

private lemma spin_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 41 / 50) (x : G) :
    |2 * spinLevel 1 t ^ 4 * spinChar 1 x| ≤ 77 / 1000 := by
  have h := spin_main ht hu
  rw [abs_mul, abs_of_nonneg h.1]
  exact (mul_le_mul h.2 (abs_spinChar_le 1 x) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Haar averaging keeps the exact second moment 1 of the fundamental character. -/
theorem spin_fourth {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 41 / 50) :
    ∫ x, conv4 (spinDensity t) x ^ 4 ∂μ₀ ≤ 1 + 67 / 6000 := by
  let f := conv4 (spinDensity t)
  let a := 2 * spinLevel 1 t ^ 4
  let z (x : G) := a * spinChar 1 x
  have hc := continuous_hconv G (law_cont t) (law_cont t)
  have hf : Continuous f := continuous_hconv G hc hc
  have hz : Continuous z := continuous_const.mul (continuous_spinChar _)
  have hz2 : (∫ x, z x ^ 2 ∂μ₀) = a ^ 2 := by
    simp_rw [z, mul_pow, sq (spinChar _ _), integral_const_mul,
      integral_spinChar_mul_self, mul_one]
  have hm : (∫ x, f x ∂μ₀) = 1 := spin_mean t
  have ha (x : G) : f x ^ 4 ≤ 4 * f x + (64 / 10) * z x ^ 2 - (3 - (64 / 10) * (24 / 100000)) := by
    have he := fourth_poly (x := f x - 1) (z := z x) (spin_small ht hu x)
      (star_remainder ht hu x)
    rw [show 1 + (f x - 1) = f x by ring] at he
    linarith only [he]
  have h6 : Integrable (fun x ↦ 4 * f x) μ₀ := itg (continuous_const.mul hf)
  have hsq : Integrable (fun x ↦ (64 / 10) * z x ^ 2) μ₀ := itg (continuous_const.mul (hz.pow 2))
  have h := integral_mono (itg (show Continuous fun x ↦ f x ^ 4 from hf.pow 4))
    ((h6.add hsq).sub (integrable_const _)) ha
  change (∫ x, f x ^ 4 ∂μ₀) ≤
    ∫ x, 4 * f x + (64 / 10) * z x ^ 2 - (3 - (64 / 10) * (24 / 100000)) ∂μ₀ at h
  rw [integral_sub (f := fun x ↦ 4 * f x + (64 / 10) * z x ^ 2) (h6.add hsq)
    (integrable_const _), integral_add h6 hsq, integral_const_mul, integral_const_mul,
    hm, hz2, integral_const, probReal_univ, one_smul] at h
  have h0 : a ^ 2 ≤ (384 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (spin_main ht hu).1 (spin_main ht hu).2 _
  exact h.trans (by linarith only [h0])

variable {β : ℝ}

/-- The spatial integral cancels on the unit box before the spin bound is applied. -/
theorem star_first_unit (hb : 0 ≤ β) (hu : β ≤ 41 / 200) :
    levelDefect χ β 1 1 ≤ 67 / 500 := by
  let t := 4 * β
  let c := tiltZ χ t ^ 4
  have hp : 0 < c := pow_pos (law_pos t) _
  have hm : (∫ p, exp (energy β 1 p) ∂μ₀) = c := by
    simp_rw [four_pos_scale hb, integral_const_mul, spin_mean, mul_one]
    rfl
  have h6 : (∫ p, exp (energy β 1 p) ^ 4 ∂μ₀) ≤ c ^ 4 * (1 + 67 / 6000) := by
    simp_rw [four_pos_scale hb, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (spin_fourth (by positivity) (by linarith)) (by positivity)
  have ht : 0 < ∫ p, exp (energy β 1 p) ^ 4 ∂μ₀ := by
    simp_rw [← exp_nat_mul]
    exact integral_exp_pos (itg (Real.continuous_exp.comp
      (continuous_const.mul (actual hb 1).cont_energy)))
  have h := log_le_log ht h6
  rw [log_mul (by positivity) (by norm_num), log_pow] at h
  have hh := unit_defect_four (actual hb 1)
  rw [hm] at hh
  rw [levelDefect_eq χ hb]
  change swapDefect4D G (energy β 1) 1 1 ≤ _
  push_cast at h hh
  linarith only [h, hh, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 67 / 6000)]

theorem star_first_side_64 (hb : 0 ≤ β) (hu : β ≤ 41 / 200) :
    levelDefect χ β 1 64 ≤ 1 / 80 := by
  have h (j : ℕ) : 71 / 10 * levelDefect χ β 1 (2 ^ j) ≤ (119 / 125 : ℝ) ^ (2 ^ j : ℕ) := by
    induction j with
    | zero => norm_num; linarith only [star_first_unit hb hu]
    | succ j ih =>
      have h0 : 0 ≤ levelDefect χ β 1 (2 ^ j) := by
        rw [levelDefect_eq χ hb]; exact defect_nonneg (actual hb _) _
      have hsmall : levelDefect χ β 1 (2 ^ j) < 7 / 50 := by
        have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 119 / 125)
          (by norm_num) (show 1 ≤ 2 ^ j from Nat.succ_le_of_lt (by positivity : 0 < 2 ^ j))
        rw [pow_one] at hh
        linarith only [ih, hh]
      have hd := (ZoomSevenFiftieths4D.levelDefect_double_pairs su2FundRep hb 1 _).1 hsmall
      rw [pow_succ' 2 j, pow_mul']
      linarith only [hd, pow_le_pow_left₀ (by positivity) ih 2]
  have h6 := h 6
  norm_num at h6
  linarith only [h6]

/-- Oscillation after a single blocking, uniformly up to 41/200. -/
theorem star_first_range (hb : 0 ≤ β) (hu : β ≤ 41 / 200) (x y : G) :
    energy β 1 x - energy β 1 y ≤ 18 / 100 := by
  have hd (p : G) : |conv4 (spinDensity (4 * β)) p - 1| ≤ 8 / 100 := by
    have ht : 0 ≤ 4 * β := by positivity
    have ht' : 4 * β ≤ 41 / 50 := by linarith
    have h1 := abs_le.mp (star_remainder ht ht' p)
    have h2 := abs_le.mp (spin_small ht ht' p)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 (p q : G) : energy β 1 p - energy β 1 q ≤ 18 / 100 := by
    rw [sub_le_iff_le_add, ← exp_le_exp, exp_add, four_pos_scale hb, four_pos_scale hb,
      mul_left_comm (exp (18 / 100))]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (law_pos _).le 4)
    refine le_trans (b := 108 / 100) (by linarith only [(abs_le.mp (hd p)).2]) ?_
    exact le_trans (by norm_num : (108 : ℝ) / 100 ≤ (18 / 100 + 1) * (92 / 100))
      (mul_le_mul (add_one_le_exp _) (by linarith only [(abs_le.mp (hd q)).1])
        (by norm_num) (exp_pos _).le)
  exact h1 x y

/-- One starting side for all positive levels through 41/200. At level zero
the strict Wilson row gives the same result through 1870267/10000000. -/
theorem signed_window_stars :
    ∃ M : ℕ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 41 / 200 →
      ∀ k : ℕ, (k ≠ 0 ∨ β ≤ 1870267 / 10000000) →
      ∀ i N : ℕ, ∀ [NeZero N], 2 ^ i * M ≤ N →
        levelDefect χ β k N ≤ 25 * (1 / 11) ^ (2 ^ i : ℕ) ∧
        exp (-(25 * (1 / 11) ^ (2 ^ i : ℕ))) ≤
          boxRatio β k (2 * N) / boxRatio β (k + 1) N ∧
        boxRatio β k (2 * N) / boxRatio β (k + 1) N ≤
          exp (25 * (1 / 11) ^ (2 ^ i : ℕ)) := by
  obtain ⟨M, hm, hs⟩ := common_side
  obtain ⟨T, ht⟩ := su2_window_1870267
  refine ⟨M + T + 64, by omega, fun β hb hu k hk i N _ hn ↦ ?_⟩
  have hd (j : ℕ) : ∀ x y, energy β (j + 2) x - energy β (j + 2) y ≤ 11 / 100 := by
    induction j with
    | zero =>
      exact fun x y ↦ (blocking_range (actual hb 1) (star_first_range hb hu) x y).trans
        (by norm_num)
    | succ j ih =>
      exact fun x y ↦ (blocking_range (actual hb (j + 2)) ih x y).trans (by norm_num)
  have hbox (l n : ℕ) (hl : l ≠ 0 ∨ β ≤ 1870267 / 10000000)
      (h : 2 ^ i * (M + T + 64) ≤ n) :
      0 ≤ levelDefect χ β l n ∧ levelDefect χ β l n ≤ 25 * (1 / 11) ^ (2 ^ i : ℕ) := by
    cases l with
    | zero =>
      apply to_all_sides hb 0 (M := M + T + 64) (by omega) _ i n h
      rw [levelDefect_zero]
      exact ht _ (by omega) _ hb (hl.resolve_left (by simp))
    | succ j =>
      cases j with
      | zero =>
        exact to_all_sides hb 1 (M := 64) (by decide) (star_first_side_64 hb hu) i n
          ((Nat.mul_le_mul_left _ (show 64 ≤ M + T + 64 by omega)).trans h)
      | succ j =>
        apply to_all_sides hb (j + 2) hm _ i n
          ((Nat.mul_le_mul_left _ (show M ≤ M + T + 64 by omega)).trans h)
        rw [levelDefect_eq χ hb]
        exact hs _ (actual hb _).cont_energy (hd j)
  have ha := hbox k (2 * N) hk (by omega)
  have hc := hbox (k + 1) N (.inl (by omega)) hn
  rw [(signed_ratio hb k N).1, weightedMove_eq (continuous_charPlaq G su2FundRep)
    (charPlaq_conj G su2FundRep) hb, exp_le_exp, exp_le_exp]
  exact ⟨(hbox k N hk hn).2, by linarith only [ha.2, hc.1], by linarith only [ha.1, hc.2]⟩

/-- A fine level hot on every side is excluded throughout the whole
initial Wilson interval. Above that interval through 41/200 only level
zero can be hot. This conclusion does not need coldness at the next level. -/
theorem no_hot_level_stars (hb : 0 ≤ β) (hu : β ≤ 41 / 200) (k : ℕ)
    (hk : k ≠ 0 ∨ β ≤ 1870267 / 10000000) :
    ¬ ∀ N : ℕ, 0 < N → 21 / 200 ≤ levelDefect χ β k N := by
  intro h
  obtain ⟨M, hm, ha⟩ := signed_window_stars
  have hn : 0 < 2 ^ 2 * M := by positivity
  let _ : NeZero (2 ^ 2 * M) := ⟨hn.ne'⟩
  exact (h _ hn).not_gt ((ha β hb hu k hk 2 _ le_rfl).1.trans_lt (by norm_num))

end
end Aperanton.WilsonInverseStep
