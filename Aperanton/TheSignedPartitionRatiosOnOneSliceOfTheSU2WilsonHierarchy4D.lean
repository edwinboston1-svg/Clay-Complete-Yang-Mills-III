/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedComparisonAtEveryLevelOfTheSU2WilsonHierarchyInTheDecimationWindow4D
import Aperanton.BondOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceOneSiteAtATime4D
import Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D

/-!
# Signed partition ratios on a spatial slice of the SU(2) Wilson hierarchy

The trace of one step integrates the spatial weight times a product on the
gauge variables. Each site occurs six times. In the trace of the square the
constant link modes give the square of the same spatial integral times a
Haar mean for each link. Cancelling the common integral leaves the sixth
moment divided by the sixth power of the first. Log convexity in the time
length carries this estimate from lengths one and two to N and 2N.

For log weights of oscillation d, the logarithm of the normalized moment
is at most 15 d² / 4. Once the oscillation is at most 11/100, one more
blocking makes the unit estimate small enough for every side. Doubling the
side squares the error and a further blocking raises it to the fourth power.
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
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
local notation "μ₀" => probHaar G

private lemma ci {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def moment (f : G → ℝ) (j : ℕ) := ∫ x, f x ^ j ∂μ₀

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

set_option maxHeartbeats 440000 in
-- Haar update on dependent sites and the six-coordinate Finner estimate.
private lemma gauge_sixth (hM : ∀ a, 2 ≤ M a) (W : Ways G) (V : Link3D M → G) :
    (∫ g, ∏ e, W.wt (V e * (gauge3D g V e)⁻¹) ∂siteHaar3D G M) ≤
      (moment W.wt 6 ^ ((1 : ℝ) / 6)) ^ Fintype.card (Link3D M) := by
  let F (e : Link3D M) (g : Site3D M → G) := W.wt (V e * (gauge3D g V e)⁻¹)
  let S (e : Link3D M) : Finset (Site3D M) := {e.1, far e}
  have hc (e : Link3D M) : Continuous (F e) := by
    unfold F gauge3D
    exact W.cont_wt.comp (continuous_const.mul
      (((continuous_apply e.1).mul continuous_const).mul (continuous_apply (far e)).inv).inv)
  have hd (e : Link3D M) (g h : Site3D M → G) (he : ∀ i ∈ S e, g i = h i) :
      F e g = F e h := by
    have hh : g (shiftSite3D e.1 e.2) = h (shiftSite3D e.1 e.2) := he (far e) (by simp [S])
    simp only [F, gauge3D, he e.1 (by simp [S]), hh]
  have hk (i : Site3D M) : (Finset.univ.filter (fun e ↦ i ∈ S e)).card ≤ 6 := by
    simpa only [atS, S, Finset.mem_insert, Finset.mem_singleton, eq_comm] using
      card_atS_le Finset.univ i
  have hi (e : Link3D M) :
      (∫ g, |F e g| ^ 6 ∂(Measure.pi fun _ : Site3D M ↦ μ₀)) = moment W.wt 6 := by
    have hh : Continuous (fun g ↦ |F e g| ^ 6) := (hc e).abs.pow 6
    rw [integral_eq_integral_integral_update μ₀ e.1 hh.measurable (ci hh)]
    have hi' (g : Site3D M → G) :
        (∫ z, |F e (Function.update g e.1 z)| ^ 6 ∂μ₀) = moment W.wt 6 := by
      unfold moment
      rw [← integral_comp_mul_inv (fun x ↦ W.wt x ^ 6) (V e * g (far e) * (V e)⁻¹)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [abs_of_pos (show 0 < F e (Function.update g e.1 z) from W.pos _)]
      change W.wt (V e * (Function.update g e.1 z e.1 * V e *
        (Function.update g e.1 z (far e))⁻¹)⁻¹) ^ 6 = _
      rw [Function.update_self, Function.update_of_ne (far_ne_of_two_le hM e)]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    simp_rw [hi']
    simp
  have h := abs_integral_prod_le μ₀ Finset.univ S (f := F) (fun e _ ↦ (hc e).measurable)
    (fun e _ ↦ hd e) (m := 6) (by decide) hk (fun e _ ↦ ci ((hc e).abs.pow 6))
  simp_rw [hi, Finset.prod_const, Finset.card_univ] at h
  exact (le_abs_self _).trans (by norm_num only [Nat.cast_ofNat] at h; exact h)

private def spatial (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) :=
  ∫ V, rootFaces W V ^ 2 ∂sliceHaar3D G M

set_option maxHeartbeats 440000 in
-- Exchange of two compact integrals with the full sum over slice labels.
private lemma slice_upper (hM : ∀ a, 2 ≤ M a) (W : Ways G) :
    (step M W).trace ≤ spatial M W *
      (moment W.wt 6 ^ ((1 : ℝ) / 6)) ^ Fintype.card (Link3D M) := by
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
  exact mul_le_mul_of_nonneg_left (gauge_sixth hM W V) (sq_nonneg _)

set_option maxHeartbeats 440000 in
-- Expansion of the product of the Haar means over all slice labels.
private lemma unit_vector (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) :
    ∃ p : SliceWay M W → ℝ, (∑ i, p i * p i) = moment W.wt 1 ^ Fintype.card (Link3D M) ∧
      ∀ V : Link3D M → G, (∑ i, p i * freeFeat W i V) =
        rootFaces W V * moment W.wt 1 ^ Fintype.card (Link3D M) := by
  let m (i : W.way) := ∫ y, W.fn i y ∂μ₀
  have hi (z : G) : ∑ i, m i * W.fn i z = moment W.wt 1 := by
    simp only [moment, pow_one, m]
    rw [← integral_comp_mul_inv W.wt z]
    simp_rw [W.split]
    rw [integral_finsetSum _ fun i _ ↦ ci
      (show Continuous (fun y ↦ W.fn i z * W.fn i y) from continuous_const.mul (W.cont i))]
    simp_rw [integral_const_mul, mul_comm (W.fn _ z)]
  have hh : ∑ i, m i * m i = moment W.wt 1 := by
    have h : (∫ z, ∑ i, m i * W.fn i z ∂μ₀) = moment W.wt 1 := by simp_rw [hi]; simp
    rw [integral_finsetSum _ fun i _ ↦ ci
      (show Continuous (fun z ↦ m i * W.fn i z) from continuous_const.mul (W.cont i))] at h
    simp_rw [integral_const_mul] at h
    exact h
  refine ⟨fun i ↦ ∏ e, m (i e), ?_, fun V ↦ ?_⟩
  · have h := Fintype.prod_sum (fun (_ : Link3D M) i ↦ m i * m i)
    simpa only [hh, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib] using h.symm
  have hc (i : SliceWay M W) :
      Continuous (fun g ↦ (∏ e, m (i e)) * feat W i (gauge3D g V)) :=
    continuous_const.mul ((continuous_feat W i).comp
      ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const)))
  simp only [freeFeat, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ ↦ ci (hc i))]
  have he (g : Site3D M → G) :
      (∑ i : SliceWay M W, (∏ e, m (i e)) * feat W i (gauge3D g V)) =
        rootFaces W V * moment W.wt 1 ^ Fintype.card (Link3D M) := by
    have h := Fintype.prod_sum (fun (e : Link3D M) i ↦ m i * W.fn i (gauge3D g V e))
    simp only [hi, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [feat, rootFaces_gauge, mul_left_comm]
  simp_rw [he]
  simp

omit [T2Space G] in
private lemma moment_pos {f : G → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) (n : ℕ) :
    0 < moment f n := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have h : (∫ _ : G, f x ^ n ∂μ₀) ≤ moment f n :=
    integral_mono (integrable_const _) (ci (hc.pow n))
      (fun y ↦ pow_le_pow_left₀ (hp x).le (isMinOn_iff.mp hx y (Set.mem_univ _)) _)
  exact (pow_pos (hp x) n).trans_le (by simpa using h)

set_option maxHeartbeats 440000 in
-- Cauchy–Schwarz on pairs of labels and the two finite matrix sums.
open scoped Classical in
private lemma slice_lower (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (W : Ways G) :
    (spatial M W * moment W.wt 1 ^ Fintype.card (Link3D M)) ^ 2 ≤
      (step M W ^ 2).trace := by
  classical
  let c := moment W.wt 1 ^ Fintype.card (Link3D M)
  have hc : 0 < c := pow_pos (moment_pos W.cont_wt W.pos _) _
  obtain ⟨p, hpp, hp⟩ := unit_vector M W
  let a (i : SliceWay M W × SliceWay M W) := p i.1 * p i.2
  let b (i : SliceWay M W × SliceWay M W) := step M W i.1 i.2
  have haa : (∑ i, a i ^ 2) = c ^ 2 := by
    unfold c
    rw [← hpp, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [a]; ring
  have hbb : (∑ i, b i ^ 2) = (step M W ^ 2).trace := by
    rw [Fintype.sum_prod_type, sq (step M W)]
    change _ = ∑ i, (step M W * step M W) i i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he : step M W j i = step M W i j :=
      integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
    rw [he]
    exact sq _
  have hab : (∑ i, a i * b i) = spatial M W * c ^ 2 := by
    let H (i : SliceWay M W × SliceWay M W) (V : Link3D M → G) :=
      a i * (freeFeat W i.1 V * freeFeat W i.2 V)
    have hH (i) : Continuous (H i) := continuous_const.mul
      ((continuous_freeFeat W i.1).mul (continuous_freeFeat W i.2))
    have he (V : Link3D M → G) : (∑ i, H i V) = rootFaces W V ^ 2 * c ^ 2 := by
      rw [← mul_pow, show rootFaces W V * c = _ from (hp V).symm, sq,
        Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [H, a]
        ring
    unfold spatial
    rw [← integral_mul_const]
    simp_rw [← he]
    rw [integral_finsetSum _ fun i _ ↦ ci (hH i)]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [haa, hbb, hab] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  refine le_trans (le_of_eq ?_) h
  change c ^ 2 * (spatial M W * c) ^ 2 = _
  ring

set_option maxHeartbeats 440000 in
-- Logarithms of both traces and normalization by the common spatial factor.
private lemma first_two (hM : ∀ a, 2 ≤ M a) (W : Ways G) :
    2 * log (totOf W.wt 1 M 0) - log (totOf W.wt 2 M 0) ≤
      Fintype.card (Link3D M) * (log (moment W.wt 6) / 3 - 2 * log (moment W.wt 1)) := by
  classical
  have ht : turn M 0 = 0 := by funext a; simp [turn]
  have hu : totOf W.wt 1 M 0 ≤ spatial M W *
      (moment W.wt 6 ^ ((1 : ℝ) / 6)) ^ Fintype.card (Link3D M) := by
    rw [totOf_eq_trace_pow W, ht, turnOf_zero, Matrix.mul_one, pow_one]
    exact slice_upper hM W
  have hl : (spatial M W * moment W.wt 1 ^ Fintype.card (Link3D M)) ^ 2 ≤
      totOf W.wt 2 M 0 := by
    rw [totOf_eq_trace_pow W, ht, turnOf_zero, Matrix.mul_one]
    exact slice_lower M W
  have hp := totOf_pos W.cont_wt W.pos 1 M 0
  have h6 := moment_pos W.cont_wt W.pos 6
  have h1 := moment_pos W.cont_wt W.pos 1
  have hs : 0 < spatial M W := pos_of_mul_pos_left (hp.trans_le hu) (by positivity)
  have hu' := log_le_log hp hu
  have hl' := log_le_log (by positivity) hl
  rw [log_mul hs.ne' (by positivity), log_pow, log_rpow h6] at hu'
  rw [log_pow, log_mul hs.ne' (by positivity), log_pow] at hl'
  push_cast at hl'
  linarith only [hu', hl']

private lemma finite_bound (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    keptOf W.wt N ≤ (2 * (N : ℝ)) ^ 3 *
      (log (moment W.wt 6) - 6 * log (moment W.wt 1)) := by
  let M : Fin 3 → ℕ := fun _ ↦ 2 * N
  have hN := NeZero.pos N
  have : ∀ a, NeZero (M a) := fun _ ↦ inferInstanceAs (NeZero (2 * N))
  obtain ⟨ℓ, ω, hlog, -, -, hx⟩ := W.log_structure M
  have h (n : ℕ) (hn : 1 ≤ n) : 2 * ω n - ω (2 * n) ≤ 2 * ω 1 - ω 2 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h₁ := hx n 1 n
      have h₂ := hx n 1 (n + 1)
      rw [show n + n = 2 * n by omega, show n + 1 + n = n + (n + 1) by omega] at h₁
      rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega] at h₂
      linarith
  have hM : ∀ a, 2 ≤ M a := fun _ ↦ by unfold M; omega
  have hh := first_two hM W
  have he : Fintype.card (Link3D M) = (2 * N) ^ 3 * 3 := by
    simp [Link3D, Site3D, M]
  rw [hlog, hlog, he] at hh
  change 2 * log (totOf W.wt N M 0) - log (totOf W.wt (2 * N) M 0) ≤ _
  rw [hlog, hlog]
  push_cast at hh ⊢
  linarith only [hh, h N hN]

end
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

/-- The logarithm of the sixth moment after division by the Haar mean. -/
def seamCost (V : G → ℝ) :=
  log (∫ x, exp (V x) ^ 6 ∂μ₀) - 6 * log (∫ x, exp (V x) ∂μ₀)

/-- The two spatial factors cancel. Only the sites of one time slice remain. -/
theorem defect_le_slice_cost {V : G → ℝ} (hr : Reached fun x ↦ exp (V x))
    (N : ℕ) [NeZero N] :
    swapDefect4D G V 1 N ≤ (2 * (N : ℝ)) ^ 3 * seamCost V := by
  obtain ⟨W, B, hB, hW⟩ := hr.near
  have hl (n : ℕ) : Tendsto (fun i ↦ log (moment (W i).wt n)) atTop
      (𝓝 (log (moment (fun x ↦ exp (V x)) n))) := by
    apply (Real.continuousAt_log (moment_pos hr.cont hr.pos n).ne').tendsto.comp
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ n)
      (fun i ↦ (show Continuous (fun x ↦ (W i).wt x ^ n) from
        (W i).cont_wt.pow n).aestronglyMeasurable) (integrable_const _)
      (fun i ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ (hW x).pow n)
    rw [Real.norm_of_nonneg (pow_nonneg ((W i).pos x).le n)]
    exact pow_le_pow_left₀ ((W i).pos x).le (hB i x) n
  have ht := le_of_tendsto_of_tendsto' (tendsto_keptOf hr.cont hr.pos hB hW N)
    (((hl 6).sub ((hl 1).const_mul 6)).const_mul ((2 * (N : ℝ)) ^ 3))
    (fun i ↦ finite_bound (W i) N)
  simpa only [keptOf_exp, seamCost, moment, pow_one] using ht

variable {β : ℝ}

/-- Full partition function divided by the square of the half partition function
at the actual blocked energy, including the original Wilson energy at level zero. -/
def boxRatio (β : ℝ) (k N : ℕ) [NeZero N] :=
  wilsonPartition4D G (energy β k) 1 (boxFull4D N) /
    wilsonPartition4D G (energy β k) 1 (boxHalf4D N) ^ 2

theorem boxRatio_eq (hb : 0 ≤ β) (k N : ℕ) [NeZero N] :
    boxRatio β k N = exp (-levelDefect χ β k N) := by
  have hc := (actual hb k).cont_energy
  have hp := wilsonPartition4D_pos G hc 1 (boxHalf4D N)
  have hq := wilsonPartition4D_pos G hc 1 (boxFull4D N)
  rw [levelDefect_eq χ hb, swapDefect4D, dite_eq_left (NeZero.pos N)]
  change _ = exp (-(2 * log (wilsonPartition4D G (energy β k) (max 1 0) (boxHalf4D N)) -
    log (wilsonPartition4D G (energy β k) (max 1 0) (boxFull4D N))))
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), neg_sub, exp_sub, exp_log hq,
    show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hp]
  rfl

theorem signed_ratio (hb : 0 ≤ β) (k N : ℕ) [NeZero N] :
    boxRatio β k (2 * N) / boxRatio β (k + 1) N = exp (weightedMove χ β k N) ∧
    exp (levelDefect χ β (k + 1) N - (4 * (N : ℝ)) ^ 3 * seamCost (energy β k)) ≤
      boxRatio β k (2 * N) / boxRatio β (k + 1) N := by
  rw [boxRatio_eq hb, boxRatio_eq hb, ← exp_sub,
    weightedMove_eq (continuous_charPlaq G su2FundRep) (charPlaq_conj G su2FundRep) hb]
  refine ⟨by congr 1; ring, exp_le_exp.mpr ?_⟩
  have h := defect_le_slice_cost (actual hb k) (2 * N)
  rw [levelDefect_eq χ hb k]
  push_cast at h
  unfold energy at h ⊢
  linarith only [h]

private lemma cost_of_mean {V : G → ℝ} {d : ℝ} (hr : Reached fun x ↦ exp (V x))
    (hd : ∀ x, exp (V x) ≤ exp d * ∫ y, exp (V y) ∂μ₀) : seamCost V ≤ 5 * d := by
  let c := ∫ y, exp (V y) ∂μ₀
  have hc : 0 < c := integral_exp_pos (ci hr.cont)
  have h : moment (fun x ↦ exp (V x)) 6 ≤ (exp d * c) ^ 5 * c := by
    unfold moment
    have h₁ : (exp d * c) ^ 5 * c = ∫ y, (exp d * c) ^ 5 * exp (V y) ∂μ₀ :=
      (integral_const_mul _ _).symm
    rw [h₁]
    refine integral_mono (ci (hr.cont.pow 6)) (ci (continuous_const.mul hr.cont)) fun x ↦ ?_
    change exp (V x) ^ 6 ≤ (exp d * c) ^ 5 * exp (V x)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le (hd x) _) (exp_pos _).le
  have h₂ := log_le_log (moment_pos hr.cont hr.pos 6) h
  rw [log_mul (by positivity) hc.ne', log_pow, log_mul (exp_pos d).ne' hc.ne', log_exp] at h₂
  change log (moment (fun x ↦ exp (V x)) 6) - 6 * log c ≤ _
  push_cast at h₂
  linarith

set_option maxHeartbeats 440000 in
-- Integrated hyperbolic cosine estimate and normalization of adjacent powers.
private lemma cost_second {V : G → ℝ} {d : ℝ} (hr : Reached fun x ↦ exp (V x))
    (hd : ∀ x y, V x - V y ≤ d) (n : ℕ) :
    log (moment (fun x ↦ exp (V x)) (n + 2)) + log (moment (fun x ↦ exp (V x)) n) ≤
      2 * log (moment (fun x ↦ exp (V x)) (n + 1)) + d ^ 2 / 4 := by
  let f (x : G) := exp (V x)
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hr.cont_energy.continuousOn
  let m := V z + d / 2
  let c := exp (d ^ 2 / 8)
  have hc : 0 < c := exp_pos _
  have hf (i : ℕ) : Continuous fun x ↦ f x ^ i := hr.cont.pow i
  have he (x : G) : exp (-m) * f x ^ (n + 2) + exp m * f x ^ n ≤
      2 * c * f x ^ (n + 1) := by
    have hm : |V x - m| ≤ d / 2 := by
      have hl := isMinOn_iff.mp hz x (Set.mem_univ x)
      unfold m
      exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hd x z]⟩
    have hh : cosh (V x - m) ≤ c := by
      refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
      have hh := pow_le_pow_left₀ (abs_nonneg _) hm 2
      rw [sq_abs] at hh
      linarith
    have hid : exp (-(V x - m)) * f x = exp m := by
      unfold f
      rw [← exp_add, show -(V x - m) + V x = m by ring]
    rw [cosh_eq, sub_eq_add_neg, exp_add] at hh
    have he' : exp (V x) = f x := rfl
    rw [he'] at hh
    rw [sub_eq_add_neg] at hid
    have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ f x ^ (n + 1) from
      (pow_pos (exp_pos _) _).le)
    rw [pow_succ, pow_succ]
    rw [pow_succ] at h
    linarith only [h, congrArg (fun y ↦ y * f x ^ n) hid]
  have hh := integral_mono (μ := μ₀)
    (ci (show Continuous fun x ↦ exp (-m) * f x ^ (n + 2) + exp m * f x ^ n from
      (continuous_const.mul (hf _)).add (continuous_const.mul (hf _))))
    (ci (show Continuous fun x ↦ 2 * c * f x ^ (n + 1) from continuous_const.mul (hf _))) he
  rw [integral_add (f := fun x ↦ exp (-m) * f x ^ (n + 2)) (g := fun x ↦ exp m * f x ^ n)
    (ci (continuous_const.mul (hf _))) (ci (continuous_const.mul (hf _))),
    integral_const_mul, integral_const_mul, integral_const_mul] at hh
  let a := exp (-m) * moment f (n + 2)
  let b := exp m * moment f n
  have hp (i : ℕ) : 0 < moment f i := moment_pos hr.cont hr.pos _
  have ha : 0 < a := mul_pos (exp_pos _) (hp _)
  have hb : 0 < b := mul_pos (exp_pos _) (hp _)
  change a + b ≤ 2 * c * moment f (n + 1) at hh
  have hu : a * b ≤ (c * moment f (n + 1)) ^ 2 := by
    linarith only [sq_nonneg (a - b), pow_le_pow_left₀ (add_pos ha hb).le hh 2]
  have hv := log_le_log (mul_pos ha hb) hu
  unfold a b at hv
  rw [log_mul ha.ne' hb.ne', log_mul (exp_pos _).ne' (hp _).ne',
    log_mul (exp_pos _).ne' (hp _).ne', log_pow, log_mul hc.ne' (hp _).ne',
    log_exp, log_exp, show log c = _ from log_exp (d ^ 2 / 8)] at hv
  push_cast at hv
  change log (moment f (n + 2)) + log (moment f n) ≤ 2 * log (moment f (n + 1)) + d ^ 2 / 4
  linarith only [hv]

/-- Five adjacent log-moment comparisons, with multiplicities 5, 4, 3, 2, 1. -/
theorem cost_quadratic {V : G → ℝ} {d : ℝ} (hr : Reached fun x ↦ exp (V x))
    (hd : ∀ x y, V x - V y ≤ d) : seamCost V ≤ 15 / 4 * d ^ 2 := by
  let f (x : G) := exp (V x)
  have h := cost_second hr hd
  have hz : log (moment f 0) = 0 := by simp [moment]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num only [Nat.reduceAdd] at h0 h1 h2 h3 h4
  have he : seamCost V = log (moment f 6) - 6 * log (moment f 1) := by
    simp only [moment, pow_one, seamCost, f]
  rw [he]
  unfold f at hz ⊢
  linarith only [hz, h0, h1, h2, h3, h4]

/-- The sixth moment on the original Wilson level has a quadratic cost. -/
theorem cost_zero (hb : 0 ≤ β) : seamCost (energy β 0) ≤ 18 * β ^ 2 := by
  have hw : Continuous fun x ↦ β * χ x :=
    continuous_const.mul (continuous_charPlaq G su2FundRep)
  have h := integral_mono (μ := μ₀) (ci (show Continuous fun x ↦ β * χ x + 1 from
      hw.add continuous_const)) (ci (actual hb 0).cont) (fun x ↦ add_one_le_exp (β * χ x))
  rw [integral_add (ci hw) (integrable_const _), integral_const_mul,
    Psychrotes.integral_charPlaq_eq_zero (by norm_num) su2FundRep
      su2FundRep_isSubspaceIrreducible] at h
  have h0 : 1 ≤ ∫ x, exp (β * χ x) ∂μ₀ := by
    rw [mul_zero, integral_const, probReal_univ, one_smul, zero_add] at h
    exact h
  have he (x : G) : exp (energy β 0 x) ^ 6 = exp (6 * β * χ x) := by
    rw [mul_assoc, show (6 : ℝ) = ↑(6 : ℕ) by norm_num, exp_nat_mul]
    rfl
  unfold seamCost
  simp_rw [he]
  change _ - 6 * log (∫ x, exp (β * χ x) ∂μ₀) ≤ _
  linarith only [log_nonneg h0, log_haar_char_le (show 0 ≤ 6 * β by positivity)]

set_option maxHeartbeats 440000 in
-- Strong induction with dyadic powers and the two side comparisons.
private lemma propagate {V : G → ℝ} (hr : Reached fun x ↦ exp (V x))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : 1250 * swapDefect4D G V 1 1 ≤ r)
    (i N : ℕ) (hi : 2 ^ i ≤ N) :
    1250 * swapDefect4D G V 1 N ≤ r ^ (2 ^ i : ℕ) := by
  induction N using Nat.strong_induction_on generalizing i with
  | h N ih =>
    have hn : 0 < N := lt_of_lt_of_le (by positivity) hi
    rcases Nat.lt_or_ge N 2 with hN|hN
    · have he : i = 0 := by
        by_contra hne
        have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
        omega
      rw [he, show N = 1 by omega, pow_zero, pow_one]
      exact h
    let m := N / 2
    have hm : 0 < m := by unfold m; omega
    have hl : 2 ^ (i - 1) ≤ m := by
      cases i with
      | zero => simpa using (show 1 ≤ m by omega)
      | succ i => rw [pow_succ] at hi; simp only [Nat.add_sub_cancel]; unfold m; omega
    have ha := ih m (by unfold m; omega) (i - 1) hl
    have he := defect_le_176 hr (m := 2 * m) (N := N) (by omega)
      (by unfold m; omega) (by unfold m; omega)
    have hr' := pow_le_one₀ hr0 hr1 (n := 2 ^ (i - 1))
    have hd := (ZoomSevenFiftieths4D.defect_double_pairs hr m).1
      (by linarith only [ha, hr'])
    refine le_trans (b := (r ^ (2 ^ (i - 1) : ℕ)) ^ 2) ?_ ?_
    · have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1250)
        (defect_nonneg hr m)) ha 2
      linarith only [hsq, hd, he, sq_nonneg (swapDefect4D G V 1 m)]
    · rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_of_le_one hr0 hr1 (Nat.pow_le_pow_right (by decide) (by omega))

private lemma range_after (hb : 0 ≤ β) (k : ℕ)
    (hk : ∀ x y, energy β k x - energy β k y ≤ 11 / 100) (j : ℕ) :
    ∃ d : ℝ, (∀ x y, energy β (k + 1 + j) x - energy β (k + 1 + j) y ≤ d) ∧
      37500 * d ^ 2 ≤ (5 / 6 : ℝ) ^ (4 ^ j : ℕ) := by
  induction j with
  | zero =>
    exact ⟨32 * (11 / 100) ^ 4, blocking_range (actual hb k) hk, by norm_num⟩
  | succ j ih =>
    obtain ⟨d, hd, hp⟩ := ih
    refine ⟨32 * d ^ 4, blocking_range (actual hb _) hd, ?_⟩
    rw [pow_succ 4 j, pow_mul]
    have h := pow_le_pow_left₀ (by positivity) hp 4
    linarith only [h, show 0 ≤ d ^ 8 by positivity]

set_option maxHeartbeats 440000 in
-- Simultaneous arithmetic for the two levels and the two side lengths.
/-- With a small oscillation at level k, the next signed ratios are squeezed
at every positive side. The two exponents count blocking levels and doublings. -/
theorem ratio_after (hb : 0 ≤ β) (k : ℕ)
    (hk : ∀ x y, energy β k x - energy β k y ≤ 11 / 100)
    (j i N : ℕ) [NeZero N] (hi : 2 ^ i ≤ N) :
    1250 * |weightedMove χ β (k + 1 + j) N| ≤ (5 / 6 : ℝ) ^ (4 ^ j * 2 ^ i : ℕ) ∧
    exp (-((5 / 6 : ℝ) ^ (4 ^ j * 2 ^ i : ℕ) / 1250)) ≤ boxRatio β (k + 1 + j) N := by
  have aux (l n : ℕ) (hn : 2 ^ i ≤ n) :
      0 ≤ levelDefect χ β (k + 1 + l) n ∧
      1250 * levelDefect χ β (k + 1 + l) n ≤ (5 / 6 : ℝ) ^ (4 ^ l * 2 ^ i : ℕ) := by
    obtain ⟨d, hd, hp⟩ := range_after hb k hk l
    have hr := actual hb (k + 1 + l)
    have h1 := defect_le_slice_cost hr 1
    have h2 := cost_quadratic hr hd
    norm_num only [Nat.cast_one] at h1
    rw [levelDefect_eq χ hb, pow_mul]
    exact ⟨defect_nonneg hr _, propagate hr (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith only [hp, h1, h2]) i n hn⟩
  have ha := aux j (2 * N) (by omega)
  have hq := aux (j + 1) N hi
  have ht := hq.2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))))
  rw [Nat.add_assoc (k + 1) j 1 |>.symm] at hq ht
  rw [weightedMove_eq (continuous_charPlaq G su2FundRep) (charPlaq_conj G su2FundRep) hb,
    boxRatio_eq hb, exp_le_exp]
  constructor
  · rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1250), ← abs_mul]
    exact abs_le.mpr ⟨by linarith only [ha.2, hq.1], by linarith only [ha.1, ht]⟩
  · linarith only [(aux j N hi).2]

/-- An independent bound by the value of the normalized Boltzmann weight at 1. -/
theorem cost_peak {V : G → ℝ} (hr : Reached fun x ↦ exp (V x)) :
    seamCost V ≤ 5 * log (1 + excess V) := by
  let c := ∫ y, exp (V y) ∂μ₀
  have hc : 0 < c := integral_exp_pos (ci hr.cont)
  have h (x : G) : exp (V x) ≤ exp (V 1) := by
    have ht := normalized_peak (thick_facts hr).1 (thick_facts hr).2 x
    have hl : thick V x ≤ thick V 1 := by linarith only [(abs_le.mp ht).2]
    have hi := integral_exp_pos (ci (ν := μ₀) hr.four.cont)
    have hh := exp_le_exp.mp (le_of_mul_le_mul_left hl (inv_pos.mpr hi))
    exact exp_le_exp.mpr (by linarith only [hh])
  apply cost_of_mean hr
  intro x
  rw [show 1 + excess V = exp (V 1) / c by unfold excess c; ring,
    exp_log (div_pos (exp_pos _) hc), div_mul_cancel₀ _ hc.ne']
  exact h x

/-- Root 2823 gives a starting index at every coupling. Root 2824 permits
the same fixed start throughout the decimation window. No lower cutoff on N. -/
theorem simultaneous_ratio (hb : 0 ≤ β) (k : ℕ)
    (hk : (k = 1 ∧ β ≤ 241 / 2000) ∨
      excess (energy β (k + 1)) < threshold (budget β k) ∨
      8 * β + 8 * log (34 * β) + 2 ≤ k)
    (j i N : ℕ) [NeZero N] (hi : 2 ^ i ≤ N) :
    1250 * |weightedMove χ β (k + 1 + j) N| ≤ (5 / 6 : ℝ) ^ (4 ^ j * 2 ^ i : ℕ) ∧
    exp (-((5 / 6 : ℝ) ^ (4 ^ j * 2 ^ i : ℕ) / 1250)) ≤ boxRatio β (k + 1 + j) N := by
  refine ratio_after hb k ?_ j i N hi
  rcases hk with ⟨rfl, hu⟩ | h
  · exact fun x y ↦ (first_range hb x y).trans
      (by linarith only [pow_le_pow_left₀ hb hu 4])
  · exact range_at hb k h

/-- Necessary conditions on the fine side of a transition at the wider bar.
The moment test uses the actual ratio on the unit box. -/
theorem hot_requires_sixth (hb : 0 ≤ β) (k : ℕ)
    (hh : ∀ M : ℕ, 0 < M → 7 / 50 ≤ levelDefect χ β k M) :
    241 / 2000 < β ∧ threshold (budget β k) ≤ excess (energy β (k + 1)) ∧
      (k : ℝ) < 8 * β + 8 * log (34 * β) + 2 ∧
      7 / 400 ≤ seamCost (energy β k) := by
  obtain ⟨hm, hd⟩ := hot_forces_coarse_excess hb k
    (fun M hM ↦ (by norm_num : (21 : ℝ) / 200 ≤ 7 / 50).trans (hh M hM))
  refine ⟨?_, hm, hd, ?_⟩
  · obtain ⟨N, hn, h⟩ := no_hot_level_in_window
    exact lt_of_not_ge fun he ↦ (hh N hn).not_gt ((h β hb he k).trans_lt (by norm_num))
  · have hu := hh 1 (by decide)
    rw [levelDefect_eq χ hb] at hu
    have he := hu.trans (defect_le_slice_cost (actual hb k) 1)
    norm_num at he
    linarith only [he]

end
end Aperanton.WilsonInverseStep
