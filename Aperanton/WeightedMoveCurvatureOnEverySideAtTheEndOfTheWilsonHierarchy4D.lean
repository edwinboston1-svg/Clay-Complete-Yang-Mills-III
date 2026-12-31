/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheOpenStepOneZoomAtATime4D
import Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
import Aperanton.SecondMomentColdBand4D

/-!
# The weighted curvature of the Wilson move on every side at the end of the hierarchy

The primitive `D(t) + (1 - t) D'(t)` gives the exact signed integral of the move curvature
with weight `1 - t` on the two interacting boxes. Its absolute value suffices for one
additive step of `grid_from_hierarchy`.

Once the oscillation of the logarithmic weight reaches `1 / 3456`, one zoom divides its
bound by at least `131072`. Starting at the next level a single geometric sequence pays
for the weighted integrals on every side, even if the side is chosen separately at each
step. The terminal comparison plus half the sum stays below `1 / 80` at every length.
The starting level is uniform on each bounded interval of Wilson settings. For
`β d ≤ 1 / 250` the proof includes every level from zero, using a unit box bound
propagated to every side by doubling before enlargement. The full sum with the terminal
comparison is then at most `1 / 500` in the convention of `grid_from_hierarchy`.

This controls the absolute value of a signed integral. It leaves open a pointwise lower
bound for the curvature, the cost of the earlier levels at large settings and cold boxes
at unbounded settings of the original lattice.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.WeightedMoveCurvature4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.SimpleLieMatrixReduction4D (carrierRange carrierOnto carrierRangeRep matrixPlaq
  continuous_matrixPlaq)
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
  (tiltMom tiltVar hasDerivAt_tiltMom tiltMom_zero_pos)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveDefect moveShift moveCurv moveEnergy continuous_moveEnergy hasDerivAt_moveDefect
    hasDerivAt_moveShift moveDefect_zero moveDefect_one moveShift_zero)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (zoomSq zoomSq_nonneg zoomSq_le_of_abs_sub_le abs_convLog_sub_le neg_log_one_sub_le_two_mul)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelSet_succ levelSet_nonneg levelFun levelFun_succ continuous_levelFun
    levelFun_conj levelDefect)
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D
  (zoomLog continuous_zoomLog exists_zoomLog_osc_le abs_swapDefect4D_le_of_osc)
open Aperanton.EachZoom4D (levelDefect_eq zoomLog_pull Reached defect_nonneg defect_double_le
  defect_le_176 defect_setting reached_wilson reached_zoomLog)
open Aperanton.SecondMomentColdBand4D (swapDefect4D_one_le_104_mul_sq)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (convLog)
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
  (abs_swapDefect4D_convLog_le)

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma continuous_var {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {X : (Link4D B → G) → ℝ} (hX : Continuous X) :
    Continuous (tiltVar G (wilsonBoltzmann4D s β) X) := by
  have hC : Continuous (wilsonBoltzmann4D s β : (Link4D B → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hm (k : ℕ) : Continuous (tiltMom G (wilsonBoltzmann4D s β) X k) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_tiltMom G hC hX k t).continuousAt
  have hz (t : ℝ) : tiltMom G (wilsonBoltzmann4D s β) X 0 t ≠ 0 :=
    (tiltMom_zero_pos G hC hX (fun U ↦ (wilsonBoltzmann4D_pos s β U).le)
      (wilsonPartition4D_pos G hs β B) t).ne'
  exact ((hm 2).div (hm 0) hz).sub (((hm 1).div (hm 0) hz).pow 2)

/-- Continuity in the tilt for the variance difference on the two interacting boxes. -/
theorem continuous_moveCurv {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : ℕ) [NeZero N] :
    Continuous (moveCurv G s β N) := by
  have hh : Continuous (moveEnergy (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s β) :=
    continuous_moveEnergy hs β
  have hf : Continuous (moveEnergy (boxFull4D N) (Nf := boxFull4D (2 * N)) s β) :=
    continuous_moveEnergy hs β
  exact ((continuous_const (y := (2 : ℝ))).mul (continuous_var hs β hh)).sub
    (continuous_var hs β hf)

/-- The actual signed contribution of one move, with the Taylor weight. -/
def weightedMove (s : G → ℝ) (β : ℝ) (k N : ℕ) [NeZero N] : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * moveCurv G (levelFun s β k) (levelSet β k) N t

/-- The integral equals the coarse comparison less the fine comparison. -/
theorem weightedMove_eq {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (k N : ℕ) [NeZero N] :
    weightedMove s β k N = levelDefect s β (k + 1) N - levelDefect s β k (2 * N) := by
  have hV := continuous_levelFun hs β k
  have hD (t : ℝ) : HasDerivAt
      (fun x : ℝ ↦ moveDefect G (levelFun s β k) (levelSet β k) N x +
        (1 - x) * moveShift G (levelFun s β k) (levelSet β k) N x)
      ((1 - t) * moveCurv G (levelFun s β k) (levelSet β k) N t) t := by
    have h := (hasDerivAt_moveDefect G hV (levelSet β k) N t).add
      (((hasDerivAt_id' t).const_sub 1).mul (hasDerivAt_moveShift G hV (levelSet β k) N t))
    exact h.congr_deriv (by ring)
  have hc : Continuous fun t : ℝ ↦
      (1 - t) * moveCurv G (levelFun s β k) (levelSet β k) N t :=
    (continuous_const.sub continuous_id').mul (continuous_moveCurv hV (levelSet β k) N)
  unfold weightedMove
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t)
      (hc.intervalIntegrable 0 1),
    moveDefect_one G hV (levelFun_conj hsc β k), moveDefect_zero G _ (levelSet_nonneg hβ k),
    moveShift_zero G hV]
  simp only [levelDefect, levelFun_succ, levelSet_succ, sub_self, zero_mul, mul_zero, add_zero]

/-- The fourth power from convolution gives a fixed fast contraction throughout the range
of the uniform cluster estimate. -/
theorem zoomLog_osc_contract {V : G → ℝ} (hV : Continuous V) (k : ℕ) {ε : ℝ}
    (hosc : ∀ x y, zoomLog V k x - zoomLog V k y ≤ ε) (hε : ε ≤ 1 / 3456) (x y : G) :
    zoomLog V (k + 1) x - zoomLog V (k + 1) y ≤ ε / 131072 := by
  have h0 : 0 ≤ ε := by simpa using hosc 1 1
  have hk := continuous_zoomLog hV k
  have hb (u : G) : |zoomLog V k u - zoomLog V k 1| ≤ ε :=
    abs_le.mpr ⟨by linarith [hosc 1 u], hosc u 1⟩
  have he : |Real.exp (2 * (4 * ε)) - 1| ≤ 16 * ε := by
    have hp : 0 ≤ 2 * (4 * ε) := by positivity
    have h := Real.abs_exp_sub_one_le (x := 2 * (4 * ε)) (by rw [abs_of_nonneg hp]; linarith)
    rw [abs_of_nonneg hp] at h
    linarith
  have hE : zoomSq G (zoomLog V k) 4 ≤ (16 * ε) ^ 2 := by
    refine (zoomSq_le_of_abs_sub_le hk hb (show (0 : ℝ) ≤ 4 by norm_num)).trans ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hE0 := zoomSq_nonneg G (zoomLog V k) 4
  have hE1 : zoomSq G (zoomLog V k) 4 ≤ 1 / 2 := by
    refine hE.trans ?_
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 16 * ε)
      (show 16 * ε ≤ 1 / 216 by linarith) 2).trans (by norm_num)
  have hlog := neg_log_one_sub_le_two_mul (sq_nonneg (zoomSq G (zoomLog V k) 4))
    (by nlinarith : zoomSq G (zoomLog V k) 4 ^ 2 ≤ 1 / 2)
  have hlt : zoomSq G (zoomLog V k) 4 < 1 := by linarith
  have hx := (abs_le.mp (abs_convLog_sub_le hk 4 hlt x)).2
  have hy := (abs_le.mp (abs_convLog_sub_le hk 4 hlt y)).1
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hε 3) h0
  rw [zoomLog]
  linarith only [hx, hy, hlog, pow_le_pow_left₀ hE0 hE 2, h3, h0]

/-- An additive allowance independent of the side, the group and the setting. -/
def tailWeight (j : ℕ) : ℝ := 3 * 1548288 * (1 / 3456 / 131072 * (1 / 2) ^ j)

theorem tailWeight_nonneg (j : ℕ) : 0 ≤ tailWeight j := by
  unfold tailWeight
  positivity

theorem tailWeight_succ (j : ℕ) : tailWeight (j + 1) = tailWeight j / 2 := by
  unfold tailWeight
  rw [pow_succ]
  ring

/-- A finite sum with its unused remainder. -/
theorem tailWeight_sum (n : ℕ) :
    tailWeight n + (∑ j ∈ Finset.range n, tailWeight j) / 2 = 21 / 2048 := by
  induction n with
  | zero => norm_num [tailWeight]
  | succ n ih =>
    rw [Finset.sum_range_succ, tailWeight_succ]
    linarith

private lemma abs_levelDefect_tail {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    {k : ℕ} {δ : ℝ} (h : ∀ x y, zoomLog (fun u ↦ β * s u) k x -
      zoomLog (fun u ↦ β * s u) k y ≤ δ) (hδ : δ ≤ 1 / 3456) (j N : ℕ) :
    |levelDefect s β (k + 1 + j) N| ≤ 1548288 * (δ / 131072 * (1 / 2) ^ j) := by
  let V : G → ℝ := fun u ↦ β * s u
  have hV : Continuous V := continuous_const.mul hs
  have h0 : 0 ≤ δ := by simpa using h 1 1
  let e : ℕ → ℝ := fun i ↦ δ / 131072 * (1 / 2) ^ i
  have he (i : ℕ) : e i ≤ 1 / 3456 := by
    unfold e
    have hp := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := i)
    linarith only [hδ, mul_le_mul_of_nonneg_left hp h0, h0]
  have hosc : ∀ i : ℕ, ∀ x y : G,
      zoomLog V (k + 1 + i) x - zoomLog V (k + 1 + i) y ≤ e i := by
    intro i
    induction i with
    | zero =>
      intro x y
      simpa only [e, pow_zero, mul_one, Nat.add_zero] using
        zoomLog_osc_contract hV k h hδ x y
    | succ i ih =>
      intro x y
      refine (zoomLog_osc_contract hV (k + 1 + i) ih (he i) x y).trans ?_
      have he0 : 0 ≤ e i := by unfold e; positivity
      rw [show e (i + 1) = e i / 2 by unfold e; rw [pow_succ]; ring]
      linarith
  rw [levelDefect_eq s hβ]
  exact abs_swapDefect4D_le_of_osc (continuous_zoomLog hV _) (hosc j) (he j) N

/-- The same sequence bounds the signed integral at every positive side and supplies
the additive step for the grid at every side, including zero. The last inequality
charges the terminal comparison and every allowance at once. -/
def PaidTail (s : G → ℝ) (β : ℝ) (m : ℕ) : Prop :=
  (∀ (j N : ℕ) [NeZero N], |weightedMove s β (m + j) N| ≤ tailWeight j / 2) ∧
  (∀ j N, levelDefect s β (m + j) (2 * N) ≤
    levelDefect s β (m + (j + 1)) N + tailWeight j / 2) ∧
  ∀ n N, |levelDefect s β (m + n) N| +
    (∑ j ∈ Finset.range n, tailWeight j) / 2 ≤ 21 / 2048

/-- An oscillation estimate at a single level pays for all moves after the next zoom. -/
theorem paidTail_of_osc {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ}
    (h : ∀ x y, zoomLog (fun u ↦ β * s u) k x -
      zoomLog (fun u ↦ β * s u) k y ≤ 1 / 3456) : PaidTail s β (k + 1) := by
  have ha (j N : ℕ) : |levelDefect s β (k + 1 + j) N| ≤ tailWeight j / 3 := by
    refine (abs_levelDefect_tail hs hβ h le_rfl j N).trans_eq ?_
    unfold tailWeight
    ring
  have hj (j N : ℕ) :
      |levelDefect s β (k + 1 + (j + 1)) N - levelDefect s β (k + 1 + j) (2 * N)| ≤
        tailWeight j / 2 := by
    refine (abs_sub _ _).trans ?_
    have hc := ha (j + 1) N
    rw [tailWeight_succ] at hc
    linarith only [hc, ha j (2 * N)]
  refine ⟨?_, ?_, ?_⟩
  · intro j N _
    rw [weightedMove_eq hs hsc hβ]
    exact hj j N
  · intro j N
    linarith only [(abs_le.mp (hj j N)).1]
  · intro n N
    linarith only [ha n N, tailWeight_sum n, tailWeight_nonneg n]

/-- One starting level works for every setting up to `B`, every length and every side.
Passing through the image of the carrier also covers a nonfaithful representation. -/
theorem wilson_paidTail (L : IsCompactConnectedSimpleLieGroup G) {B : ℝ} (hB : 0 ≤ B) :
    ∃ m : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ B → PaidTail L.carrier.wilsonPlaq β m := by
  obtain ⟨K, ρ, -, hρ0, hρ1, hosc⟩ := exists_zoomLog_osc_le (carrierRangeRep L)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) hB
  have hlim : Tendsto (fun n : ℕ ↦ K * ρ ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul K
    rwa [mul_zero] at h
  obtain ⟨k, hk⟩ := (hlim.eventually_le_const (show (0 : ℝ) < 1 / 3456 by norm_num)).exists
  refine ⟨k + 1, fun β hβ hb ↦ paidTail_of_osc L.carrier.continuous_wilsonPlaq
    L.carrier.wilsonPlaq_conj hβ ?_⟩
  have hV : Continuous fun u ↦ β * matrixPlaq L u :=
    continuous_const.mul (continuous_matrixPlaq L)
  have he : zoomLog (fun u ↦ β * L.carrier.wilsonPlaq u) k =
      fun u ↦ zoomLog (fun v ↦ β * matrixPlaq L v) k (carrierOnto L u) :=
    zoomLog_pull L hV k
  intro x y
  rw [he]
  exact (hosc β hβ hb k (carrierOnto L x) (carrierOnto L y)).trans hk

/-- The sum for the actual interacting moves, allowing an arbitrary positive side at
each level and a separate terminal side. -/
theorem wilson_weightedMove_sum (L : IsCompactConnectedSimpleLieGroup G) {B : ℝ} (hB : 0 ≤ B) :
    ∃ m : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ (n M : ℕ) (N : ℕ → ℕ) [∀ j, NeZero (N j)],
      |levelDefect L.carrier.wilsonPlaq β (m + n) M| +
        ∑ j ∈ Finset.range n, |weightedMove L.carrier.wilsonPlaq β (m + j) (N j)| < 1 / 80 := by
  obtain ⟨m, hm⟩ := wilson_paidTail L hB
  refine ⟨m, ?_⟩
  intro β hβ hb n M N _
  obtain ⟨hw, -, ht⟩ := hm β hβ hb
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ ↦ hw j (N j)
  rw [← Finset.sum_div] at hs
  linarith only [ht n M, hs]

/-! ## The sum from level zero for small positive Wilson settings -/

/-- The doubling step first, then enlargement to a chosen side. This propagates a
sufficiently small unit bound with no growth in the constant. -/
theorem every_side_of_small_unit {V : G → ℝ} (hr : Reached fun u ↦ Real.exp (V u))
    (h1 : swapDefect4D G V 1 1 ≤ 1 / 2000) (N : ℕ) :
    swapDefect4D G V 1 N ≤ 1 / 2000 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · simp [swapDefect4D]
      · exact h1
    let m := (N + 3) / 4
    have hm : 0 < m := by unfold m; omega
    have ha := ih m (by unfold m; omega)
    have hd := defect_double_le hr m (ha.trans_lt (by norm_num))
    have he := defect_le_176 hr (m := 2 * m) (N := N) (by omega)
      (by unfold m; omega) (by unfold m; omega)
    linarith only [he, hd, pow_le_pow_left₀ (defect_nonneg hr m) ha 2]

private lemma first_zoom_small {V : G → ℝ} (hV : Continuous V)
    (h : ∀ u, |V u| ≤ 1 / 250) :
    swapDefect4D G (zoomLog V 1) 1 1 ≤ 1 / 2000 ∧
    ∀ x y, zoomLog V 1 x - zoomLog V 1 y ≤ 1 / 200000 := by
  have hb (u : G) : |V u - 0| ≤ 1 / 250 := by simpa using h u
  have hE : zoomSq G V 4 ≤ (1 / 30) ^ 2 := by
    refine (zoomSq_le_of_abs_sub_le hV hb (show (0 : ℝ) ≤ 4 by norm_num)).trans ?_
    have he := Real.exp_bound_div_one_sub_of_interval (x := 2 * (4 * (1 / 250)))
      (by norm_num) (by norm_num)
    have hp := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2 * (4 * (1 / 250)))
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith only [he]) 2
  have hlt : zoomSq G V 4 < 1 := hE.trans_lt (by norm_num)
  have hs := pow_le_pow_left₀ (zoomSq_nonneg G V 4) hE 2
  have hl := neg_log_one_sub_le_two_mul (sq_nonneg (zoomSq G V 4))
    (hs.trans (by norm_num))
  constructor
  · have he := (abs_le.mp (abs_swapDefect4D_convLog_le hV 4 hlt 1)).2
    rw [Nat.cast_one, one_pow, mul_one] at he
    change swapDefect4D G (convLog V 4 0) 1 1 ≤ 1 / 2000
    linarith only [he, hl, hs]
  · intro x y
    change convLog V 4 0 x - convLog V 4 0 y ≤ 1 / 200000
    linarith only [(abs_le.mp (abs_convLog_sub_le hV 4 hlt x)).2,
      (abs_le.mp (abs_convLog_sub_le hV 4 hlt y)).1, hl, hs]

/-- A geometric bound at every level, including the initial Wilson box. -/
theorem levelDefect_small_setting {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ : 0 ≤ β) (hb : β * (d : ℝ) ≤ 1 / 250) (j N : ℕ) :
    0 ≤ levelDefect C.wilsonPlaq β j N ∧
    levelDefect C.wilsonPlaq β j N ≤ 1 / 1000 * (1 / 2) ^ j := by
  let V : G → ℝ := fun u ↦ β * C.wilsonPlaq u
  have hV : Continuous V := continuous_const.mul C.continuous_wilsonPlaq
  have hr : Reached fun u ↦ Real.exp (V u) := reached_wilson C.rep hβ
  have hbV (u : G) : |V u| ≤ 1 / 250 := by
    simp only [V, abs_mul, abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (abs_charPlaq_le_dim G C.rep u) hβ).trans hb
  obtain ⟨ha, hosc⟩ := first_zoom_small hV hbV
  rw [levelDefect_eq _ hβ]
  refine ⟨defect_nonneg (reached_zoomLog hr j) N, ?_⟩
  rcases j with _ | _ | j
  · have hd : (2 : ℝ) ≤ d := by exact_mod_cast C.two_le_dim
    have hd0 : (0 : ℝ) < d := by linarith only [hd]
    have h1 : β ≤ 1 / 500 := by
      linarith only [hb, mul_le_mul_of_nonneg_left hd hβ]
    have h2 : β ≤ 1 / (48 * (d : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 := (swapDefect4D_one_le_104_mul_sq C hβ h2).2.2
    have h4 : swapDefect4D G V 1 1 ≤ 1 / 2000 := by
      unfold V
      rw [defect_setting _ hβ]
      linarith only [h3, pow_le_pow_left₀ hβ h1 2]
    exact (every_side_of_small_unit hr h4 N).trans (by norm_num)
  · exact (every_side_of_small_unit (reached_zoomLog hr 1) ha N).trans (by norm_num)
  · have hh : ∀ x y, zoomLog (fun u ↦ β * C.wilsonPlaq u) 1 x -
        zoomLog (fun u ↦ β * C.wilsonPlaq u) 1 y ≤ 1 / 200000 := hosc
    have ht := abs_levelDefect_tail C.continuous_wilsonPlaq hβ hh (by norm_num) j N
    rw [levelDefect_eq _ hβ, show 1 + 1 + j = j + 2 by omega] at ht
    refine ((le_abs_self _).trans ht).trans ?_
    rw [pow_succ, pow_succ]
    linarith only [show (0 : ℝ) ≤ (1 / 2) ^ j by positivity]

/-- The full sum from level zero with real Wilson interactions. The allowance `w j`
is `(1/500) 2^(-j)` at every side. The range is inside the known cold interval. -/
theorem weightedMove_sum_from_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ : 0 ≤ β) (hb : β * (d : ℝ) ≤ 1 / 250) :
    let w : ℕ → ℝ := fun j ↦ 1 / 500 * (1 / 2) ^ j
    (∀ (j N : ℕ) [NeZero N], |weightedMove C.wilsonPlaq β j N| ≤ w j / 2) ∧
    (∀ j N, levelDefect C.wilsonPlaq β j (2 * N) ≤
      levelDefect C.wilsonPlaq β (j + 1) N + w j / 2) ∧
    ∀ n N, levelDefect C.wilsonPlaq β n N + (∑ j ∈ Finset.range n, w j) / 2 ≤ 1 / 500 := by
  intro w
  have ha := levelDefect_small_setting C hβ hb
  have hj (j N : ℕ) :
      |levelDefect C.wilsonPlaq β (j + 1) N - levelDefect C.wilsonPlaq β j (2 * N)| ≤
        w j / 2 := by
    obtain ⟨hc, hd⟩ := ha (j + 1) N
    obtain ⟨he, hf⟩ := ha j (2 * N)
    rw [pow_succ] at hd
    dsimp only [w]
    rw [abs_le]
    constructor <;> linarith only [hc, hd, he, hf]
  have ht (n : ℕ) : w n + (∑ j ∈ Finset.range n, w j) / 2 = 1 / 500 := by
    induction n with
    | zero => norm_num [w]
    | succ n ih =>
      rw [Finset.sum_range_succ, show w (n + 1) = w n / 2 by dsimp [w]; rw [pow_succ]; ring]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro j N _
    rw [weightedMove_eq C.continuous_wilsonPlaq C.wilsonPlaq_conj hβ]
    exact hj j N
  · intro j N
    linarith only [(abs_le.mp (hj j N)).1]
  · intro n N
    have h1 : levelDefect C.wilsonPlaq β n N ≤ w n / 2 := by
      dsimp only [w]
      linarith only [(ha n N).2]
    linarith only [ht n, h1, (ha n N).1]

end

end Aperanton.WeightedMoveCurvature4D
