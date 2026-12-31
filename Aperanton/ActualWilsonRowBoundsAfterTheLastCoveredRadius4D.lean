/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.OddWilsonPairsBeyondTheChartThroughTheFullPeriod4D

/-!
# The actual Wilson row denominators, masks and offsets past the chart

Use the same chord at every selected step. The exponent comes from the
longer shift of each pair of children. It need not pay the individual
retention test. The spatial bound alone need not pay the predictor.
-/

namespace Aperanton.ActualWilsonRowBoundsAfterTheLastCoveredRadius4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D SignedPerm4
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4)
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D (mark_cont)
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
open Aperanton.WilsonStressBoxAndRetention4D (av box box_mono earlyOf displacedOf shift)

open Aperanton.ReflectionPositivityAtEveryOddWilsonTimeAndSpatialOffset4D
open Aperanton.SignedMasksAndTheStressBudgetAtCouplingPower1264D (short_axis)
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D (decay decay_small)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D

open Aperanton.OddWilsonPairsBeyondTheChartThroughTheFullPeriod4D
open Aperanton.TwoSidedStressBoxAndTheSignedWilsonLogResponse4D (loss)
open Aperanton.TwoLoopRescaledSchedule4D

set_option autoImplicit false
noncomputable section

variable {N n t w : ℕ} [NeZero N] {o : Channel} {β : ℝ} {z : Site4D (cube4 N)}

theorem exact_late (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (w : ℕ) :
    late o β z w = (∑ i ∈ Finset.range w, odd o β z (132*w+i)) / w := by
  unfold late odd
  apply congrArg (· / (w:ℝ))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show 264*w+2*i+1 = 2*(132*w+i)+1 by omega]

theorem late_pos (h : law (odd o β z) n t) (hw : 0 < w) (hn : 133 * w < n) :
    0 < late o β z w := by
  rw [exact_late]
  refine div_pos (Finset.sum_pos ?_ (Finset.nonempty_range_iff.mpr hw.ne')) (by positivity)
  intro i hi
  have := Finset.mem_range.mp hi
  exact h.1 _ (by unfold interiorTime; omega)

theorem actual_box (he : N = 2 * n) (h : law (odd .stress β z) n t)
    (hw : 0 < w) (hn : 128 * w < n) :
    let F := signal .stress β z
    0 < earlyOf F w ∧ 0 ≤ loss F w ∧ loss F w ≤ 2 := by
  intro F
  have hp : 0 < earlyOf F w := by
    refine div_pos (Finset.sum_pos ?_ (Finset.nonempty_range_iff.mpr hw.ne')) (by positivity)
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 254*w+2*i+1 = 2*(127*w+i)+1 by omega]
    exact h.1 _ (by unfold interiorTime; omega)
  have hs : |displacedOf F w| ≤ earlyOf F w := stress_box β z he hw hn
  refine ⟨hp,div_nonneg (sub_nonneg.mpr (abs_le.mp hs).2) hp.le,?_⟩
  rw [loss,div_le_iff₀ hp]
  linarith only [(abs_le.mp hs).1]

theorem retention (h : law (odd o β z) n t) (hw : 0 < w)
    (hl : beginAt t + t ≤ 132 * w) (hn : 266 * w < n) :
    stepFactor t ^ (133*w) * late o β z w ≤ late o β z (2*w) := by
  rw [exact_late,exact_late,split_range,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  push_cast
  let f := odd o β z
  let c := stepFactor t ^ (133*w)
  have a (i : ℕ) (hi : i < w) (r : ℕ) (hr : r ≤ 133*w)
      (hb : 132*w+i+r+1 < n) : c*f (132*w+i) ≤ f (132*w+i+r) := by
    have hp := h.1 (132*w+i) (by unfold interiorTime; omega)
    have ha : c ≤ stepFactor t ^ r :=
      pow_le_pow_of_le_one (step_pos t).le (step_le t) hr
    exact (mul_le_mul_of_nonneg_right ha hp.le).trans (h.2.1 _ r (by omega) hb)
  have b : (2*c) * ∑ i ∈ Finset.range w, f (132*w+i) ≤
      ∑ i ∈ Finset.range w, (f (132*(2*w)+2*i) + f (132*(2*w)+(2*i+1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [mul_assoc,two_mul,show 132*(2*w)+2*i = 132*w+i+(132*w+i) by omega,
      show 132*(2*w)+(2*i+1) = 132*w+i+(132*w+i+1) by omega]
    exact add_le_add (a i hi' _ (by omega) (by omega)) (a i hi' _ (by omega) (by omega))
  unfold c f at b
  linarith only [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ w by positivity)]

theorem tail_mask (o : Channel) (βs : ℕ → ℝ) (m w : ℕ) (z : Site4D (cube4 N))
    (A : Finset ℕ) (h : law (odd o (βs m) z) n t) (hw : 0 < w)
    (ha : ∀ i ∈ A, beginAt t + t ≤ 132 * (2 ^ i * w) ∧ 266 * (2 ^ i * w) < n) :
    let u := rows o βs m w z
    let g := drift o βs m
    let cost := fun i : ℕ ↦ 256 * g i * stepFactor t ^ (133*(2^i*w))
    (∀ i ∈ A, 0 < u i ∧ 0 < u (i+1) ∧ cost i ≤ ratio u g i) ∧
    (∏ i ∈ A, cost i) ≤ ∏ i ∈ A, ratio u g i := by
  intro u g cost
  have hg (i : ℕ) : 0 ≤ g i := by
    unfold g
    cases o <;> simp only [drift] <;> positivity
  have hr (i : ℕ) (hi : i ∈ A) : 0 < u i ∧ 0 < u (i+1) ∧ cost i ≤ ratio u g i := by
    obtain ⟨hl,hn⟩ := ha i hi
    have hw' : 0 < 2^i*w := by positivity
    have hu : 0 < u i := late_pos h hw' (by omega)
    refine ⟨hu,?_,(le_div_iff₀ hu).mpr ?_⟩
    · unfold u rows
      rw [pow_succ',mul_assoc 2]
      exact late_pos h (by positivity) (by omega)
    · unfold cost u rows
      rw [pow_succ',mul_assoc 2,mul_assoc (256*g i)]
      exact mul_le_mul_of_nonneg_left (retention h hw' hl hn) (mul_nonneg (by norm_num) (hg i))
  refine ⟨hr,Finset.prod_le_prod₀ ?_ (fun i hi ↦ (hr i hi).2.2)⟩
  intro i _
  exact mul_nonneg (mul_nonneg (by norm_num) (hg i)) (pow_nonneg (step_pos t).le _)

/-- No restriction on the chart at the final width. The initial physical
length is short enough to fit even at K = 0. -/
theorem all_later (βs : ℕ → ℝ) (hb : Tendsto βs atTop atTop) (M : ℕ) [NeZero M]
    (K : ℕ → ℕ) :
    ∃ T : ℕ, 2304 ≤ T ∧ ∀ j w : ℕ, 0 < w → 133*w < 2^j*M →
    ∀ᶠ m in atTop, ∀ z : Site4D (cube4 (twoLoopTorusSide M K m)),
      let v := 2^(m-j)*w
      let F := signal .stress (βs m) z
      (0 < earlyOf F v ∧ 0 ≤ loss F v ∧ loss F v ≤ 2) ∧
      ∀ o : Channel, (∀ i ≤ m-j, 0 < rows o βs m w z i) ∧
      ∀ t : ℕ, T ≤ t → 16*t^18 ≤ twoLoopTorusSide M K m → (t:ℝ)^126 ≤ βs m →
      ∀ A ⊆ Finset.range (m-j), (∀ i ∈ A, beginAt t+t ≤ 132*(2^i*w)) →
        let u := rows o βs m w z
        let g := drift o βs m
        let cost := fun i : ℕ ↦ 256 * g i * stepFactor t ^ (133*(2^i*w))
        (∀ i ∈ A, 0 < u i ∧ 0 < u (i+1) ∧ cost i ≤ ratio u g i) ∧
        (∏ i ∈ A, cost i) ≤ ∏ i ∈ A, ratio u g i := by
  obtain ⟨P,hP,p⟩ := through_period .pseudo
  obtain ⟨R,_,r⟩ := through_period .stress
  let T := max P R
  refine ⟨T,hP.trans (le_max_left _ _),?_⟩
  intro j w hw hl
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (16*T^18:ℕ),
    hb.eventually_ge_atTop ((T:ℝ)^126)] with m hj hm hβ z v F
  let l := 2^K m * dyadicConfBase M m
  have he : twoLoopTorusSide M K m = 2*l := rfl
  have hm' : m ≤ l := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_right _ (NeZero.pos M)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hv : 0 < v := by unfold v; positivity
  have fit : 133*v < l := by
    calc
      133*v = 2^(m-j)*(133*w) := by unfold v; ring
      _ < 2^(m-j)*(2^j*M) := Nat.mul_lt_mul_of_pos_left hl (by positivity)
      _ = dyadicConfBase M m := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj]; rfl
      _ ≤ l := Nat.le_mul_of_pos_left _ (by positivity)
  have H (o : Channel) (t : ℕ) (ht : T ≤ t) (hs : 16*t^18 ≤ twoLoopTorusSide M K m)
      (h : (t:ℝ)^126 ≤ βs m) : law (odd o (βs m) z) l t := by
    cases o with
    | pseudo => exact p he ((le_max_left _ _).trans ht) hs h z
    | stress => exact r he ((le_max_right _ _).trans ht) hs h z
  have H₀ (o : Channel) := H o T le_rfl (by omega) hβ
  refine ⟨actual_box he (H₀ .stress) hv (by omega),?_⟩
  intro o
  constructor
  · intro i hi
    have hi' : 2^i*w ≤ v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
    exact late_pos (H₀ o) (by positivity) (by omega)
  intro t ht hs h A hA h'
  refine tail_mask o βs m w z A (H o t ht hs h) hw ?_
  intro i hi
  have hi' : 2^(i+1)*w ≤ v := Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp (hA hi)))
  rw [pow_succ',mul_assoc] at hi'
  exact ⟨h' i hi,by omega⟩

end
end Aperanton.ActualWilsonRowBoundsAfterTheLastCoveredRadius4D
