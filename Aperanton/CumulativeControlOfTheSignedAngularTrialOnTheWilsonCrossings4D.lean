/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
import Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D

/-!
# Choosing the duration on every Wilson crossing from magnetic differences

At the two-loop clock use only the difference of the two sums of squares
to choose the trial duration. Evaluate the resulting signed angular pairing
at its full normalization. Compare to any durations in the unit interval.

The cost of choosing the duration this way is bounded over arbitrary finite
sets of late crossings. The reciprocal of the clipped duration is Lipschitz
in the signed reading. This gives a second power of the error, weighted by
the actual time spent crossing. Disjoint intervals then pay for the sum.
-/

namespace Aperanton.CumulativeControlOfTheSignedAngularTrialOnTheWilsonCrossings4D

open Finset Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt rate samples first least ascent dyadic_start coefficients successor credit
   credit_nonneg first_pos growth)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (logWeight lowerClock speed)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D (sample_floor)
open Aperanton.OptimalTrialDurationsAndTheSignedSeamSumOnWilsonCrossings4D
  (best best_range best_le quadratic elapsed elapsed_eq)
open Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
  (blocks blocks_upper blocks_nonneg slope_split spread signedAngular signed_angular_error)
open Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D
  (allowance allowance_summable eventually_inside_collar)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)

private theorem dp : 0 < δ := sub_pos.mpr cap_lt

private theorem weight_le : logWeight ≤ 1/8 := by
  unfold logWeight
  linarith only [faithfulOneLoopSlope_le_window su2F rfl]

private theorem clip (r : ℝ) : best 1 r * max δ r = δ := by
  unfold best
  rw [one_mul]
  split_ifs with h
  · rw [max_eq_left h,one_mul]
  · rw [max_eq_right (le_of_not_ge h),div_mul_cancel₀ _ (dp.trans (lt_of_not_ge h)).ne']

private theorem clip_le (r : ℝ) : best 1 r * r ≤ δ :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) (best_range one_pos r).1.le).trans_eq (clip r)

private theorem change_bound (r u : ℝ) :
    |best 1 r - best 1 u| * δ ≤ best 1 r * best 1 u * |r - u| := by
  have he : (best 1 r - best 1 u) * δ =
      best 1 r * best 1 u * (max δ u - max δ r) := by
    linear_combination best 1 u * clip r - best 1 r * clip u
  have hm : |max δ u - max δ r| ≤ |r - u| := by
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_),
      sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
    all_goals linarith only [le_max_left δ r,le_max_right δ r,le_max_left δ u,
      le_max_right δ u,le_abs_self (r - u),neg_le_abs (r - u),abs_nonneg (r - u)]
  have h := mul_pos (best_range one_pos r).1 (best_range one_pos u).1
  rw [← abs_of_pos dp,← abs_mul,he,abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left hm h.le

private theorem trial_cost (r u : ℝ) {D : ℝ}
    (hr : best 1 r * |r - u| ≤ D) (hu : best 1 u * |r - u| ≤ D)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    quadratic r (best 1 u) - quadratic r w ≤
      (2 * D^2 / δ^2) * best 1 r := by
  let q := best 1 r
  let p := best 1 u
  have hq : 0 < q := (best_range one_pos _).1
  have hp : 0 < p := (best_range one_pos _).1
  have hd := dp
  have hc : quadratic u p ≤ quadratic u q :=
    best_le one_pos u hq.le (best_range one_pos _).2
  have hx : quadratic r q ≤ quadratic r w := best_le one_pos r hw hw'
  have hy : quadratic r p - quadratic r q =
      quadratic u p - quadratic u q + ((q-p)*(q+p)*(u-r)) / δ := by
    unfold quadratic
    ring
  have hD := (mul_nonneg hp.le (abs_nonneg (r - u))).trans hu
  have hh : (q+p) * |r - u| ≤ 2*D := by rw [add_mul,two_mul]; exact add_le_add hr hu
  refine (sub_le_sub_left hx (quadratic r p)).trans ?_
  rw [hy]
  refine (add_le_of_nonpos_left (sub_nonpos.mpr hc)).trans ?_
  apply (div_le_div_of_nonneg_right (le_abs_self _) hd.le).trans
  rw [abs_mul,abs_mul,abs_of_pos (add_pos hq hp),abs_sub_comm u r,mul_assoc]
  have hb : |q-p| * δ ≤ q * D :=
    (change_bound r u).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hq.le)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul ((le_div_iff₀ hd).mpr hb) hh (by positivity) (by positivity)) hd.le).trans_eq ?_
  unfold q
  generalize δ = d
  ring

private theorem weighted_cost {r u K t : ℝ} (ht : base ≤ t) (hk : 0 ≤ K)
    (hr : 0 < r) (hl : r - K / t ≤ u) (hu : u ≤ r + r / (8 * t) + K / t)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    quadratic r (best 1 u) - quadratic r w ≤
      (2 * (δ+2*K)^2 / δ^2) * (best 1 r / t^2) := by
  have ht' : 0 < t := by linarith only [ht]
  have hi : K / t ≤ 6*K := by
    rw [div_le_iff₀ ht']
    linarith only [mul_le_mul_of_nonneg_left ht hk,hk]
  have he : |r - u| * t ≤ r/8 + K := by
    rw [← le_div_iff₀ ht',add_div,div_div,abs_sub_le_iff]
    constructor <;> linarith only [hl,hu,show 0 ≤ r / (8 * t) by positivity]
  have ha (x : ℝ) (hx : x*r ≤ δ + 6*K) (h : 0 ≤ x) (h' : x ≤ 1) :
      x*|r - u| ≤ (δ+2*K)/t := by
    rw [le_div_iff₀ ht',mul_assoc]
    refine (mul_le_mul_of_nonneg_left he h).trans ?_
    linarith only [hx,mul_le_mul_of_nonneg_right h' hk,dp,hk]
  have hh : best 1 u * r ≤ δ + 6*K := by
    have h := mul_le_mul_of_nonneg_left hl (best_range one_pos u).1.le
    linarith only [h,clip_le u,hi,mul_le_mul_of_nonneg_right (best_range one_pos u).2
      (show 0 ≤ K / t by positivity)]
  refine (trial_cost r u (ha _ ((clip_le r).trans (le_add_of_nonneg_right (by positivity)))
    (best_range one_pos r).1.le (best_range one_pos r).2)
    (ha _ hh (best_range one_pos u).1.le (best_range one_pos u).2) hw hw').trans_eq ?_
  rw [div_pow]
  ring

private theorem reciprocal {x y t q : ℝ} (hx : base ≤ x) (ht : x ≤ t)
    (hq : 0 < q) (h₁ : q ≤ 1) (h : q ≤ y - x) :
    q/t^2 ≤ 7 * (1/x - 1/y) := by
  have hx' : 0 < x := by linarith only [hx]
  have hy : 0 < y := by linarith only [h,hq,hx']
  have h₀ : q ≤ 6*x := by linarith only [h₁,hx]
  refine (div_le_div_of_nonneg_left hq.le (by positivity)
    (pow_le_pow_left₀ hx'.le ht 2)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h hx'.le,
    mul_le_mul_of_nonneg_right h₀ (hq.le.trans h)]

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N] (z : ℕ → ℝ)
local notation "L" => dyadicConfBase N

def clippedTime (k : ℕ) := best 1 (rate (L k) (z k))

theorem duration_sum (hb : A base N ≤ 1 / 80) (hs : samples N z) (I : Finset ℕ) :
    ∑ k ∈ I, clippedTime N z k / (z k)^2 ≤ 7/base := by
  let f (k : ℕ) := first (L k)
  have hu (k : ℕ) : base ≤ f k := (least (dyadicConfBase_pos (NeZero.pos N) k)).1.1
  have hp (k : ℕ) : 0 < f k := first_pos (dyadicConfBase_pos (NeZero.pos N) k)
  have hx (k : ℕ) : clippedTime N z k / (z k)^2 ≤ 7 * (1 / f k - 1 / f (k+1)) := by
    have hL := dyadicConfBase_pos (NeZero.pos N) k
    have hk := dyadic_start hb k
    have hd : f k ≤ z k := (ascent hL hk).1.trans (hs k).1.1.le
    obtain ⟨hq,h₁⟩ := best_range one_pos (rate (L k) (z k))
    apply reciprocal (hu k) hd hq h₁
    have hc : clippedTime N z k ≤ elapsed N z k :=
      (le_div_iff₀ (hs k).2.2.1).mpr (clip_le _)
    refine (hc.trans (le_add_of_nonneg_right (credit_nonneg hL hk))).trans ?_
    rw [elapsed_eq N z hs]
    have h : f k ≤ f (k+1) := by unfold f; rw [successor]; exact (growth hL hk).le
    have hw := coefficients.1
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_log
      (add_pos (hp k) hw) (add_le_add h (le_refl logWeight))) hw.le
    change lowerClock (f (k+1)) - lowerClock (f k) ≤ _
    unfold lowerClock
    linarith only [hh]
  let n := I.sup id + 1
  have hi : I ⊆ range n := fun k h ↦ mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) h))
  have hn (k : ℕ) (_ : k ∈ range n) (_ : k ∉ I) : 0 ≤ clippedTime N z k / (z k)^2 :=
    div_nonneg (best_range one_pos _).1.le (sq_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg hi hn).trans ((sum_le_sum fun k _ ↦ hx k).trans ?_)
  rw [← mul_sum,sum_range_sub' (fun k ↦ 1/f k),div_eq_mul_one_div (7:ℝ) base]
  have h₀ : (0:ℝ) < base := by norm_num
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by have := hp n; positivity)).trans
    (one_div_le_one_div_of_le h₀ (hu 0))) (by norm_num)

def scale (N : ℕ) := 216 * (2 * (N:ℝ))^4

def reading (k : ℕ) := spread (2 * L k) (z k) k k k k

def magneticTrial (k : ℕ) := best 1 (reading N z k)

theorem retained (hN : 2 ≤ N) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |E t (boxFull4D (2*L k)) (blocks k k) -
      2 * E t (boxHalf4D (2*L k)) (blocks k k)| ≤ scale N / t := by
  have hk : 2 ^ k ≤ L k := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  have hl' : 2 ≤ L k := by
    exact hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have ef : EvenPeriods (boxFull4D (2*L k)) := fun i ↦
    ⟨2 * L k, by fin_cases i <;> rfl, by omega⟩
  have eh : EvenPeriods (boxHalf4D (2*L k)) := by
    intro i
    fin_cases i
    · exact ⟨L k,rfl,hl'⟩
    all_goals exact ⟨2 * L k,rfl,by omega⟩
  have hf := blocks_upper ef ht (k := k)
    (fun i ↦ by fin_cases i <;> simp [boxFull4D] <;> omega) le_rfl
  have hh := blocks_upper eh ht (k := k)
    (fun i ↦ by fin_cases i <;> simp [boxHalf4D] <;> omega) le_rfl
  rw [card_site4D_full] at hf
  rw [card_site4D_half] at hh
  have he : 216 * ((2*L k : ℕ):ℝ)^4 = scale N * 16^k := by
    unfold scale dyadicConfBase
    push_cast
    rw [show (16:ℝ)^k = ((2:ℝ)^k)^4 by rw [← pow_mul,mul_comm k, pow_mul]; norm_num]
    ring
  push_cast at hf hh he
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_self _ (mul_nonneg (by norm_num) (blocks_nonneg t _ _))).trans ?_
    rw [le_div_iff₀ ht]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 16^k)
    linarith only [hf,he]
  · refine (sub_le_self _ (blocks_nonneg t _ _)).trans ?_
    rw [le_div_iff₀ ht]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 16^k)
    linarith only [hh,he]

def price (N : ℕ) := 2 * (δ + 2 * scale N)^2 / δ^2

theorem rate_bounds (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    let r := rate (L k) (z k)
    r - scale N / z k ≤ reading N z k ∧
      reading N z k ≤ r + r / (8 * z k) + scale N / z k := by
  let t := z k
  let x := Klitys.defectSlope χ t (2*L k)
  let r := rate (L k) t
  have ht : base ≤ t := sample_floor N z hb hs k
  have hp : 0 < t := by linarith only [ht]
  have hw₀ := coefficients.1
  have hr : 0 < r := (hs k).2.2.1
  have he : r = (1 + logWeight / t) * x := rfl
  have hx : 0 < x := pos_of_mul_pos_right (he ▸ hr : 0 < (1 + logWeight / t) * x)
    (by positivity)
  have hl : x ≤ r := by
    rw [he,add_mul,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hf : r ≤ (1 + 1 / (8*t)) * x := by
    rw [he]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hx.le
    rw [← div_div]
    exact div_le_div_of_nonneg_right weight_le hp.le
  have hg : (1 + 1 / (8*t)) * x ≤ r + r/(8*t) := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add hl (div_le_div_of_nonneg_right hl (by positivity))
  have hd := dyadicConfBase_pos (NeZero.pos N) k
  have hu := slope_split (by omega : 2 ≤ 2*L k) hp k k k k
  change (1 + 1 / (8*t)) * x = reading N z k + _ at hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp (retained N hN k hp)
  exact ⟨by linarith only [hf,hu,h₂],by linarith only [hg,hu,h₁]⟩

theorem rate_cost (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (k : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    quadratic (rate (L k) (z k)) (magneticTrial N z k) - quadratic (rate (L k) (z k)) w ≤
      price N * (clippedTime N z k / (z k)^2) := by
  have h := rate_bounds N z hN hb hs k
  exact weighted_cost (sample_floor N z hb hs k) (by unfold scale; positivity)
    (hs k).2.2.1 h.1 h.2 hw hw'

private theorem pred_pos (k : ℕ) : 0 < 2 * L k - 1 := by
  have := dyadicConfBase_pos (NeZero.pos N) k
  omega

/-- The signed projection at the midpoint with the two-loop clock multiplier. -/
def angularRate (k : ℕ) :=
  (1 + logWeight / z k) *
    signedAngular (pred_pos N k) ((L k - 1) / 2) (L k - 1) k (z k)

theorem angular_error :
    ∀ᶠ k : ℕ in atTop, ∀ y : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y → y k ≤ k →
      |angularRate N y k - rate (L k) (y k)| ≤ 2 * allowance (4*N) k := by
  filter_upwards [eventually_inside_collar] with k hk
  intro y hb hs hy
  let n := L k - 1
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  have hn : 2 ^ k ≤ L k := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  have hm : 2 * L k - 1 = n + n + 1 := by unfold n; omega
  have he : 2 * L k - 1 + 1 = 2 * L k := by omega
  obtain ⟨hr,hd⟩ := hk n (by unfold n; omega) (y k) hy
  have hv : 2 * (2 * L k - 1 + 1) ≤ 2 ^ k * (4*N) := by
    rw [he]
    unfold dyadicConfBase
    exact le_of_eq (by ring)
  have ht := sample_floor N y hb hs k
  have hp : 0 < y k := by linarith only [ht]
  have ha := signed_angular_error hm (pred_pos N k) (by omega : n/2 ≤ n)
    (by unfold n at hr; omega) hv hp hy (by omega)
  rw [he] at ha
  have hw : 1 + logWeight / y k ≤ 2 := by
    have : logWeight / y k ≤ 1 := (div_le_one hp).mpr (by linarith only [weight_le,ht])
    linarith only [this]
  have hw' := coefficients.1
  rw [angularRate,rate,← mul_sub,abs_mul,abs_of_pos
    (by positivity : 0 < 1 + logWeight / y k)]
  exact mul_le_mul hw ha (abs_nonneg _) (by norm_num)

def charge (k : ℕ) (q : ℝ) := quadratic (angularRate N z k) q - credit (L k)

private theorem compare {x r a p w : ℝ} (he : |x - r| ≤ 2 * a)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    quadratic x p - quadratic x w ≤ quadratic r p - quadratic r w + 2 / δ * a := by
  have hd := dp
  have h : |p^2 - w^2| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (sq_nonneg w)).trans (pow_le_one₀ hp hp'),
      (sub_le_self _ (sq_nonneg p)).trans (pow_le_one₀ hw hw')⟩
  have h₁ : (p^2 - w^2) * (x - r) ≤ 2 * a := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans he
  have h₂ := div_le_div_of_nonneg_right h₁ hd.le
  unfold quadratic
  linear_combination h₂

def budget (N : ℕ) := price N * (7/base) + 2 / δ * ∑' k, allowance (4*N) k

/-- On any finite subset of late crossings the total excess in signed angular
charge over *arbitrary* trials in [0,1] is uniformly bounded. The selected
durations depend only on the signed square sums, with no retained energy. -/
theorem signed_angular_trial (hN : 2 ≤ N) :
    ∃ j : ℕ, ∀ y : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y →
      ∀ I : Finset ℕ, (∀ k ∈ I, j ≤ k ∧ y k ≤ k) →
      ∀ w : ℕ → ℝ, (∀ k ∈ I, 0 ≤ w k ∧ w k ≤ 1) →
        ∑ k ∈ I, (charge N y k (magneticTrial N y k) - charge N y k (w k)) ≤ budget N := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (angular_error N)
  refine ⟨j,fun y hb hs I hi w hw ↦ ?_⟩
  have hel (k : ℕ) (hk : k ∈ I) :
      charge N y k (magneticTrial N y k) - charge N y k (w k) ≤
        price N * (clippedTime N y k / (y k)^2) + 2 / δ * allowance (4*N) k := by
    obtain ⟨hp,hp'⟩ := best_range one_pos (reading N y k)
    obtain ⟨hl,hu⟩ := hw k hk
    obtain ⟨hj',hy⟩ := hi k hk
    rw [charge,charge,sub_sub_sub_cancel_right]
    exact (compare (hj k hj' y hb hs hy) hp.le hp' hl hu).trans
      (add_le_add (rate_cost N y hN hb hs k hl hu) le_rfl)
  refine (sum_le_sum hel).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hd := dp
  exact add_le_add
    (mul_le_mul_of_nonneg_left (duration_sum N y hb hs I) (by unfold price; positivity))
    (mul_le_mul_of_nonneg_left ((allowance_summable (4*N)).sum_le_tsum I
      (fun _ _ ↦ by unfold allowance; positivity)) (by positivity))

private theorem clipped_upper (r : ℝ) :
    quadratic r (best 1 r) ≤ best 1 r * (speed / δ * r - 1) := by
  have hd := dp
  have hv : speed ≤ 1 := by
    unfold speed
    have hx := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [faithfulOneLoopSlope_le_window su2F rfl,
      mul_lt_mul_of_pos_left Real.log_two_lt_d9 hx]
  unfold quadratic best
  rw [one_mul]
  generalize δ = d at hd ⊢
  split_ifs with h
  · field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h)]
  · have hr := hd.trans (lt_of_not_ge h)
    exact le_of_eq (by field_simp; ring)

private theorem absorb {K t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    K / t ≤ η + K^2 / (4 * η) / t^2 := by
  field_simp
  nlinarith only [sq_nonneg (2*η*t-K)]

def excessPrice (N : ℕ) (η : ℝ) := price N + speed / δ * ((scale N)^2 / (4 * η))

def signedCost (k : ℕ) (η : ℝ) :=
  clippedTime N z k * (speed / δ * (reading N z k + η) - 1) - credit (L k)

private theorem step_bound (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {η : ℝ} (hη : 0 < η) (k : ℕ)
    (ha : |angularRate N z k - rate (L k) (z k)| ≤ 2 * allowance (4 * N) k) :
    max (charge N z k (magneticTrial N z k) - signedCost N z k η) 0 ≤
      excessPrice N η * (clippedTime N z k / (z k)^2) + 2 / δ * allowance (4*N) k := by
  let r := rate (L k) (z k)
  let q := clippedTime N z k
  have hd := dp
  have hv := coefficients.2
  have ht : 0 < z k := lt_of_lt_of_le (by norm_num : (0:ℝ) < base) (sample_floor N z hb hs k)
  obtain ⟨hp,hp'⟩ := best_range one_pos (reading N z k)
  have hq : 0 < q ∧ q ≤ 1 := best_range one_pos r
  have he : r ≤ reading N z k + η + ((scale N)^2 / (4*η)) / (z k)^2 := by
    linarith only [(rate_bounds N z hN hb hs k).1,absorb (K := scale N) ht hη]
  have hm : quadratic (angularRate N z k) (magneticTrial N z k) - quadratic r q ≤
      price N * (q / (z k)^2) + 2 / δ * allowance (4*N) k := by
    have hh := compare ha hp.le hp' (le_refl 0) zero_le_one
    simp only [quadratic,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul] at hh
    have hu := rate_cost N z hN hb hs k hq.1.le hq.2
    change quadratic r (magneticTrial N z k) - quadratic r q ≤ _ at hu
    unfold quadratic at hu ⊢
    unfold magneticTrial r at hu ⊢
    linarith only [hh,hu]
  have hx : quadratic r q ≤ q * (speed / δ * r - 1) := clipped_upper r
  have hs' := mul_le_mul_of_nonneg_left he (mul_nonneg hq.1.le (div_pos hv hd).le)
  apply max_le
  · unfold charge signedCost excessPrice
    change quadratic _ _ - _ - (q * _ - _) ≤ _ * (q / _) + _
    linear_combination hm + hx + hs'
  · have := hq.1
    unfold excessPrice price allowance
    change 0 ≤ _ * (q / _) + _
    positivity

def bound (N : ℕ) (η : ℝ) :=
  excessPrice N η * (7/base) + 2 / δ * ∑' k, allowance (4*N) k

/-- The positive excess over the signed magnetic cost has a uniform sum.
The price holds for every positive margin, with the pre-ascent credit kept. -/
theorem uniform_excess (hN : 2 ≤ N) :
    ∃ j : ℕ, ∀ y : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y →
      ∀ I : Finset ℕ, (∀ k ∈ I, j ≤ k ∧ y k ≤ k) → ∀ η : ℝ, 0 < η →
        ∑ k ∈ I, max (charge N y k (magneticTrial N y k) - signedCost N y k η) 0 ≤
          bound N η := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (angular_error N)
  refine ⟨j,fun y hb hs I hi η hη ↦ ?_⟩
  refine (sum_le_sum fun k hk ↦ step_bound N y hN hb hs hη k
    (hj k (hi k hk).1 y hb hs (hi k hk).2)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hd := dp
  have hv := coefficients.2
  exact add_le_add
    (mul_le_mul_of_nonneg_left (duration_sum N y hb hs I)
      (by unfold excessPrice price; positivity))
    (mul_le_mul_of_nonneg_left ((allowance_summable (4*N)).sum_le_tsum I
      (fun _ _ ↦ by unfold allowance; positivity)) (by positivity))

/-- Absolute upper bound for the positive angular charges on every set
of late samples below the critical magnetic reading by a fixed margin. -/
theorem subcritical_sum (hN : 2 ≤ N) :
    ∃ j : ℕ, ∀ y : ℕ → ℝ, A base N ≤ 1 / 80 → samples N y →
      ∀ I : Finset ℕ, (∀ k ∈ I, j ≤ k ∧ y k ≤ k) → ∀ η : ℝ, 0 < η →
        (∀ k ∈ I, reading N y k ≤ δ / speed - η) →
        ∑ k ∈ I, max (charge N y k (magneticTrial N y k)) 0 ≤ bound N η := by
  obtain ⟨j,hj⟩ := uniform_excess N hN
  refine ⟨j,fun y hb hs I hi η hη he ↦ ?_⟩
  refine le_trans (sum_le_sum ?_) (hj y hb hs I hi η hη)
  intro k hk
  refine max_le_max (le_sub_iff_add_le.mpr (add_le_of_nonpos_right ?_)) le_rfl
  have hv := coefficients.2
  have hd := dp
  have hf : speed / δ * (reading N y k + η) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp (he k hk))
      (div_pos hv hd).le).trans_eq ?_
    generalize δ = d at hd ⊢
    field_simp
  have hc := credit_nonneg (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (best_range one_pos _).1.le
    (sub_nonpos.mpr hf)).trans hc)


end
end Aperanton.CumulativeControlOfTheSignedAngularTrialOnTheWilsonCrossings4D
