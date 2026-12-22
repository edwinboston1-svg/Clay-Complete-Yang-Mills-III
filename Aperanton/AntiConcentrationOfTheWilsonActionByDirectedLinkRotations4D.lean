import Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D

/-!
# Anti-concentration of the Wilson action by directed link rotations

Rotate one link in either of two opposite directions. Direct the flow
toward smaller action score, cutting it off when the change is too small.
The divergence has zero correlation with every continuous function
unaffected by that rotation. This gives a bound proportional to volume
for its second moment.

At a fixed score level, use an increasing function that goes from zero
to one just below that level. Its pairing with the divergence counts
downward crossings without cancellation. On the interval immediately
above the level there is a lower bound proportional to volume, as soon
as the score is at least six per site.
-/

noncomputable section

open MeasureTheory Filter Topology Set Finset
open Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.SU2RotationVariance
open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
open Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D (volume_pos)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)

namespace Aperanton.AntiConcentrationOfTheWilsonActionByDirectedLinkRotations4D

local notation "G" => SU2Group

def clip (x : ℝ) := min 1 (max 0 x)

theorem clip_cont : Continuous clip := continuous_const.min (continuous_const.max continuous_id')

theorem clip_mono : Monotone clip :=
  fun _ _ h ↦ min_le_min le_rfl (max_le_max le_rfl h)

theorem clip_zero {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  rw [clip, max_eq_left hx, min_eq_right zero_le_one]

theorem clip_one {x : ℝ} (hx : 1 ≤ x) : clip x = 1 :=
  min_eq_left (hx.trans (le_max_right _ _))

theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clip_pair {x y : ℝ} (h : x + y ≤ 1) :
    x + y - 1 / 4 ≤ clip (x - 1 / 8) + clip (y - 1 / 8) := by
  by_cases hx : 1 ≤ x - 1 / 8
  · rw [clip_one hx]
    linarith only [h, (clip_mem (y - 1 / 8)).1]
  by_cases hy : 1 ≤ y - 1 / 8
  · rw [clip_one hy]
    linarith only [h, (clip_mem (x - 1 / 8)).1]
  rw [clip, clip, min_eq_right (max_le zero_le_one (le_of_not_ge hx)),
    min_eq_right (max_le zero_le_one (le_of_not_ge hy))]
  linarith only [le_max_right (0 : ℝ) (x - 1 / 8), le_max_right (0 : ℝ) (y - 1 / 8)]

section Rotations

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Ξ" => field N
local notation "E" => Link4D N

def drop (t θ : ℝ) (e : E) (U : Ξ) := t * (score U - score (turn e θ U))

def rate (t θ : ℝ) (e : E) (U : Ξ) := clip (drop t θ e U - 1 / 8)

def current (t θ : ℝ) (e : E) (U : Ξ) :=
  rate t θ e U - rate t θ e (turn e (-θ) U) * ratio t e (-θ) U

def net (t θ : ℝ) (U : Ξ) := ∑ e, current t θ e U

theorem rate_cont (t θ : ℝ) (e : E) : Continuous (rate t θ e) :=
  clip_cont.comp ((continuous_const.mul
    (score_cont.sub (score_cont.comp (ct e θ)))).sub continuous_const)

theorem current_cont (t θ : ℝ) (e : E) : Continuous (current t θ e) :=
  (rate_cont t θ e).sub (((rate_cont t θ e).comp (ct e (-θ))).mul (cr _ _ _))

theorem net_cont (t θ : ℝ) : Continuous (net (N := N) t θ) :=
  continuous_finsetSum _ (fun e _ ↦ current_cont t θ e)

theorem rate_bounds (t θ : ℝ) (e : E) (U : Ξ) : rate t θ e U ∈ Set.Icc (0 : ℝ) 1 :=
  clip_mem _

theorem current_pair (t θ : ℝ) (e : E) {f : Ξ → ℝ} (hf : Continuous f) :
    av t N (fun U ↦ f U * current t θ e U) =
      av t N (fun U ↦ (f U - f (turn e θ U)) * rate t θ e U) := by
  let h := fun U ↦ f U * rate t θ e (turn e (-θ) U)
  have hh : Continuous h := hf.mul ((rate_cont t θ e).comp (ct e (-θ)))
  have h₁ : (fun U ↦ f U * current t θ e U) =
      fun U ↦ f U * rate t θ e U - h U * ratio t e (-θ) U := by
    funext U
    rw [current, mul_sub, ← mul_assoc]
  have h₂ : (fun U ↦ (f U - f (turn e θ U)) * rate t θ e U) =
      fun U ↦ f U * rate t θ e U - f (turn e θ U) * rate t θ e U := by
    funext U
    rw [sub_mul]
  have hr := rate_cont t θ e
  have ha : Continuous (fun U ↦ f U * rate t θ e U) := hf.mul hr
  have hb : Continuous (fun U ↦ h U * ratio t e (-θ) U) := hh.mul (cr _ _ _)
  have hu : Continuous (fun U ↦ f (turn e θ U) * rate t θ e U) := (hf.comp (ct e θ)).mul hr
  rw [h₁, h₂, av_sub t ha hb, av_sub t ha hu, back_integral t (-θ) e hh, neg_neg]
  simp only [h, turn_back]

theorem rate_far {e f : E} (hf : f ∉ nearby e) (t θ u : ℝ) (U : Ξ) :
    rate t θ f (turn e u U) = rate t θ f U := by
  have he := ratio_far hf t θ u U
  rw [ratio_formula, ratio_formula, Real.exp_eq_exp] at he
  have hd : drop t θ f (turn e u U) = drop t θ f U := by
    unfold drop score
    linarith only [he]
  rw [rate, rate, hd]

theorem current_far {e f : E} (hf : f ∉ nearby e) (t θ u : ℝ) (U : Ξ) :
    current t θ f (turn e u U) = current t θ f U := by
  rw [current, current, rate_far hf, turn_comm e f, rate_far hf, ratio_far hf]

theorem current_orthogonal {e f : E} (hf : f ∉ nearby e) (t θ : ℝ) :
    av t N (fun U ↦ current t θ f U * current t θ e U) = 0 := by
  rw [current_pair t θ e (current_cont _ _ _)]
  simp_rw [current_far hf, sub_self, zero_mul]
  exact av_const _ _

theorem current_square (hn : ∀ i, 2 ≤ N i) {t θ : ℝ}
    (ht : 0 ≤ t) (hθ : 24 * t * (1 - Real.cos θ) ≤ 1) (e : E) :
    av t N (fun U ↦ current t θ e U ^ 2) ≤ 4 := by
  have hp := ratio_sq_mean hn ht (show 24 * t * (1 - Real.cos (-θ)) ≤ 1 by
    rwa [Real.cos_neg]) e
  have hr : Continuous (fun U ↦ ratio t e (-θ) U ^ 2) := (cr _ _ _).pow 2
  have h : ∀ U, current t θ e U ^ 2 ≤ 1 + ratio t e (-θ) U ^ 2 := by
    intro U
    have hq : 0 ≤ ratio t e (-θ) U := (Real.exp_pos _).le
    obtain ⟨ha, hb⟩ := rate_bounds t θ e U
    obtain ⟨hc, hd⟩ := rate_bounds t θ e (turn e (-θ) U)
    have h₁ : current t θ e U ≤ 1 := (sub_le_self _ (mul_nonneg hc hq)).trans hb
    have h₂ : -ratio t e (-θ) U ≤ current t θ e U := by
      rw [current]
      linarith only [ha, mul_le_mul_of_nonneg_right hd hq]
    rcases le_total 0 (current t θ e U) with hh | hh
    · nlinarith only [sq_nonneg (ratio t e (-θ) U), hh, h₁]
    · nlinarith only [hh, h₂, hq]
  have hle := av_mono t (X := fun U ↦ current t θ e U ^ 2)
    (Y := fun U ↦ 1 + ratio t e (-θ) U ^ 2)
    ((current_cont _ _ _).pow 2) (continuous_const.add hr) h
  rw [av_add t continuous_const hr, av_const] at hle
  linarith only [hp, hle]

theorem mixed_current (hn : ∀ i, 2 ≤ N i) {t θ : ℝ}
    (ht : 0 ≤ t) (hθ : 24 * t * (1 - Real.cos θ) ≤ 1) (e f : E) :
    av t N (fun U ↦ current t θ f U * current t θ e U) ≤ 4 := by
  have h := square_test t 1 (current_cont t θ f) (current_cont t θ e)
  linarith only [h, current_square hn ht hθ e, current_square hn ht hθ f]

theorem net_second (hn : ∀ i, 2 ≤ N i) {t θ : ℝ}
    (ht : 0 ≤ t) (hθ : 24 * t * (1 - Real.cos θ) ≤ 1) :
    av t N (fun U ↦ net t θ U ^ 2) ≤ 384 * sites N := by
  have hrow (e : E) : av t N (fun U ↦ net t θ U * current t θ e U) ≤ 96 := by
    simp_rw [net, Finset.sum_mul]
    rw [av_sum t (fun (f : E) U ↦ current t θ f U * current t θ e U)
      (fun f ↦ (current_cont t θ f).mul (current_cont t θ e))]
    rw [← Finset.sum_subset (Finset.subset_univ (nearby e))
      (fun f _ hf ↦ current_orthogonal hf t θ)]
    calc
      _ ≤ ∑ _f ∈ nearby e, (4 : ℝ) := Finset.sum_le_sum fun f _ ↦ mixed_current hn ht hθ e f
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h : ((nearby e).card : ℝ) ≤ 24 := by exact_mod_cast nearby_card hn e
        linarith
  have he (U : Ξ) : net t θ U ^ 2 = ∑ e, net t θ U * current t θ e U := by
    rw [sq, ← Finset.mul_sum]; rfl
  simp_rw [he]
  rw [av_sum t (fun (e : E) U ↦ net t θ U * current t θ e U)
    (fun e ↦ (net_cont t θ).mul (current_cont t θ e))]
  calc
    _ ≤ ∑ _e : E, (96 : ℝ) := sum_le_sum fun e _ ↦ hrow e
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, card_link4D, ← card_site4D, sites]
      push_cast
      ring

theorem rate_pair (hn : ∀ i, 2 ≤ N i) {t θ : ℝ}
    (hθ : 24 * t * (1 - Real.cos θ) = 1) (e : E) (U : Ξ) :
    stapleSum e U / 12 - 1 / 4 ≤ rate t θ e U + rate t (-θ) e U := by
  have he : drop t θ e U + drop t (-θ) e U = stapleSum e U / 12 := by
    unfold drop score
    linarith only [congrArg (fun z ↦ t * z) (symmetric_turn hn e θ U),
      congrArg (fun z ↦ z * stapleSum e U) hθ]
  rw [← he]
  exact clip_pair (by rw [he]; linarith only [(abs_le.mp (abs_stapleSum_le hn e U)).2])

theorem rates_total (hn : ∀ i, 2 ≤ N i) {t θ : ℝ}
    (hθ : 24 * t * (1 - Real.cos θ) = 1) (U : Ξ) :
    score U / 3 - sites N ≤ ∑ e, (rate t θ e U + rate t (-θ) e U) := by
  have h : (∑ e : E, stapleSum e U) = 4 * score U :=
    sum_staple_eq_four_mul hn (fun p ↦ s (plaquetteHolonomy4D U p))
  refine le_trans ?_ (sum_le_sum (s := Finset.univ) fun e _ ↦ rate_pair hn hθ e U)
  rw [sum_sub_distrib, ← sum_div, h, sum_const, card_univ, nsmul_eq_mul, card_link4D,
    ← card_site4D, sites]
  push_cast
  linarith

end Rotations

section Crossing

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Ξ" => field N
local notation "E" => Link4D N

def gate (q x : ℝ) := clip (16 * (x - q) + 1) - 1 / 2

theorem gate_mono (q : ℝ) : Monotone (gate q) :=
  fun _ _ h ↦ sub_le_sub (clip_mono (by linarith)) le_rfl

def probe (t q : ℝ) (U : Ξ) := gate q (t * score U)

theorem probe_cont (t q : ℝ) : Continuous (probe (N := N) t q) :=
  (clip_cont.comp ((continuous_const.mul
    ((continuous_const.mul score_cont).sub continuous_const)).add continuous_const)).sub
      continuous_const

theorem probe_second (t q : ℝ) : av t N (fun U ↦ probe t q U ^ 2) ≤ 1 / 4 := by
  refine (av_mono t ((probe_cont t q).pow 2)
    (continuous_const (y := (1 : ℝ) / 4)) ?_).trans_eq (av_const _ _)
  intro U
  change probe t q U ^ 2 ≤ 1 / 4
  unfold probe gate
  obtain ⟨h₁, h₂⟩ := clip_mem (16 * (t * score U - q) + 1)
  nlinarith only [h₁, h₂]

def flux (t θ q : ℝ) (e : E) (U : Ξ) :=
  (probe t q U - probe t q (turn e θ U)) * rate t θ e U

def crossings (t θ q : ℝ) (U : Ξ) := ∑ e, flux t θ q e U

theorem flux_cont (t θ q : ℝ) (e : E) : Continuous (flux t θ q e) :=
  ((probe_cont t q).sub ((probe_cont t q).comp (ct e θ))).mul (rate_cont _ _ _)

theorem crossings_cont (t θ q : ℝ) : Continuous (crossings (N := N) t θ q) :=
  continuous_finsetSum _ (fun e _ ↦ flux_cont _ _ _ e)

theorem flux_nonneg (t θ q : ℝ) (e : E) (U : Ξ) : 0 ≤ flux t θ q e U := by
  by_cases h : drop t θ e U ≤ 1 / 8
  · rw [flux, rate, clip_zero (sub_nonpos.mpr h), mul_zero]
  have hx : t * score (turn e θ U) ≤ t * score U := by
    unfold drop at h
    linarith only [h]
  exact mul_nonneg (sub_nonneg.mpr (gate_mono q hx)) (rate_bounds t θ e U).1

theorem flux_eq (t θ q : ℝ) (e : E) (U : Ξ) (hq : t * score U ∈ Set.Icc q (q + 1 / 16)) :
    flux t θ q e U = rate t θ e U := by
  by_cases h : drop t θ e U ≤ 1 / 8
  · rw [flux, rate, clip_zero (sub_nonpos.mpr h), mul_zero]
  unfold drop at h
  have he : 1 ≤ 16 * (t * score U - q) + 1 := by linarith only [hq.1]
  have hl : 16 * (t * score (turn e θ U) - q) + 1 ≤ 0 := by linarith only [hq.2, h]
  unfold flux probe gate
  rw [clip_one he, clip_zero hl]
  ring

theorem crossings_identity (t θ q : ℝ) :
    av t N (crossings t θ q) = av t N (fun U ↦ probe t q U * net t θ U) := by
  simp_rw [net, Finset.mul_sum]
  unfold crossings
  rw [av_sum t (flux t θ q) (flux_cont t θ q),
    av_sum t (fun (e : E) U ↦ probe t q U * current t θ e U)
      (fun e ↦ (probe_cont _ _).mul (current_cont _ _ e))]
  exact sum_congr rfl fun e _ ↦ (current_pair _ _ e (probe_cont _ _)).symm

theorem crossings_bound (hn : ∀ i, 2 ≤ N i) {t θ : ℝ} (ht : 0 ≤ t)
    (hθ : 24 * t * (1 - Real.cos θ) ≤ 1) (q : ℝ) :
    av t N (crossings t θ q) ≤ 10 * Real.sqrt (sites N) := by
  rw [crossings_identity]
  let r := Real.sqrt (sites N)
  have hr : 0 < r := Real.sqrt_pos.mpr (volume_pos N)
  have he : r ^ 2 = sites N := Real.sq_sqrt (volume_pos N).le
  have h := square_test t (40 * r) (probe_cont (N := N) t q) (net_cont t θ)
  have hp := mul_le_mul_of_nonneg_left (probe_second (N := N) t q) (sq_nonneg (40 * r))
  apply le_of_mul_le_mul_left _ hr
  change r * _ ≤ r * (10 * r)
  linarith only [h, hp, net_second hn ht hθ, he, volume_pos N]

theorem crossings_lower (hn : ∀ i, 2 ≤ N i) {t θ : ℝ}
    (hθ : 24 * t * (1 - Real.cos θ) = 1) {q : ℝ} (U : Ξ)
    (h : 6 * sites N ≤ score U) (hq : t * score U ∈ Set.Icc q (q + 1 / 16)) :
    sites N ≤ crossings t θ q U + crossings t (-θ) q U := by
  simp only [crossings, flux_eq _ _ _ _ U hq, ← Finset.sum_add_distrib]
  exact le_trans (by linarith only [h]) (rates_total hn hθ U)

theorem crossings_nonneg (t θ q : ℝ) (U : Ξ) : 0 ≤ crossings t θ q U :=
  sum_nonneg fun e _ ↦ flux_nonneg _ _ _ e U

end Crossing

section Level

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Ξ" => field N
local notation "Ω" => linkHaar4D G N
local notation "W" => wilsonBoltzmann4D s

def slice (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t q : ℝ) : Set (field N) :=
  {U | t * score U ∈ Set.Icc q (q + 1 / 16)}

theorem slice_measurable (t q : ℝ) : MeasurableSet (slice N t q) :=
  measurableSet_Icc.preimage (continuous_const.mul score_cont).measurable

def chance (t : ℝ) (D : Set Ξ) := part Ω score t D / partition Ω score t

theorem compare_integral {t : ℝ} {D : Set Ξ} (hd : MeasurableSet D)
    {f : Ξ → ℝ} (hf : Continuous f) (hp : ∀ U, 0 ≤ f U) {c : ℝ}
    (hl : ∀ U ∈ D, c ≤ f U) :
    c * chance t D ≤ av t N f := by
  have hw := continuous_wilsonBoltzmann4D G (N := N) cs t
  have hi := integrable_continuous_linkHaar4D G (hw.mul hf)
  have hic := (integrable_continuous_linkHaar4D G hw).const_mul c
  rw [chance, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (wilsonPartition4D_pos G cs t N).le
  change c * (∫ U in D, W t U ∂Ω) ≤ ∫ U, W t U * f U ∂Ω
  rw [← integral_const_mul]
  refine (setIntegral_mono_on hic.integrableOn hi.integrableOn hd ?_).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun U ↦
      mul_nonneg (wilsonBoltzmann4D_pos s t U).le (hp U)))
  intro U hu
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hl U hu) (wilsonBoltzmann4D_pos s t U).le

theorem upper_slice (hn : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 1 ≤ t) (q : ℝ) :
    chance t (slice N t q ∩ {U | 6 * sites N ≤ score U}) ≤ 20 / Real.sqrt (sites N) := by
  obtain ⟨θ, hθ⟩ := choose_angle ht
  have ht' : 0 ≤ t := by linarith
  have h₁ := crossings_bound hn ht' hθ.le q
  have h₂ := crossings_bound hn ht' (show 24 * t * (1 - Real.cos (-θ)) ≤ 1 by
    rw [Real.cos_neg, hθ]) q
  have hs : MeasurableSet {U : Ξ | 6 * sites N ≤ score U} :=
    (isClosed_le continuous_const score_cont).measurableSet
  have he := compare_integral (t := t) (f := fun U ↦ crossings t θ q U + crossings t (-θ) q U)
    ((slice_measurable t q).inter hs)
    ((crossings_cont t θ q).add (crossings_cont t (-θ) q))
    (fun U ↦ add_nonneg (crossings_nonneg _ _ _ U) (crossings_nonneg _ _ _ U))
    (c := sites N) (fun U hU ↦ crossings_lower hn hθ U hU.2 hU.1)
  rw [av_add t (crossings_cont _ _ _) (crossings_cont _ _ _)] at he
  have hr := Real.sqrt_pos.mpr (volume_pos N)
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc, ← sq, Real.sq_sqrt (volume_pos N).le]
  linarith only [h₁, h₂, he]

theorem chance_mono (t : ℝ) {D D' : Set Ξ} (h : D ⊆ D') :
    chance t D ≤ chance t D' := by
  apply div_le_div_of_nonneg_right _ (wilsonPartition4D_pos G cs t N).le
  exact setIntegral_mono_set (exp_int score_cont t).integrableOn
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Filter.Eventually.of_forall h)

theorem high_small :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) →
      chance t (highCost (N := N) score t) ≤ 1 / Real.sqrt (sites N) := by
  filter_upwards [both_high] with j h
  intro t ht N _ hn
  have hp := wilsonPartition4D_pos G cs t N
  refine ((div_le_iff₀ hp).mpr (h t ht N hn).1).trans ?_
  rw [neg_mul, Real.exp_neg, ← one_div]
  have hv := volume_pos N
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv) ?_
  have he : Real.sqrt (sites N) ≤ sites N + 1 := by
    nlinarith only [Real.sq_sqrt hv.le, sq_nonneg (Real.sqrt (sites N) - 1), hv]
  linarith only [he, Real.add_one_le_exp (31 * sites N), hv]

theorem slice_bound :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) →
      ∀ q : ℝ, chance t (slice N t q) ≤ 20 / Real.sqrt (sites N) := by
  have hg : Tendsto (fun j : ℕ ↦ speed * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop rates.1
  filter_upwards [high_small, eventually_ge_atTop 120, hg.eventually (eventually_ge_atTop 65)]
    with j h hj hb
  intro t ht N _ hn q
  have ht' : 65 ≤ t := hb.trans (band_floor ht)
  have hn' (i : Fin 4) : 2 ≤ N i := le_trans (by nlinarith) (hn i)
  have hv : 1 ≤ sites N := by
    unfold sites
    exact_mod_cast (show 1 ≤ Fintype.card (Site4D N) from Fintype.card_pos)
  by_cases he : 6 * t * sites N ≤ q
  · refine (chance_mono _ ?_).trans (upper_slice hn' (by linarith) q)
    intro U hu
    refine ⟨hu, ?_⟩
    change 6 * sites N ≤ score U
    apply le_of_mul_le_mul_left _ (show 0 < t by linarith)
    linarith only [he, hu.1]
  · refine (chance_mono _ ?_).trans ((h t ht N hn).trans
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)))
    intro U hu
    change 384 * sites N ≤ t * (ceiling N - score U)
    rw [Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D.volume_ceiling]
    linarith only [he, hu.2, mul_le_mul_of_nonneg_right ht' (show 0 ≤ sites N by linarith), hv]

theorem chance_wilson (t : ℝ) {D : Set Ξ} (h : MeasurableSet D) :
    chance t D = Aperanton.MonopoleFreeOpenCylinder4D.wilsonProb4D G s t N D := by
  rw [Aperanton.MonopoleFreeOpenCylinder4D.wilsonProb4D, integral_indicator h]
  rfl

theorem chance_union {ι : Type} (t : ℝ) (I : Finset ι) (D : ι → Set Ξ)
    (hd : ∀ i, MeasurableSet (D i)) :
    chance t (⋃ i ∈ I, D i) ≤ ∑ i ∈ I, chance t (D i) := by
  classical
  let f := fun U : Ξ ↦ Real.exp (t * score U)
  have hi : Integrable f Ω := exp_int score_cont t
  have hU : MeasurableSet (⋃ i ∈ I, D i) := I.measurableSet_biUnion (fun i _ ↦ hd i)
  have h : (∫ U in ⋃ i ∈ I, D i, f U ∂Ω) ≤ ∑ i ∈ I, ∫ U in D i, f U ∂Ω := by
    rw [← integral_indicator hU]
    simp_rw [← integral_indicator (hd _)]
    rw [← integral_finsetSum I (fun i _ ↦ hi.indicator (hd i))]
    refine integral_mono (hi.indicator hU) (integrable_finsetSum I fun i _ ↦ hi.indicator (hd i))
      ?_
    intro U
    have hpos (i : ι) (_ : i ∈ I) : 0 ≤ (D i).indicator f U :=
      Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    by_cases he : U ∈ ⋃ i ∈ I, D i
    · rw [Set.indicator_of_mem he]
      obtain ⟨i, hi', hu⟩ := Set.mem_iUnion₂.mp he
      exact (Set.indicator_of_mem hu f).ge.trans (single_le_sum hpos hi')
    rw [Set.indicator_of_notMem he]
    exact sum_nonneg hpos
  simp only [chance, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (wilsonPartition4D_pos G cs t N).le

theorem many_slices :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) →
      ∀ (I : Finset ℤ) (q : ℤ → ℝ),
        chance t (⋃ i ∈ I, slice N t (q i)) * Real.sqrt (sites N) ≤ 20 * I.card := by
  filter_upwards [slice_bound] with j h
  intro t ht N _ hn I q
  have hr := Real.sqrt_pos.mpr (volume_pos N)
  rw [← le_div_iff₀ hr]
  refine (chance_union t I (fun i ↦ slice N t (q i)) (fun _ ↦ slice_measurable _ _)).trans ?_
  refine (sum_le_sum fun i (_ : i ∈ I) ↦ h t ht N hn (q i)).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm (I.card : ℝ)]

theorem volume_floor :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) →
      ∀ (I : Finset ℤ) (q : ℤ → ℝ), 1 / 100 ≤ chance t (⋃ i ∈ I, slice N t (q i)) →
        Real.sqrt (sites N) ≤ 2000 * I.card := by
  filter_upwards [many_slices] with j h
  intro t ht N _ hn I q hp
  linarith only [h t ht N hn I q, mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (sites N))]

end Level

end Aperanton.AntiConcentrationOfTheWilsonActionByDirectedLinkRotations4D
