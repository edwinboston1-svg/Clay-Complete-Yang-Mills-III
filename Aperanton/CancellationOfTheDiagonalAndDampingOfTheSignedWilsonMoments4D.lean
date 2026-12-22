import Aperanton.UniformCubicDegreeForTheSignedResponseAtAllWilsonCrossings4D
import Aperanton.WeakCouplingFloor4D
import Aperanton.CarrierSmallBallRate4D

/-!
# The diagonal cancellation in the signed Wilson response

After integrating a perfect cover, the diagonal second moments are fixed by the
one-link Riccati equation. The retained pair sum counts ordered distinct stars.
Its reference value uses the mean over a uniformly chosen star. This convention
does not require invariance of the retained law under permutations of the stars.

The signed slope satisfies S' + d S = R. The source R uses only the first
spread moment and the ordered distinct pairs. The damping d is at least
24 - ε at sufficiently large coupling, uniformly in the side.

At each sample mark the index if R exceeds one somewhere in the preceding
3/8 of the positive coupling axis. The sum of positive polynomial increments
on the unmarked indices is bounded uniformly over all prefixes. Each unmarked
index advances the corrected clock by at least 10/9 of the two-loop speed.
The correction to the clock is bounded. The final theorem gives the joint
obstruction in terms of the marked count and its signed polynomial sum.
-/

noncomputable section
set_option autoImplicit false

namespace Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D

open Finset hiding box
open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PerfectCoverDecimation4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D (continuous_chi)
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius radius_cont)
open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D
  (bulk_identity)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (value value_cont half_side full_side half_even full_even conditional_mean)
open Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D
  (spread rate rate_eq v_deriv)
open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
  (stars stars_integrable box box_value box_mul box_const box_sub)
open Aperanton.HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D
  (power power_cont signed)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope curvature)

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

section Box

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => (CoverLink N → G)
local notation "Y" => (KeptLink N → G)
local notation "ν" => Measure.pi (fun _ : CoverLink N ↦ μH)
local notation "σ" => Measure.pi (fun _ : KeptLink N ↦ μH)

/-- Conditional second moment with the diagonal term evaluated at every star. -/
theorem conditional_second_moment (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (U : Y) (t : ℝ) :
    (∫ V : X, wilsonBoltzmann4D χ t (merge V U) * plaqSum χ (merge V U) ^ 2 ∂ν) =
      decimatedWeight χ t U * ((∑ a, value t (radius hN U a)) ^ 2 +
        ∑ a, rate (radius hN U a) t) := by
  let f := fun V : X ↦ plaqSum χ (merge V U)
  have hf : Continuous f := (continuous_plaqSum continuous_chi).comp
    (continuous_merge.comp (continuous_id.prodMk continuous_const))
  have hu : ProbabilityTheory.integrableExpSet f ν = univ := by
    refine eq_univ_of_forall fun b ↦ ?_
    exact (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht : t ∈ interior (ProbabilityTheory.integrableExpSet f ν) := by
    rw [hu, interior_univ]
    trivial
  have hw : HasDerivAt (fun s ↦ decimatedWeight χ s U)
      (decimatedWeight χ t U * ∑ a, value t (radius hN U a)) t := by
    rw [← conditional_mean hN hE]
    refine (ProbabilityTheory.hasDerivAt_mgf ht).congr_deriv ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
  have hv : HasDerivAt (fun s ↦ ∑ a, value s (radius hN U a))
      (∑ a, rate (radius hN U a) t) t :=
    HasDerivAt.fun_sum fun a _ ↦ v_deriv _ _
  have hd := ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real ht 1
  have he (s : ℝ) : (∫ V : X, f V ^ 1 * Real.exp (s * f V) ∂ν) =
      decimatedWeight χ s U * ∑ a, value s (radius hN U a) := by
    rw [← conditional_mean hN hE]
    simp only [pow_one]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
  simp_rw [he] at hd
  refine Eq.trans ?_ ((hd.unique (hw.mul hv)).trans (by ring))
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)

def retainedPairs (hN : ∀ i, 2 ≤ N i) (t : ℝ) (U : Y) :=
  (∑ a, value t (radius hN U a)) ^ 2 - ∑ a, value t (radius hN U a) ^ 2

theorem distinct_stars (hN : ∀ i, 2 ≤ N i) (t : ℝ) (U : Y) :
    retainedPairs hN t U =
    ∑ a, ∑ b ∈ univ.erase a, value t (radius hN U a) * value t (radius hN U b) := by
  rw [retainedPairs, sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum, ← add_sum_erase _ _ (mem_univ a), sq]
  ring

def localMoment (t r : ℝ) := 144 - 144 * power 1 r - 3 / t * value t r

theorem localMoment_cont (t : ℝ) : Continuous (localMoment t) :=
  (continuous_const.sub (continuous_const.mul (power_cont 1))).sub
    (continuous_const.mul (value_cont t))

theorem second_split (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    (U : Y) {t : ℝ} (ht : 0 < t) :
    (∫ V : X, wilsonBoltzmann4D χ t (merge V U) * plaqSum χ (merge V U) ^ 2 ∂ν) =
      decimatedWeight χ t U * retainedPairs hN t U + stars hN t (localMoment t) U := by
  have h (r : ℝ) : rate r t = localMoment t r - value t r ^ 2 := by
    unfold localMoment power spread
    apply mul_left_cancel₀ ht.ne'
    rw [rate_eq]
    field_simp
    ring
  rw [conditional_second_moment hN hE, retainedPairs, stars]
  simp_rw [h, sum_sub_distrib]
  ring

def pairMean (hN : ∀ i, 2 ≤ N i) (t : ℝ) :=
  (∫ U : Y, decimatedWeight χ t U * retainedPairs hN t U ∂σ) / wilsonPartition4D G χ t N

theorem second_mean (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i))
    {t : ℝ} (ht : 0 < t) :
    ymExpect4D G χ t N (fun U ↦ plaqSum χ U ^ 2) =
    pairMean hN t + box hN t (localMoment t) := by
  have hc (a : CoverLink N) : Continuous (fun U : Y ↦ value t (radius hN U a)) :=
    (value_cont t).comp (radius_cont hN hE a)
  have hp : Continuous (retainedPairs hN t) :=
    ((continuous_finsetSum _ fun a _ ↦ hc a).pow 2).sub
      (continuous_finsetSum _ fun a _ ↦ (hc a).pow 2)
  have hi : Integrable (fun U ↦ decimatedWeight χ t U * retainedPairs hN t U) σ :=
    ((continuous_decimatedWeight continuous_chi t).mul hp).integrable_of_hasCompactSupport
      (μ := σ) (HasCompactSupport.of_compactSpace _)
  have hf := (continuous_wilsonBoltzmann4D G (N := N) continuous_chi t).mul
    ((continuous_plaqSum continuous_chi).pow 2)
  have he := integral_linkHaar_eq_iterated hf
  simp only [Pi.mul_apply, Pi.pow_apply] at he
  simp_rw [second_split hN hE _ ht] at he
  rw [integral_add hi (stars_integrable hN hE t (localMoment_cont t))] at he
  unfold ymExpect4D pairMean box
  rw [← add_div]
  exact congrArg (· / _) he

def size (N : Fin 4 → ℕ) : ℝ := ↑(∏ i, N i)

theorem size_pos (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : 0 < size N :=
  Nat.cast_pos.mpr (prod_pos fun i _ ↦ NeZero.pos (N i))

def energy (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  ymExpect4D G χ t N (plaqSum χ)

def density (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  energy N t / size N

/-- Subtract the product of the two means averaged over ordered distinct stars. -/
def connectedPairs (hN : ∀ i, 2 ≤ N i) (t : ℝ) :=
  pairMean hN t - (energy N t - density N t) * energy N t

theorem variance (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 < t) :
    actionVariance χ t N = 144 * size N - 144 * box hN t (power 1) +
      connectedPairs hN t - (3 / t + density N t) * energy N t := by
  have hc : Continuous (fun r ↦ 144 - 144 * power 1 r) :=
    continuous_const.sub (continuous_const.mul (power_cont 1))
  rw [actionVariance, second_mean hN hE ht]
  unfold localMoment
  have hd : Continuous (fun r ↦ 3 / t * value t r) := continuous_const.mul (value_cont t)
  have hp : Continuous (fun r ↦ 144 * power 1 r) := continuous_const.mul (power_cont 1)
  rw [box_sub hN hE t hc hd, box_sub hN hE t continuous_const hp,
    box_mul, box_mul, box_const hN hE, box_value hN hE]
  unfold connectedPairs energy size
  ring

end Box

open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.WilsonTimeSymmetries4D

variable (L : ℕ) [NeZero L]

local notation "H" => boxHalf4D (2 * L)
local notation "F" => boxFull4D (2 * L)

def damping (t : ℝ) := 3 / t + density H t + density F t

def forcing (t : ℝ) := 144 * signed L t 1 -
  (connectedPairs (full_side L) t - 2 * connectedPairs (half_side L) t)

omit [NeZero L] in
theorem size_ratio : size F = 2 * size H := by
  rw [size, size, bulk_identity]
  push_cast
  ring

theorem mixed (t : ℝ) : density H t * energy F t = 2 * density F t * energy H t := by
  rw [density, density, size_ratio L]
  have h := size_pos H
  field_simp

theorem signed_equation {t : ℝ} (ht : 0 < t) :
    curvature L t + damping L t * slope L t = forcing L t := by
  have hl : 0 < 2 * L := Nat.mul_pos (by decide) (NeZero.pos _)
  change defectCurvature χ t (2 * L) + damping L t * defectSlope χ t (2 * L) = _
  rw [defectCurvature, actionVarianceHalf_of_pos χ t hl, actionVarianceFull_of_pos χ t hl,
    variance (half_side L) (half_even L) ht, variance (full_side L) (full_even L) ht,
    defectSlope, meanActionHalf_of_pos χ t hl, meanActionFull_of_pos χ t hl]
  change _ + damping L t * (2 * energy H t - energy F t) = _
  rw [damping, forcing, signed, size_ratio L]
  linear_combination -mixed L t

theorem damping_min {t : ℝ} (ht : 0 < t) : 3 / t ≤ damping L t := by
  have hl : 0 < 2 * L := Nat.mul_pos (by decide) (NeZero.pos _)
  have hh : 0 ≤ meanActionHalf χ t (2 * L) :=
    carrier_meanActionHalf_nonneg su2GaugeCarrier ht.le _
  have hf : 0 ≤ meanActionFull χ t (2 * L) :=
    carrier_meanActionFull_nonneg su2GaugeCarrier ht.le _
  rw [meanActionHalf_of_pos χ t hl] at hh
  rw [meanActionFull_of_pos χ t hl] at hf
  exact le_trans (le_add_of_nonneg_right (div_nonneg hh (size_pos H).le))
    (le_add_of_nonneg_right (div_nonneg hf (size_pos F).le))

/-- The floor is uniform in both box sizes, with any prescribed loss from 24. -/
theorem damping_floor {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∀ M : ℕ, ∀ [NeZero M],
      24 - ε ≤ damping M t := by
  have he : χ 1 = 2 := by
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    norm_num
  have hm (g : G) : χ g ≤ χ 1 := by
    rw [he]
    exact (le_abs_self _).trans (LinkForceSchwingerDyson4D.su2_abs_charPlaq_le_two g)
  obtain ⟨T,hT,h⟩ := WeakCouplingFloor4D.plaquette_floor_uniform
    (s := χ) continuous_chi hm (show 0 < ε / 12 by positivity)
  refine ⟨T,hT,?_⟩
  intro t ht M _
  have hv (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : 12 - ε / 2 ≤ density N t := by
    apply (le_div_iff₀ (size_pos N)).mpr
    have hu := h t ht N
    rw [he, card_plaquette4D] at hu
    push_cast at hu
    unfold size energy
    push_cast
    linarith only [hu]
  unfold damping
  linarith only [hv (boxHalf4D (2 * M)), hv (boxFull4D (2 * M)),
    div_pos (by norm_num : (0 : ℝ) < 3) (hT.trans_le ht)]

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt sample samples first lastCap ascent first_pos coefficients dyadic_start
   starting_sides successor time_mono)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (locate start short step step_range due threshold threshold_floor)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight target_eq lowerClock)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

/-- An excessive slope produces a strict forcing excess on the last increasing
net displacement above threshold. The witness lies within 3/8 of the sample. -/
theorem excess_point {t : ℝ} (ht : base ≤ t) (ha : A t (2 * L) < 1 / 80)
    (he : δ < step t * slope L t) :
    ∃ x ∈ Ioo (start L t 0) t, 0 < x ∧ t - x < 3 / 8 ∧
      step t * slope L t - δ <
        3 / 8 * (step t * forcing L x - damping L x * δ) := by
  have hL := NeZero.pos L
  have hp := (step_range ht).1
  have hq : step t * threshold t 0 = δ := by
    rw [threshold, mul_div_cancel₀ _ hp.ne', due, zero_div, add_zero]
  have hu : threshold t 0 < slope L t :=
    lt_of_mul_lt_mul_left (hq.trans_lt he) hp.le
  obtain ⟨hs,hv,hb,_⟩ := locate hL ht (le_refl (0 : ℝ))
  rw [min_eq_right hu.le] at hv
  have hlt := hs.2.lt_of_ne (fun hh ↦ hu.ne (hv.symm.trans (congrArg _ hh)))
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope (slope L) (curvature L) hlt
    (continuous_defectSlope su2GaugeCarrier.continuous_wilsonPlaq _).continuousOn
    (fun u _ ↦ hasDerivAt_defectSlope su2GaugeCarrier.continuous_wilsonPlaq u _)
  have hx0 := hs.1.trans_lt hx.1
  have hlen := (short hL ht (le_refl (0 : ℝ)) ha).1
  refine ⟨x,hx,hx0,by linarith only [hlen,hx.1],?_⟩
  rw [hv] at hd
  have hpos := hd.symm ▸ div_pos (sub_pos.mpr hu) (sub_pos.mpr hlt)
  have hmul := (eq_div_iff (sub_pos.mpr hlt).ne').mp hd
  have hxq := hb x ⟨hx.1,hx.2.le⟩
  have hdx := lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 3) hx0)
    (damping_min L hx0)
  have hr : curvature L x < forcing L x - damping L x * threshold t 0 := by
    rw [← signed_equation L hx0]
    linarith only [mul_lt_mul_of_pos_left hxq hdx]
  have hw := mul_lt_mul_of_pos_left hlen hpos
  rw [hmul] at hw
  rw [← hq]
  linarith only [mul_lt_mul_of_pos_left hw hp, mul_lt_mul_of_pos_left hr hp]

theorem late {c : ℝ} (hcut : c * speed < 24 * δ) :
    ∃ T : ℝ, base ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : ℝ, t - x < 3 / 8 →
      ∀ M : ℕ, ∀ [NeZero M], step t * c ≤ damping M x * δ := by
  have hδ := sub_pos.mpr cap_lt
  let g := 24 * δ - c * speed
  have hg : 0 < g := sub_pos.mpr hcut
  obtain ⟨U,hU,hu⟩ := damping_floor (show 0 < g / 2 / δ by positivity)
  refine ⟨max (U + 1) (speed * logWeight * c / (g / 2)), ?_, ?_⟩
  · exact le_trans (by linarith only [hU] : base ≤ U + 1) (le_max_left _ _)
  intro t ht x hx M _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have ht' : 0 < t := by linarith only [h₁,hU]
  have hu' := mul_le_mul_of_nonneg_right (hu x (by linarith only [h₁,hx]) M) hδ.le
  rw [sub_mul, div_mul_cancel₀ _ hδ.ne'] at hu'
  have hs : speed * logWeight / t * c ≤ g / 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ht').mpr
    rw [mul_comm (g / 2)]
    exact (div_le_iff₀ (by positivity : 0 < g / 2)).mp h₂
  unfold step
  rw [target_eq]
  unfold g at *
  linarith only [hu',hs]

/-- Only witnesses strictly above the cutoff inside the last short interval count. -/
def burst (c t : ℝ) : Prop :=
  ∃ x ∈ Ioo (start L t 0) t, t - x < 3 / 8 ∧ c < forcing L x

theorem quiet {c t T : ℝ} (hc : 0 < c) (ht : base ≤ t) (ha : A t (2 * L) < 1 / 80)
    (hT : T ≤ t → ∀ x : ℝ, t - x < 3 / 8 → step t * c ≤ damping L x * δ)
    (hquiet : ¬ burst L c t) (he : δ < step t * slope L t) :
    t < T ∧ step t * slope L t ≤ δ + c := by
  obtain ⟨x,hx,hp,hl,hs⟩ := excess_point L ht ha he
  have hx' : forcing L x ≤ c := le_of_not_gt fun h ↦ hquiet ⟨x,hx,hl,h⟩
  have hm := mul_le_mul_of_nonneg_left hx' (step_range ht).1.le
  have hd : 0 ≤ damping L x * δ :=
    mul_nonneg ((div_nonneg (by norm_num) hp.le).trans (damping_min L hp))
      (sub_nonneg.mpr cap_lt.le)
  refine ⟨lt_of_not_ge fun h ↦ ?_,?_⟩
  · linarith only [he,hs,hm,hT h x hl]
  · linarith only [hs,hm,hd,hc,mul_le_mul_of_nonneg_right (step_range ht).2 hc.le]

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (tangent tangent_eq growth least credit credit_nonneg)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D (sample_floor)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (minimumTime minimum_pos paired factor factor_pos)
open Aperanton.UniformCubicDegreeForTheSignedResponseAtAllWilsonCrossings4D
  (polynomialPart readout uniform_moment_tail)

/-- Clock time paid by a crossing with scaled slope at most δ + c. -/
def duration (c : ℝ) := δ * speed / (δ + c)

theorem duration_pos {c : ℝ} (hc : 0 < c) : 0 < duration c :=
  div_pos (mul_pos (sub_pos.mpr cap_lt) coefficients.2) (add_pos (sub_pos.mpr cap_lt) hc)

omit [NeZero L] in
theorem clock_cost {c t : ℝ} (hc : 0 < c) (hL : 0 < L) (hb : A base L ≤ 1 / 80)
    (hs : sample L t) (hr : step t * slope L t ≤ δ + c) :
    lowerClock (first L) + duration c ≤ lowerClock (first (2 * L)) := by
  change tangent L t ≤ _ at hr
  rw [tangent_eq] at hr
  have hδ := sub_pos.mpr cap_lt
  have hd : duration c ≤ lowerClock (first (2 * L)) - lowerClock (lastCap L) := by
    rw [hs.2.2.2, duration]
    apply (div_le_div_iff₀ (add_pos hδ hc) hs.2.2.1).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr hδ.le
  have h := credit_nonneg hL hb
  unfold credit at h
  linarith only [hd,h]

def clipped (c T : ℝ) (M : ℕ) :=
  min (lowerClock (first M)) (lowerClock T + duration c)

omit [NeZero L] in
theorem clipped_mono (c T : ℝ) (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    clipped c T L ≤ clipped c T (2 * L) :=
  min_le_min_right _ (time_mono (first_pos hL) (growth hL hb)).le

omit [NeZero L] in
theorem clipped_gap {c T t : ℝ} (hc : 0 < c) (hL : 0 < L) (hb : A base L ≤ 1 / 80)
    (hs : sample L t) (hu : t < T) (hr : step t * slope L t ≤ δ + c) :
    duration c ≤ clipped c T (2 * L) - clipped c T L := by
  have hf := ((ascent hL hb).1.trans_lt hs.1.1).trans hu
  have hd : duration c ≤ clipped c T (2 * L) - clipped c T L := by
    rw [le_sub_iff_add_le', clipped, clipped]
    apply le_min
    · exact (add_le_add_left (min_le_left _ _) _).trans (clock_cost L hc hL hb hs hr)
    · exact add_le_add_left ((min_le_left _ _).trans (time_mono (first_pos hL) hf).le) _
  exact hd

theorem clipped_cost {c T t : ℝ} (hc : 0 < c) (hb : A base L ≤ 1 / 80) (ht : base ≤ t)
    (hs : sample L t)
    (hT : T ≤ t → ∀ x : ℝ, t - x < 3 / 8 → step t * c ≤ damping L x * δ)
    (hquiet : ¬ burst L c t) :
    step t * slope L t - δ ≤
      c / duration c * (clipped c T (2 * L) - clipped c T L) := by
  have hL := NeZero.pos L
  have hp := duration_pos hc
  have hm := div_pos hc hp
  rcases le_or_gt (step t * slope L t) δ with he|he
  · exact (sub_nonpos.mpr he).trans
      (mul_nonneg hm.le (sub_nonneg.mpr (clipped_mono L c T hL hb)))
  obtain ⟨hu,hr⟩ := quiet L hc ht hs.2.1.2 hT hquiet he
  have hd := clipped_gap L hc hL hb hs hu hr
  have hx := mul_le_mul_of_nonneg_left hd hm.le
  rw [div_mul_cancel₀ _ hp.ne'] at hx
  linarith only [hx,hr]

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

variable (N : ℕ) [NeZero N] (z u : ℕ → ℝ)

def increment (k : ℕ) := step (z k) * readout N k (z k) - due (minimumTime N u k)

def errorAt (k : ℕ) := |step (z k) * slope (dyadicConfBase N k) (z k) -
  due (minimumTime N u k) - increment N z u k|

def payment (c T : ℝ) (k : ℕ) := c / duration c *
  (clipped c T (dyadicConfBase N (k+1)) - clipped c T (dyadicConfBase N k))

omit [NeZero N] in
theorem payment_sum {c T : ℝ} (hc : 0 < c) (hT : base ≤ T) (hN : 0 < N) (n : ℕ) :
    ∑ k ∈ range n, payment N c T k ≤
      c / duration c * (lowerClock T + duration c - lowerClock base) := by
  unfold payment
  rw [← mul_sum, sum_range_sub (fun k ↦ clipped c T (dyadicConfBase N k))]
  apply mul_le_mul_of_nonneg_left _ (div_pos hc (duration_pos hc)).le
  have hb : 0 < base := by norm_num
  refine sub_le_sub (min_le_right _ _) (le_min ?_ ?_)
  · rcases (show base ≤ first (dyadicConfBase N 0) from
      (least (dyadicConfBase_pos hN 0)).1.1).eq_or_lt with h|h
    · exact le_of_eq (congrArg lowerClock h)
    exact (time_mono hb h).le
  · apply le_add_of_le_of_nonneg _ (duration_pos hc).le
    rcases hT.eq_or_lt with h|h
    · exact le_of_eq (congrArg lowerClock h)
    exact (time_mono hb h).le

/-- Arbitrary subsets of the actual crossing indices are allowed. The bound
controls the sum of the positive parts and is uniform in the sample choices. -/
theorem uniform_subcritical {c : ℝ} (hc : 0 < c) (hcut : c * speed < 24 * δ) :
    ∃ B : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v →
      ∀ (n : ℕ) (I : Finset ℕ), I ⊆ range n →
      (∀ k ∈ I, ¬ burst (dyadicConfBase N k) c (y k)) →
      ∑ k ∈ I, max (increment N y v k) 0 ≤ B := by
  obtain ⟨T,hT,hlate⟩ := late hcut
  obtain ⟨D,_,hd⟩ := uniform_moment_tail N
  refine ⟨c / duration c * (lowerClock T + duration c - lowerClock base) + D,?_⟩
  intro y v hb hs hu n I hi hi'
  have hn := NeZero.pos N
  have hm (k : ℕ) : 0 ≤ payment N c T k + errorAt N y v k := by
    refine add_nonneg ?_ (abs_nonneg _)
    rw [payment, successor]
    exact mul_nonneg (div_pos hc (duration_pos hc)).le (sub_nonneg.mpr
      (clipped_mono _ c T (dyadicConfBase_pos hn k) (dyadic_start hb k)))
  have he (k : ℕ) (hk : k ∈ I) :
      max (increment N y v k) 0 ≤ payment N c T k + errorAt N y v k := by
    refine max_le ?_ (hm k)
    have hp := clipped_cost (dyadicConfBase N k) hc (dyadic_start hb k)
      (sample_floor N y hb hs k) (hs k) (fun h x hx ↦ hlate _ h x hx _) (hi' k hk)
    have hr := (abs_le.mp (le_refl (errorAt N y v k))).1
    have hq := div_nonneg (minimum_pos N v hu k).le factor_pos.le
    rw [payment, successor]
    rw [due] at hr
    linarith only [hp,hr,hq]
  refine (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg hi
    (fun k _ _ ↦ hm k)).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add (payment_sum N hc hT hn n) (hd y v (sample_floor N y hb hs) n)

open Aperanton.Psychrotes (carrier_defect_continuous)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (drift time_identity one_multiplier via_collars)
open SwapDefectSpine

local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

/-- The event is defined by the spread and distinct pairs alone. -/
def large (t : ℝ) : Prop :=
  ∃ x ∈ Ioo (0 : ℝ) t, t - x < 3 / 8 ∧ 1 < forcing L x

theorem slow {t : ℝ} (ht : 1 ≤ t) (ha : A t (2 * L) < 1 / 80)
    (hd : ∀ x ∈ Ioo (t - 3 / 8) t, 23 ≤ damping L x)
    (h : ¬ large L t) : slope L t ≤ 1 / 23 := by
  have hL : 0 < 2 * L := Nat.mul_pos (by decide) (NeZero.pos _)
  have hu : 0 < t - 3 / 8 := by linarith only [ht]
  have hv : t - 3 / 8 < t := by linarith
  obtain ⟨b,hb,hb'⟩ := exists_hasDerivAt_eq_slope (fun u ↦ A u (2 * L)) (slope L)
    hv (carrier_defect_continuous su2GaugeCarrier _).continuousOn
    (fun _ hx ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hu.trans hx.1) hL)
  have hl : 0 ≤ A (t - 3 / 8) (2 * L) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have hs : slope L b ≤ 1 / 23 := by
    rw [hb']
    exact (div_le_iff₀ (sub_pos.mpr hv)).mpr (by linarith only [ha,hl])
  have hc : Continuous (slope L) :=
    continuous_defectSlope su2GaugeCarrier.continuous_wilsonPlaq _
  obtain ⟨a,⟨⟨hba,hat⟩,ha'⟩,hma⟩ :=
    (isCompact_Icc.inter_right (isClosed_le hc (continuous_const (y := (1 / 23 : ℝ)))))
      |>.exists_isGreatest (show (Icc b t ∩ {x | slope L x ≤ 1 / 23}).Nonempty from
        ⟨b,⟨le_rfl,hb.2.le⟩,hs⟩)
  change slope L a ≤ 1 / 23 at ha'
  by_contra! hh
  have hlt := hat.lt_of_ne fun he ↦ hh.not_ge (he ▸ ha')
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (slope L) (curvature L) hlt
    hc.continuousOn
    (fun u _ ↦ hasDerivAt_defectSlope su2GaugeCarrier.continuous_wilsonPlaq u _)
  have hx₀ := (hb.1.trans_le hba).trans hx.1
  have hp := hu.trans hx₀
  have hxq : 1 / 23 < slope L x := lt_of_not_ge fun hq ↦
    hx.1.not_ge (hma ⟨⟨hba.trans hx.1.le,hx.2.le⟩,hq⟩)
  have hcur : 0 < curvature L x :=
    hx'.symm ▸ div_pos (sub_pos.mpr (ha'.trans_lt hh)) (sub_pos.mpr hlt)
  refine h ⟨x,⟨hp,hx.2⟩,by linarith only [hx₀],?_⟩
  rw [← signed_equation L hp]
  linarith only [hcur, mul_le_mul_of_nonneg_right (hd x ⟨hx₀,hx.2⟩)
    (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 23) hxq.le),hxq]

theorem late_step {t : ℝ} (ht : 3 ≤ t) : step t ≤ 27 / 200 := by
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hs : speed ≤ 13 / 100 := by
    unfold speed
    have hp := Aperanton.ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  have hr : logWeight ≤ 8 / 100 := by unfold logWeight; linarith only [hu]
  have he : speed * logWeight / t ≤ 1 / 200 := by
    apply (div_le_iff₀ (by linarith only [ht] : 0 < t)).mpr
    linarith only [ht,mul_le_mul hs hr coefficients.1.le (by norm_num)]
  unfold step
  rw [target_eq]
  linarith only [hs,he]

/-- Elapsed two-loop time with an additional bounded correction for early crossings. -/
def elapsed (T : ℝ) (M : ℕ) :=
  lowerClock (first M) + (10 * speed / 9) / duration 1 * clipped 1 T M

omit [NeZero L] in
theorem elapsed_mono (T : ℝ) (hL : 0 < L) (hb : A base L ≤ 1 / 80) :
    elapsed T L ≤ elapsed T (2 * L) :=
  add_le_add (time_mono (first_pos hL) (growth hL hb)).le
    (mul_le_mul_of_nonneg_left (clipped_mono L 1 T hL hb)
      (div_nonneg (by have := coefficients.2; positivity) (duration_pos one_pos).le))

theorem advance {t T : ℝ} (hT : 3 ≤ T) (hd : ∀ x : ℝ, T - 1 ≤ x → 23 ≤ damping L x)
    (hb : A base L ≤ 1 / 80) (ht : base ≤ t) (hs : sample L t) (h : ¬ large L t) :
    10 * speed / 9 ≤ elapsed T (2 * L) - elapsed T L := by
  have hL := NeZero.pos L
  have hδ := sub_pos.mpr cap_lt
  have hp := coefficients.2
  have hc := time_mono (first_pos hL) (growth hL hb)
  have hdur := duration_pos (show (0 : ℝ) < 1 by norm_num)
  have hmul : 0 < 10 * speed / 9 / duration 1 := by positivity
  unfold elapsed
  rcases lt_or_ge t T with hu|hu
  · have hr : step t * slope L t ≤ δ + 1 := by
      rcases le_or_gt (step t * slope L t) δ with he|he
      · linarith only [he]
      obtain ⟨x,hx,hx₀,hw,hx'⟩ := excess_point L ht hs.2.1.2 he
      have hf : forcing L x ≤ 1 := le_of_not_gt fun hh ↦ h ⟨x,⟨hx₀,hx.2⟩,hw,hh⟩
      have hm := mul_le_mul_of_nonneg_left hf (step_range ht).1.le
      have hm' := mul_nonneg ((div_nonneg (by norm_num) hx₀.le).trans
        (damping_min L hx₀)) hδ.le
      linarith only [hx',hm,hm',(step_range ht).2]
    have hh := clipped_gap L one_pos hL hb hs hu hr
    have hw := mul_le_mul_of_nonneg_left hh hmul.le
    rw [div_mul_cancel₀ _ hdur.ne'] at hw
    linarith only [hw,hc]
  have hv := slow L (by linarith only [hT,hu] : 1 ≤ t) hs.2.1.2
    (fun x hx ↦ hd x (by linarith only [hu,hx.1])) h
  have hr : tangent L t ≤ 9 / 10 * δ := by
    change step t * slope L t ≤ _
    have hw := mul_le_mul_of_nonneg_left hv (step_range ht).1.le
    unfold cap
    linarith only [hw,late_step (hT.trans hu)]
  rw [tangent_eq] at hr
  have hx : 10 * speed / 9 ≤ lowerClock (first (2 * L)) - lowerClock (lastCap L) := by
    rw [hs.2.2.2]
    apply (le_div_iff₀ hs.2.2.1).mpr
    linarith only [hr]
  have hcr := credit_nonneg hL hb
  unfold credit at hcr
  linarith only [hx,hcr,mul_le_mul_of_nonneg_left (clipped_mono L 1 T hL hb) hmul.le]

open Classical in
def exceptional (n : ℕ) : Finset ℕ :=
  (range n).filter fun k ↦ large (dyadicConfBase N k) (z k)

theorem one_cut : 1 * speed < 24 * δ := by
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hp := Aperanton.ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
  unfold speed cap
  linarith only [hu,hp,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]

/-- Uniform upper bound after keeping the signed increments on the exceptional indices. -/
theorem polynomial_bound :
    ∃ B : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v → ∀ n,
      polynomialPart N y v n ≤ B + ∑ k ∈ exceptional N y n, increment N y v k := by
  classical
  obtain ⟨B,hB⟩ := uniform_subcritical N one_pos one_cut
  refine ⟨B,?_⟩
  intro y v hb hs hu n
  let p (k : ℕ) := large (dyadicConfBase N k) (y k)
  have he := hB y v hb hs hu n ((range n).filter (fun k ↦ ¬ p k))
    (filter_subset _ _) (by
      intro k hk
      obtain ⟨_,hn⟩ := mem_filter.mp hk
      rintro ⟨x,hx,hw,hf⟩
      have ht := sample_floor N y hb hs k
      have ha := (locate (dyadicConfBase_pos (NeZero.pos N) k) ht
        (le_refl (0 : ℝ))).1.1
      exact hn ⟨x,⟨ha.trans_lt hx.1,hx.2⟩,hw,hf⟩)
  change ∑ k ∈ range n, increment N y v k ≤ B + ∑ k ∈ (range n).filter p, increment N y v k
  rw [← sum_filter_add_sum_filter_not (range n) p (increment N y v)]
  exact (add_comm _ _).le.trans (add_le_add_left
    ((sum_le_sum fun k _ ↦ le_max_left (increment N y v k) 0).trans he) _)

/-- Even arbitrarily large responses count at most once on a doubling. -/
theorem elapsed_count {T : ℝ} (hT : 3 ≤ T)
    (hd : ∀ x : ℝ, T - 1 ≤ x → ∀ M : ℕ, ∀ [NeZero M], 23 ≤ damping M x)
    (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    (n - ((exceptional N z n).card : ℝ)) * (10 * speed / 9) ≤
      elapsed T (dyadicConfBase N n) - elapsed T (dyadicConfBase N 0) := by
  classical
  let p (k : ℕ) := large (dyadicConfBase N k) (z k)
  rw [← sum_range_sub (fun k ↦ elapsed T (dyadicConfBase N k)), sub_mul]
  change (n : ℝ) * _ - (↑((range n).filter p).card : ℝ) * _ ≤ _
  have hr : (n : ℝ) * (10 * speed / 9) = ∑ _k ∈ range n, 10 * speed / 9 := by
    simp
  have he : (↑((range n).filter p).card : ℝ) * (10 * speed / 9) =
      ∑ _k ∈ (range n).filter p, 10 * speed / 9 := by simp
  rw [hr,he,sum_filter,← sum_sub_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  rw [successor]
  by_cases h : p k
  · rw [ite_eq_left h, sub_self]
    exact sub_nonneg.mpr (elapsed_mono _ T (dyadicConfBase_pos (NeZero.pos N) k)
      (dyadic_start hb k))
  rw [ite_eq_right h, sub_zero]
  exact advance _ hT (fun x hx ↦ hd x hx _) (dyadic_start hb k)
    (sample_floor N z hb hs k) (hs k) h

/-- A uniform upper bound for the true loss of two-loop clock time in terms of
the number of exceptional indices, with no factor for the size of a peak. -/
theorem count_bound :
    ∃ B : ℝ, ∀ y, A base N ≤ 1 / 80 → samples N y → ∀ n,
      drift N y n ≤ B + speed / 9 * (10 * ((exceptional N y n).card : ℝ) - n) := by
  obtain ⟨U,_,hu⟩ := damping_floor (show (0 : ℝ) < 1 by norm_num)
  let T := max 3 (U + 1)
  have hd (x : ℝ) (hx : T - 1 ≤ x) (M : ℕ) [NeZero M] : 23 ≤ damping M x := by
    have h : U + 1 ≤ T := le_max_right _ _
    have hv := hu x (by linarith only [hx,h]) M
    linarith only [hv]
  let r := 10 * speed / 9 / duration 1
  have hp := coefficients.2
  have hr : 0 < r := div_pos (by positivity) (duration_pos one_pos)
  refine ⟨lowerClock (first N) + r * (lowerClock T + duration 1) -
    elapsed T (dyadicConfBase N 0),?_⟩
  intro y hb hs n
  have he := elapsed_count N y (show 3 ≤ T from le_max_left _ _) hd hb hs n
  have hc : clipped 1 T (dyadicConfBase N n) ≤ lowerClock T + duration 1 := min_le_right _ _
  have hx := mul_le_mul_of_nonneg_left hc hr.le
  rw [elapsed] at he
  rw [time_identity hs]
  unfold r at *
  linarith only [he,hx]

theorem wall_of_count (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {D : ℝ} (hc : ∀ n : ℕ, 10 * ((exceptional N z n).card : ℝ) ≤ n + D) :
    Goal₁ := by
  obtain ⟨B,hB⟩ := count_bound N
  apply via_collars
  refine one_multiplier (NeZero.pos N) hb hs (B := B + speed / 9 * D) (fun n ↦ ?_)
  refine (hB z hb hs n).trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_left (by linarith only [hc n])
    (div_nonneg coefficients.2.le (by norm_num))

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (balance excess_eq excess refund can_sample)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (minimum_le can_pair)

def exceptionalSum (n : ℕ) := ∑ k ∈ exceptional N z n, increment N z u k

theorem loss_bound :
    ∃ K : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v → ∀ n,
      drift N y n ≤ factor * (K + exceptionalSum N y v n) := by
  obtain ⟨B,hB⟩ := polynomial_bound N
  obtain ⟨D,_,hd⟩ := uniform_moment_tail N
  refine ⟨D + B,?_⟩
  intro y v hb hs hu n
  have h (k : ℕ) :
      factor * (tangent (dyadicConfBase N k) (y k) - δ) -
        refund (dyadicConfBase N k) (y k) ≤
      factor * (increment N y v k + errorAt N y v k) := by
    have hf : minimumTime N v k ≤ refund (dyadicConfBase N k) (y k) := by
      exact (minimum_le N v hu k).trans (le_add_of_nonneg_left
        (div_nonneg (sq_nonneg _) (mul_pos (sub_pos.mpr cap_lt) (hs k).2.2.1).le))
    have he : tangent (dyadicConfBase N k) (y k) - due (minimumTime N v k) -
        increment N y v k ≤ errorAt N y v k := le_abs_self _
    have hm := mul_le_mul_of_nonneg_left he factor_pos.le
    rw [due] at hm
    have hx := mul_div_cancel₀ (minimumTime N v k) factor_pos.ne'
    linarith only [hf,hm,hx]
  have hm := sum_le_sum (s := range n) (fun k _ ↦ h k)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at hm
  have he : factor * excess N y n =
      drift N y n + ∑ k ∈ range n, refund (dyadicConfBase N k) (y k) :=
    (excess_eq N y n).symm.trans (balance hs n)
  unfold excess at he
  rw [he,add_sub_cancel_right] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ factor_pos.le)
  change polynomialPart N y v n + ∑ k ∈ range n, errorAt N y v k ≤ _
  have hh : ∑ k ∈ range n, errorAt N y v k ≤ D := hd y v (sample_floor N y hb hs) n
  unfold exceptionalSum
  linarith only [hh,hB y v hb hs hu n]

/-- The two bounds may alternate from prefix to prefix. -/
theorem wall_of_either (hb : A base N ≤ 1 / 80) (hs : samples N z) (hu : paired N u)
    {D : ℝ} (h : ∀ n : ℕ, 10 * ((exceptional N z n).card : ℝ) ≤ n + D ∨
      exceptionalSum N z u n ≤ D) : Goal₁ := by
  obtain ⟨B,hB⟩ := count_bound N
  obtain ⟨K,hK⟩ := loss_bound N
  apply via_collars
  refine one_multiplier (NeZero.pos N) hb hs
    (B := max (B + speed / 9 * D) (factor * (K + D))) (fun n ↦ ?_)
  rcases h n with hc|he
  · refine le_max_of_le_left ((hB z hb hs n).trans (add_le_add_right ?_ _))
    exact mul_le_mul_of_nonneg_left (by linarith only [hc])
      (div_nonneg coefficients.2.le (by norm_num))
  exact le_max_of_le_right ((hK z u hb hs hu n).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) factor_pos.le))

/-- On the Wilson crossings themselves, failure forces simultaneous large
count surplus and large signed polynomial sum on the very same prefixes. -/
theorem obstruction :
    ∀ᶠ M : ℕ in Filter.atTop, ∃ _hm : NeZero M, (∃ y, samples M y) ∧ (∃ v, paired M v) ∧
      ∃ B : ℝ, ∀ y v, samples M y → paired M v →
        (∀ n, polynomialPart M y v n ≤ B + exceptionalSum M y v n) ∧
        (¬ Goal₁ → ∀ D : ℝ, ∃ n : ℕ,
          n + D < 10 * ((exceptional M y n).card : ℝ) ∧ D < exceptionalSum M y v n) := by
  filter_upwards [starting_sides] with M hm
  let _ : NeZero M := ⟨hm.1.ne'⟩
  obtain ⟨B,hB⟩ := polynomial_bound M
  refine ⟨inferInstance, can_sample hm.1 hm.2, can_pair M hm.2, B, fun y v hs hu ↦
    ⟨hB y v hm.2 hs hu,fun hn D ↦ ?_⟩⟩
  by_contra! h
  apply hn
  apply wall_of_either M y v hm.2 hs hu (D := D)
  exact fun n ↦ or_iff_not_imp_left.mpr fun hh ↦ h n (lt_of_not_ge hh)

end Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
