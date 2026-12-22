import Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
import Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D

/-!
# Signed area on exceptional intervals of the Wilson crossings

The six face estimates give d(t) ≥ 24 - 33/t on every relevant even box.
Integrate the signed equation on the final interval above slope 10/239.
The integral keeps cancellation in the source. Take its positive part only
after the integration. Every nonzero charge belongs to the exceptional
set of the diagonal cancellation theorem.

On any collection of exceptional indices with area at most 11/1195, the
sum of the positive polynomial increments is bounded uniformly in the
prefix. Any larger area needs forcing above 61/50 inside the final
interval. A separate estimate for the two-loop clock caps the charge
on a single scale at 1/125. It gives the cold route under a bound of
3n/2500 plus a constant for the total capped charge. The uncapped
bound of 3n/25000 plus a constant suffices to exclude the simultaneous
divergence in the preceding root. Both estimates on total charges
are hypotheses in the corresponding implications.
-/

noncomputable section
set_option autoImplicit false

namespace Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D

open Finset hiding Icc Ioo Ioc
open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D (mass)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D
  (sum_faces face_mass_cont faces_mean)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.Klitys (plaqSum continuous_defectSlope hasDerivAt_swapDefect4D
  hasDerivAt_ymExpect4D_plaqSum)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope curvature)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (continuous_shift signed_variance derivative step step_range)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (density energy size size_pos damping forcing signed_equation damping_min large)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (sample samples cap cap_lt tangent tangent_eq coefficients dyadic_start successor)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight target_eq)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "q" => ((10 : ℝ) / 239)

theorem density_lower {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (he : EvenPeriods N)
    {t : ℝ} (ht : 0 < t) : 12 - 18 / t ≤ density N t := by
  let f (p : Plane) (U : Link4D N → G) := mass (face U p.val.1 p.val.2)
  let V := (Fintype.card (Site4D N) : ℝ)
  have hc := continuous_charPlaq G su2FundRep
  have h := Peristrophe.ymExpect4D_sum hc t univ f (fun p _ ↦ face_mass_cont _ _)
  have hs (U : Link4D N → G) : ∑ p, f p U = 12 * V - plaqSum χ U := sum_faces U
  simp_rw [hs] at h
  have hv : Continuous (fun _ : Link4D N → G ↦ 12 * V) := continuous_const
  rw [ymExpect4D_sub G hc t N hv (Klitys.continuous_plaqSum hc), ymExpect4D_const G hc] at h
  have hb : t * (12 * V - energy N t) ≤ 18 * V := by
    unfold energy
    rw [h, mul_sum]
    refine (sum_le_sum (fun p _ ↦ faces_mean he ht p.val.1 p.val.2)).trans_eq ?_
    rw [sum_planes]
    unfold V
    ring
  have heq : V = size N := by unfold V size; rw [card_site4D]
  rw [heq] at hb
  apply (le_div_iff₀ (size_pos N)).mpr
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ ht.ne']
  linarith only [hb]

variable (L : ℕ) [NeZero L]

theorem damping_explicit (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t) :
    24 - 33 / t ≤ damping L t := by
  have hh : EvenPeriods (boxHalf4D (2 * L)) := by
    intro i
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf : EvenPeriods (boxFull4D (2 * L)) := by
    intro i
    fin_cases i <;> simp [boxFull4D] <;> omega
  unfold damping
  simp only [div_eq_mul_inv]
  have h := density_lower hh ht
  have h' := density_lower hf ht
  simp only [div_eq_mul_inv] at h h'
  linarith only [h,h']

theorem late_damping (hL : 2 ≤ L) {t : ℝ} (ht : 330 ≤ t) : 239 / 10 ≤ damping L t := by
  have hp : 0 < t := by linarith
  have hx : 33 / t ≤ 1 / 10 := (div_le_iff₀ hp).mpr (by linarith)
  linarith only [hx,damping_explicit L hL hp]

omit [NeZero L] in
theorem slope_cont : Continuous (slope L) :=
  continuous_defectSlope su2GaugeCarrier.continuous_wilsonPlaq _

theorem forcing_cont {x : ℝ} (hx : 0 < x) : ContinuousAt (forcing L) x := by
  have hd (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : ContinuousAt (density N) x :=
    (hasDerivAt_ymExpect4D_plaqSum (continuous_charPlaq G su2FundRep) x N).continuousAt.div_const _
  have hv : ContinuousAt (damping L) x :=
    (((continuousAt_const.div continuousAt_id hx.ne').add (hd _)).add (hd _))
  refine ((continuous_shift L).continuousAt.add (hv.mul (slope_cont L).continuousAt)) |>.congr ?_
  filter_upwards [lt_mem_nhds hx] with u hu
  exact (congrArg (· + damping L u * slope L u) (signed_variance L u)).trans
    (signed_equation L hu)

def lastLow (t : ℝ) := sSup (Icc (0 : ℝ) t ∩ {x | slope L x ≤ q})

theorem terminal {t : ℝ} (ht : 0 < t) :
    lastLow L t ∈ Ioc (0 : ℝ) t ∧ slope L (lastLow L t) ≤ q ∧
    (∀ x ∈ Ioc (lastLow L t) t, q < slope L x) ∧
    (q < slope L t → slope L (lastLow L t) = q) := by
  have hc := slope_cont L
  have hz : slope L 0 = 0 :=
    WiderColdInterval.slope_zero su2GaugeCarrier (Nat.mul_pos (by decide) (NeZero.pos L))
  let S := Icc (0 : ℝ) t ∩ {x | slope L x ≤ q}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hw : ∃ w ∈ S, 0 < w := by
    rcases le_or_gt (slope L t) q with h|h
    · exact ⟨t,⟨⟨ht.le,le_rfl⟩,h⟩,ht⟩
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc ht.le hc.continuousOn
      (show q ∈ Icc (slope L 0) (slope L t) from ⟨by rw [hz]; norm_num,h.le⟩)
    refine ⟨w,⟨hw,he.le⟩,hw.1.lt_of_ne ?_⟩
    intro hx
    rw [← hx,hz] at he
    norm_num at he
  obtain ⟨w,hwS,hw'⟩ := hw
  have hg : IsGreatest S (lastLow L t) :=
    ⟨hk.isClosed.csSup_mem ⟨w,hwS⟩ hk.bddAbove,fun _ h ↦ le_csSup hk.bddAbove h⟩
  obtain ⟨⟨h0,h1⟩,h2⟩ := hg.1
  refine ⟨⟨lt_of_lt_of_le hw' (hg.2 hwS),h1⟩, h2,fun x hx ↦ ?_,fun hy ↦ ?_⟩
  · exact lt_of_not_ge fun h ↦ hx.1.not_ge (hg.2 ⟨⟨h0.trans hx.1.le,hx.2⟩,h⟩)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h1 hc.continuousOn
    (show q ∈ Icc _ _ from ⟨h2,hy.le⟩)
  rw [le_antisymm hx.1 (hg.2 ⟨⟨h0.trans hx.1,hx.2⟩,he.le⟩),he]

theorem short {t : ℝ} (ht : 0 < t) (ha : A t (2 * L) < 1 / 80) :
    t - lastLow L t < 239 / 800 := by
  obtain ⟨⟨ha0,hat⟩,_,hs,_⟩ := terminal L ht
  rcases hat.eq_or_lt with he|he
  · rw [he]; norm_num
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (fun u ↦ A u (2 * L)) (slope L) he
    (Psychrotes.carrier_defect_continuous su2GaugeCarrier _).continuousOn
    (fun _ hy ↦ hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (ha0.trans hy.1) (Nat.mul_pos (by decide) (NeZero.pos L)))
  have hp := hs x ⟨hx.1,hx.2.le⟩
  rw [h] at hp
  have hn : 0 ≤ A (lastLow L t) (2 * L) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  linarith only [(lt_div_iff₀ (sub_pos.mpr he)).mp hp,hn,ha]

def weight (t x : ℝ) := Real.exp (239 / 10 * (x - t))

def source (t x : ℝ) := weight t x * (forcing L x - 1)

def area (t : ℝ) := ∫ x in lastLow L t..t, source L t x

theorem source_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (source L t) volume (lastLow L t) t := by
  have hw : Continuous (weight t) :=
    by unfold weight; fun_prop
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (terminal L ht).1.2]
  intro x hx
  exact (hw.continuousAt.mul ((forcing_cont L ((terminal L ht).1.1.trans_le hx.1)).sub
    continuousAt_const)).continuousWithinAt

theorem area_nonpositive {t : ℝ} (ht : 0 < t) (ha : A t (2 * L) < 1 / 80)
    (hn : ¬ large L t) : area L t ≤ 0 := by
  have hl := (terminal L ht).1
  have h (x : ℝ) (hx : x ∈ Ioo (lastLow L t) t) : source L t x ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    apply sub_nonpos.mpr
    exact le_of_not_gt fun h' ↦ hn ⟨x,⟨hl.1.trans hx.1,hx.2⟩,
      by linarith only [short L ht ha,hx.1],h'⟩
  simpa [area] using intervalIntegral.integral_mono_on_of_le_Ioo hl.2
    (source_integrable L ht) (intervalIntegrable_const (c := (0 : ℝ))) h

def primitive (t c x : ℝ) :=
  weight t x * (slope L x - q) - c * A x (2 * L)

def integrand (t c x : ℝ) :=
  weight t x * (curvature L x + 239 / 10 * slope L x - 1) - c * slope L x

theorem primitive_deriv (t c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive L t c) (integrand L t c x) x := by
  have hw : HasDerivAt (weight t) (weight t x * (239 / 10)) x := by
    unfold weight
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const t).const_mul (239 / 10)).exp
  have hs := derivative L x
  rw [signed_variance] at hs
  have ha : HasDerivAt (fun u ↦ A u (2 * L)) (slope L x) x :=
    hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq hx
      (Nat.mul_pos (by decide) (NeZero.pos L))
  refine ((hw.mul (hs.sub_const q)).sub (ha.const_mul c)).congr_deriv ?_
  unfold integrand
  ring

theorem area_bound {t c : ℝ} (ht : 0 < t) (ha : A t (2 * L) < 1 / 80)
    (hc : 0 ≤ c) (hd : ∀ x ∈ Ioo (lastLow L t) t, 239 / 10 ≤ damping L x + c) :
    slope L t ≤ q + max (area L t) 0 + c / 80 := by
  obtain ⟨⟨hl,hu⟩,_,hs,he⟩ := terminal L ht
  rcases le_or_gt (slope L t) q with h|h
  · linarith only [h,le_max_right (area L t) 0,hc]
  have hw : Continuous (weight t) := by unfold weight; fun_prop
  have hk : Continuous (curvature L) := by
    rw [← funext (signed_variance L)]
    exact continuous_shift L
  have hi : Continuous (integrand L t c) :=
    (hw.mul ((hk.add (continuous_const.mul (slope_cont L))).sub
      continuous_const)).sub (continuous_const.mul (slope_cont L))
  have hm (x : ℝ) (hx : x ∈ Ioo (lastLow L t) t) : integrand L t c x ≤ source L t x := by
    have hp := hl.trans hx.1
    have hx₀ : 0 ≤ slope L x := (by norm_num : 0 ≤ q).trans (hs x ⟨hx.1,hx.2.le⟩).le
    have h₁ : weight t x ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hx.2.le))
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hd x hx) hx₀) (show 0 ≤ weight t x from (Real.exp_pos _).le)
    rw [integrand, source, ← signed_equation L hp]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hc hx₀)]
  have hv := intervalIntegral.integral_mono_on_of_le_Ioo hu (hi.intervalIntegrable _ _)
    (source_integrable L ht) hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive L t c)
    (fun x hx ↦ primitive_deriv L t c (hl.trans_le (by rw [uIcc_of_le hu] at hx; exact hx.1)))
    (hi.intervalIntegrable _ _)] at hv
  change _ ≤ area L t at hv
  simp only [primitive, he h, sub_self, mul_zero, weight, Real.exp_zero, one_mul] at hv
  have hp : 0 ≤ A (lastLow L t) (2 * L) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  linarith only [hv, le_max_left (area L t) 0, mul_nonneg hc hp,
    mul_le_mul_of_nonneg_left ha.le hc]

open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.CancellationOfTheDiagonalAndDampingOfTheSignedWilsonMoments4D
  (duration duration_pos clipped clipped_mono clipped_gap payment payment_sum
   errorAt increment exceptional exceptionalSum)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)

local notation "ε" => ((3 : ℝ) / 2500)
local notation "limit" => ((1 : ℝ) / 125)

theorem late_step {t : ℝ} (ht : 331 ≤ t) : step t ≤ 1301 / 10000 := by
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hs : speed ≤ 13 / 100 := by
    unfold speed
    have hp := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  have hr : logWeight ≤ 8 / 100 := by unfold logWeight; linarith only [hu]
  have he : speed * logWeight / t ≤ 1 / 10000 := by
    apply (div_le_iff₀ (by linarith only [ht] : 0 < t)).mpr
    linarith only [ht,mul_le_mul hs hr coefficients.1.le (by norm_num)]
  unfold step
  rw [target_eq]
  linarith only [hs,he]

/-- A positive part outside the integral preserves cancellation throughout
the interval. The early factor two pays for the weaker damping there. -/
def charge (t : ℝ) :=
  (if t < 331 then 2 else 1) * step t * max (area L t) 0

theorem charge_nonneg {t : ℝ} (ht : base ≤ t) : 0 ≤ charge L t := by
  have hp := (step_range ht).1
  unfold charge
  split <;> positivity

theorem charge_support {t : ℝ} (ht : base ≤ t) (ha : A t (2 * L) < 1 / 80)
    (hn : ¬ large L t) : charge L t = 0 := by
  rw [charge, max_eq_right (area_nonpositive L (by linarith only [ht]) ha hn), mul_zero]

theorem late_saving (hL : 2 ≤ L) {t : ℝ} (ht : 331 ≤ t) (ha : A t (2 * L) < 1 / 80) :
    tangent L t - δ + ε ≤ charge L t := by
  have hp : 0 < t := by linarith
  have hd (x : ℝ) (hx : x ∈ Ioo (lastLow L t) t) : 239 / 10 ≤ damping L x + 0 := by
    rw [add_zero]
    exact late_damping L hL (by linarith only [ht,short L hp ha,hx.1])
  have hs := area_bound L hp ha le_rfl hd
  have hh := mul_le_mul_of_nonneg_left hs (step_range (by linarith only [ht] : base ≤ t)).1.le
  change step t * slope L t - δ + ε ≤ _
  rw [charge, ite_eq_right ht.not_gt]
  unfold cap
  linarith only [hh,late_step ht]

theorem early_saving {t : ℝ} (ht : base ≤ t) (he : t < 331) (ha : A t (2 * L) < 1 / 80) :
    tangent L t - δ + ε ≤ charge L t ∨ tangent L t ≤ δ + 1 := by
  have hp : 0 < t := by linarith
  have hd (x : ℝ) (hx : x ∈ Ioo (lastLow L t) t) :
      239 / 10 ≤ damping L x + 239 / 10 := by
    have hx' := (terminal L hp).1.1.trans hx.1
    exact le_add_of_nonneg_left
      ((div_nonneg (by norm_num) hx'.le).trans (damping_min L hx'))
  have hs := area_bound L hp ha (by norm_num) hd
  have hh := mul_le_mul_of_nonneg_left hs (step_range ht).1.le
  change step t * slope L t - δ + ε ≤ _ ∨ step t * slope L t ≤ δ + 1
  rw [charge, ite_eq_left he]
  unfold cap
  exact or_iff_not_imp_right.mpr fun h ↦ by linarith only [hh,h,(step_range ht).2]

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

variable (N : ℕ) [NeZero N] (z u : ℕ → ℝ)

def bill (k : ℕ) := charge (dyadicConfBase N k) (z k)

omit [NeZero N] in
theorem payment_nn (hN : 0 < N) (hb : A base N ≤ 1 / 80) (k : ℕ) :
    0 ≤ payment N 1 331 k := by
  rw [payment, successor]
  exact mul_nonneg (div_pos one_pos (duration_pos one_pos)).le
    (sub_nonneg.mpr (clipped_mono _ 1 331 (dyadicConfBase_pos hN k) (dyadic_start hb k)))

open Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D (sample_floor)

theorem tangent_le (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z) (k : ℕ) :
    tangent (dyadicConfBase N k) (z k) - δ + ε ≤ bill N z k + 2 * payment N 1 331 k := by
  have hL : 2 ≤ dyadicConfBase N k := hN.trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have hp := payment_nn N (NeZero.pos N) hb k
  have hh : tangent (dyadicConfBase N k) (z k) - δ + ε ≤ bill N z k →
      tangent (dyadicConfBase N k) (z k) - δ + ε ≤ bill N z k + 2 * payment N 1 331 k :=
    fun h ↦ by linarith only [h,hp]
  rcases lt_or_ge (z k) 331 with ht|ht
  · have hz := sample_floor N z hb hs k
    rcases early_saving _ hz ht (hs k).2.1.2 with he|he
    · exact hh he
    have hx := clipped_gap _ one_pos (dyadicConfBase_pos (NeZero.pos N) k)
      (dyadic_start hb k) (hs k) ht he
    have hw := mul_le_mul_of_nonneg_left hx (div_pos one_pos (duration_pos one_pos)).le
    rw [div_mul_cancel₀ _ (duration_pos one_pos).ne'] at hw
    have hc : 0 ≤ bill N z k := charge_nonneg _ hz
    rw [payment, successor]
    linarith only [he,hw,hc]
  exact hh (late_saving _ hL ht (hs k).2.1.2)

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (rate credit_nonneg credit drift one_multiplier via_collars)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (factor factor_pos paired minimumTime minimum_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (lowerClock)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (due)
open Aperanton.UniformCubicDegreeForTheSignedResponseAtAllWilsonCrossings4D (uniform_moment_tail)
open SwapDefectSpine

local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

def earlyBound := 1 / duration 1 * (lowerClock 331 + duration 1 - lowerClock base)

def total (n : ℕ) := ∑ k ∈ range n, bill N z k

def capped (n : ℕ) := ∑ k ∈ range n, min limit (bill N z k)

theorem support (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ)
    {k : ℕ} (hk : k ∈ range n) (hn : k ∉ exceptional N z n) : bill N z k = 0 := by
  classical
  apply charge_support _ (sample_floor N z hb hs k) (hs k).2.1.2
  exact fun h ↦ hn (mem_filter.mpr ⟨hk,h⟩)

theorem capped_count (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    capped N z n ≤ ((exceptional N z n).card : ℝ) * limit := by
  classical
  have he : (∑ k ∈ exceptional N z n, min limit (bill N z k)) = capped N z n := by
    refine sum_subset (filter_subset _ _) fun k hk hn ↦ ?_
    rw [support N z hb hs n hk hn, min_eq_right (by norm_num : 0 ≤ limit)]
  rw [← he]
  refine (sum_le_sum fun k _ ↦ min_le_left limit (bill N z k)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

/-- The signed polynomial sum pays a fixed amount per exceptional index.
The bound also holds on every subset, with the same constant. -/
theorem area_budget (hN : 2 ≤ N) :
    ∃ K : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v →
      ∀ (n : ℕ) (I : Finset ℕ), I ⊆ range n →
        (∑ k ∈ I, increment N y v k) + ε * (I.card : ℝ) ≤
          K + ∑ k ∈ I, bill N y k := by
  obtain ⟨D,_,hd⟩ := uniform_moment_tail N
  refine ⟨D + 2 * earlyBound,?_⟩
  intro y v hb hs hu n I hi
  have h (k : ℕ) : increment N y v k + ε ≤
      bill N y k + 2 * payment N 1 331 k + errorAt N y v k := by
    have he : -(errorAt N y v k) ≤ tangent (dyadicConfBase N k) (y k) -
        due (minimumTime N v k) - increment N y v k :=
      (abs_le.mp (le_refl (errorAt N y v k))).1
    rw [due] at he
    have hq := div_nonneg (minimum_pos N v hu k).le factor_pos.le
    linarith only [he,hq,tangent_le N y hN hb hs k]
  have hh := sum_le_sum (s := I) (fun k _ ↦ h k)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib,
    ← mul_sum] at hh
  have he : ∑ k ∈ I, errorAt N y v k ≤ D :=
    (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ ↦
      show 0 ≤ errorAt N y v i from abs_nonneg _)).trans (hd y v (sample_floor N y hb hs) n)
  have hp : ∑ k ∈ I, payment N 1 331 k ≤ earlyBound :=
    (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ ↦ payment_nn N (NeZero.pos N) hb i)).trans
      (payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n)
  linarith only [hh,he,hp]

theorem exceptional_budget (hN : 2 ≤ N) :
    ∃ K : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v → ∀ n,
      exceptionalSum N y v n + ε * ((exceptional N y n).card : ℝ) ≤ K + total N y n := by
  classical
  obtain ⟨K,hK⟩ := area_budget N hN
  refine ⟨K,?_⟩
  intro y v hb hs hu n
  have he : exceptional N y n ⊆ range n := filter_subset _ _
  refine (hK y v hb hs hu n _ he).trans_eq (congrArg (K + ·) ?_)
  exact sum_subset he (fun k hk hn ↦ support N y hb hs n hk hn)

private theorem quadratic_refund {r : ℝ} (hr : 0 < r) :
    speed - δ / r ≤ factor * (speed * r - δ) := by
  have hp := sub_pos.mpr cap_lt
  unfold factor
  generalize (1 / 80 - cap) = d at hp ⊢
  field_simp
  linarith only [sq_nonneg (speed * r - d)]

/-- The clock loss never exceeds one step, even at an arbitrarily high peak. -/
theorem clock_increment (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (k : ℕ) :
    speed - δ / rate (dyadicConfBase N k) (z k) - credit (dyadicConfBase N k) ≤
      factor * (min limit (bill N z k) - ε + 2 * payment N 1 331 k) := by
  have hr := (hs k).2.2.1
  have hcr := credit_nonneg (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hb k)
  refine (sub_le_self _ hcr).trans ?_
  rcases le_total limit (bill N z k) with h|h
  · rw [min_eq_left h]
    refine (sub_le_self _ (div_nonneg (sub_nonneg.mpr cap_lt.le) hr.le)).trans ?_
    have he : factor * δ = speed := div_mul_cancel₀ _ (sub_pos.mpr cap_lt).ne'
    have hm : δ ≤ limit - ε + 2 * payment N 1 331 k := by
      unfold cap
      linarith only [payment_nn N (NeZero.pos N) hb k]
    exact he.symm.le.trans (mul_le_mul_of_nonneg_left hm factor_pos.le)
  rw [min_eq_right h]
  have h₁ := tangent_le N z hN hb hs k
  rw [tangent_eq] at h₁
  exact (quadratic_refund hr).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h₁]) factor_pos.le)

theorem clock_budget (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (n : ℕ) :
    drift N z n ≤ factor * (capped N z n - ε * n + 2 * earlyBound) := by
  have h := sum_le_sum (s := range n) fun k _ ↦ clock_increment N z hN hb hs k
  change drift N z n ≤ ∑ k ∈ range n,
    factor * (min limit (bill N z k) - ε + 2 * payment N 1 331 k) at h
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum] at h
  have hp : ∑ k ∈ range n, payment N 1 331 k ≤ earlyBound :=
    payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n
  refine h.trans (mul_le_mul_of_nonneg_left ?_ factor_pos.le)
  unfold capped
  linarith only [hp]

theorem wall_of_area (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {D : ℝ} (h : ∀ n, capped N z n ≤ ε * n + D) : Goal₁ := by
  apply via_collars
  apply one_multiplier (NeZero.pos N) hb hs (B := factor * (D + 2 * earlyBound))
  intro n
  exact (clock_budget N z hN hb hs n).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h n]) factor_pos.le)

theorem wall_of_count (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {D : ℝ} (h : ∀ n : ℕ, ((exceptional N z n).card : ℝ) ≤ 3 / 20 * n + D) : Goal₁ := by
  apply wall_of_area N z hN hb hs (D := D / 125)
  intro n
  linarith only [capped_count N z hb hs n,h n]

/-- A sufficient area bound ruling out precisely the simultaneous divergence
from the diagonal cancellation theorem. -/
theorem no_joint_of_area (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80)
    (hs : samples N z) (hu : paired N u) {D : ℝ}
    (h : ∀ n, total N z n ≤ 3 / 25000 * n + D) :
    ¬ (∀ B : ℝ, ∃ n : ℕ, n + B < 10 * ((exceptional N z n).card : ℝ) ∧
      B < exceptionalSum N z u n) := by
  obtain ⟨K,hK⟩ := exceptional_budget N hN
  intro hj
  obtain ⟨n,h₁,h₂⟩ := hj (max (K + D) 0)
  linarith only [h₁,h₂,hK z u hb hs hu n,h n,le_max_left (K+D) 0,le_max_right (K+D) 0]

/-- A signed area strictly above this level is necessary to contribute to
the unbounded part of the polynomial sum. -/
def heavy (t : ℝ) := 11 / 1195 < area L t

theorem strong_peak {t : ℝ} (ht : 0 < t) (h : heavy L t) :
    ∃ x ∈ Ioo (lastLow L t) t, 61 / 50 < forcing L x := by
  by_contra! hx
  have hw : Continuous (weight t) := by unfold weight; fun_prop
  have hi : IntervalIntegrable (fun x ↦ weight t x * (11 / 50)) volume (lastLow L t) t :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have hm (x : ℝ) (hx' : x ∈ Ioo (lastLow L t) t) :
      source L t x ≤ weight t x * (11 / 50) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [hx x hx']
  have hd (x : ℝ) :
      HasDerivAt (fun u ↦ weight t u * (11 / 1195)) (weight t x * (11 / 50)) x := by
    have hw' : HasDerivAt (weight t) (weight t x * (239 / 10)) x := by
      unfold weight
      simpa only [mul_one] using (((hasDerivAt_id' x).sub_const t).const_mul (239 / 10)).exp
    exact (hw'.mul_const _).congr_deriv (by ring)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo (terminal L ht).1.2
    (source_integrable L ht) hi hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hi] at he
  have hp : 0 ≤ weight t (lastLow L t) := (Real.exp_pos _).le
  rw [show weight t t = 1 by simp [weight]] at he
  change area L t ≤ _ at he
  unfold heavy at h
  linarith only [h,he,hp]

theorem heavy_exceptional {t : ℝ} (ht : 0 < t) (ha : A t (2 * L) < 1 / 80)
    (h : heavy L t) : large L t := by
  obtain ⟨x,hx,hf⟩ := strong_peak L ht h
  exact ⟨x,⟨(terminal L ht).1.1.trans hx.1,hx.2⟩,
    by linarith only [short L ht ha,hx.1],by linarith only [hf]⟩

theorem light_saving (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (k : ℕ) (hk : ¬ heavy (dyadicConfBase N k) (z k)) :
    tangent (dyadicConfBase N k) (z k) - δ ≤ 2 * payment N 1 331 k := by
  let M := dyadicConfBase N k
  have ht := sample_floor N z hb hs k
  have hp := payment_nn N (NeZero.pos N) hb k
  have hx : max (area M (z k)) 0 ≤ 11 / 1195 :=
    max_le (le_of_not_gt hk) (by norm_num)
  have hu := tangent_le N z hN hb hs k
  rcases lt_or_ge (z k) 331 with he|he
  · have hh := area_bound M (by linarith only [ht] : 0 < z k) (hs k).2.1.2
      (by norm_num : (0 : ℝ) ≤ 239 / 10) (fun x hx' ↦ by
        have ha := (terminal M (by linarith only [ht] : 0 < z k)).1.1.trans hx'.1
        exact le_add_of_nonneg_left ((div_nonneg (by norm_num) ha.le).trans
          (damping_min M ha)))
    have hy : step (z k) * slope M (z k) ≤ δ + 1 := by
      have h₁ : slope M (z k) ≤ 1 := by linarith only [hh,hx]
      unfold cap
      linarith only [mul_le_mul_of_nonneg_left h₁ (step_range ht).1.le,(step_range ht).2]
    have hw := clipped_gap M one_pos (NeZero.pos M) (dyadic_start hb k) (hs k) he hy
    have hm := mul_le_mul_of_nonneg_left hw (div_pos one_pos (duration_pos one_pos)).le
    rw [div_mul_cancel₀ _ (duration_pos one_pos).ne'] at hm
    change tangent M (z k) ≤ δ + 1 at hy
    rw [payment, successor]
    unfold M at hy hm
    linarith only [hy,hm]
  have hj : bill N z k ≤ ε := by
    rw [bill,charge,ite_eq_right he.not_gt,one_mul]
    exact (mul_le_mul (late_step he) hx (le_max_right _ _) (by norm_num)).trans (by norm_num)
  linarith only [hu,hj]

/-- The positive increments outside the high signed areas are summable,
even when the original exceptional set has positive density. -/
theorem light_bound (hN : 2 ≤ N) :
    ∃ B : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v →
      ∀ (n : ℕ) (I : Finset ℕ), I ⊆ range n →
        (∀ k ∈ I, ¬ heavy (dyadicConfBase N k) (y k)) →
        ∑ k ∈ I, max (increment N y v k) 0 ≤ B := by
  obtain ⟨D,_,hd⟩ := uniform_moment_tail N
  refine ⟨2 * earlyBound + D,?_⟩
  intro y v hb hs hu n I hi hh
  have hp (k : ℕ) : 0 ≤ 2 * payment N 1 331 k + errorAt N y v k :=
    add_nonneg (mul_nonneg (by norm_num) (payment_nn N (NeZero.pos N) hb k)) (abs_nonneg _)
  have h (k : ℕ) (hk : k ∈ I) : max (increment N y v k) 0 ≤
      2 * payment N 1 331 k + errorAt N y v k := by
    refine max_le ?_ (hp k)
    have he : -(errorAt N y v k) ≤ tangent (dyadicConfBase N k) (y k) -
        due (minimumTime N v k) - increment N y v k :=
      (abs_le.mp (le_refl (errorAt N y v k))).1
    rw [due] at he
    linarith only [he,div_nonneg (minimum_pos N v hu k).le factor_pos.le,
      light_saving N y hN hb hs k (hh k hk)]
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg hi
    (fun k _ _ ↦ hp k)).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (payment_sum N one_pos (by norm_num : base ≤ 331) (NeZero.pos N) n) (by norm_num))
    (hd y v (sample_floor N y hb hs) n)

open Classical in
def selected (n : ℕ) := (range n).filter fun k ↦ heavy (dyadicConfBase N k) (z k)

theorem selected_subset (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    selected N z n ⊆ exceptional N z n := by
  classical
  intro k hk
  obtain ⟨hi,he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hi,heavy_exceptional _
    (by linarith only [sample_floor N z hb hs k]) (hs k).2.1.2 he⟩

def selectedSum (n : ℕ) := ∑ k ∈ selected N z n, increment N z u k

theorem remove_light (hN : 2 ≤ N) :
    ∃ B : ℝ, ∀ y v, A base N ≤ 1 / 80 → samples N y → paired N v → ∀ n,
      exceptionalSum N y v n ≤ B + selectedSum N y v n := by
  classical
  obtain ⟨B,hB⟩ := light_bound N hN
  refine ⟨B,?_⟩
  intro y v hb hs hu n
  let I := exceptional N y n \ selected N y n
  have hi : I ⊆ range n := sdiff_subset.trans (filter_subset _ _)
  have hh (k : ℕ) (hk : k ∈ I) : ¬ heavy (dyadicConfBase N k) (y k) :=
    fun h ↦ (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨hi hk,h⟩)
  have h := (sum_le_sum fun k (_ : k ∈ I) ↦ le_max_left (increment N y v k) 0).trans
    (hB y v hb hs hu n I hi hh)
  unfold exceptionalSum selectedSum
  rw [← sum_sdiff (selected_subset N y hb hs n)]
  exact add_le_add_left h _

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (starting_sides can_sample)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (can_pair)

theorem actual :
    ∀ᶠ M : ℕ in Filter.atTop, ∃ _hm : NeZero M, (∃ y, samples M y) ∧ (∃ v, paired M v) ∧
      ∃ B : ℝ, ∀ y v, samples M y → paired M v →
        (∀ n, exceptionalSum M y v n ≤ B + selectedSum M y v n) ∧
        (∀ n, exceptionalSum M y v n + ε * ((exceptional M y n).card : ℝ) ≤
          B + total M y n) ∧
        (∀ n, drift M y n ≤ factor * (capped M y n - ε * n + 2 * earlyBound)) ∧
        ((∃ D : ℝ, ∀ n, capped M y n ≤ ε * n + D) → Goal₁) := by
  filter_upwards [starting_sides,Filter.eventually_ge_atTop 2] with M hm hm'
  let _ : NeZero M := ⟨hm.1.ne'⟩
  obtain ⟨B,hB⟩ := remove_light M hm'
  obtain ⟨K,hK⟩ := exceptional_budget M hm'
  refine ⟨inferInstance,can_sample hm.1 hm.2,can_pair M hm.2,max B K,?_⟩
  intro y v hs hu
  exact ⟨fun n ↦ (hB y v hm.2 hs hu n).trans
      (add_le_add_left (le_max_left _ _) _),
    fun n ↦ (hK y v hm.2 hs hu n).trans (add_le_add_left (le_max_right _ _) _),
    clock_budget M y hm' hm.2 hs,fun ⟨_,h⟩ ↦ wall_of_area M y hm' hm.2 hs h⟩

end Aperanton.SignedAreaOnTheExceptionalIntervalsOfTheWilsonCrossings4D
