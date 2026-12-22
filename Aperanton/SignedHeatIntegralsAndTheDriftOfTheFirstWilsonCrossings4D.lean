import Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
import Aperanton.TheSpeedForcedByTheCappedAreaOfTheWilsonCrossings4D
import Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
import Aperanton.PlaquetteSliceCumulant4D

/-!
# The signed heat integral and the drift of the first Wilson crossings

Integrate the difference of the two nonlinear magnetic responses before
taking absolute values. The depth in this response depends on the coupling.
We check the measurability of that choice. On the whole interval from
187/1000 to k, the integrated error on side 2^k N has a summable envelope
in k, including the initial value of the defect.

The drift bound on any valid starting side is equivalent to the
fixed-block signed integral bound on the standard dyadic boxes.
The implication to Wall 1 takes this bound as a hypothesis.

For the nonlinear response itself, subtract the common 9/2 term in
the two boxes. On a final ascent, differentiating the weighted mean
action gives the square of the signed slope plus two nonnegative
variance terms. The same balance holds for the squared nonlinear
response up to summable error at all scales of positive drift.
At high coupling their combined integral is bounded by an arbitrarily
small multiple of volume over coupling plus a summable error.
-/

noncomputable section
set_option autoImplicit false

namespace Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D

open Set Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first least first_eq first_pos closed_interval cap cap_lt samples coefficients
   successor dyadic_start drift time_identity time_mono one_multiplier via_collars
   starting_sides can_sample doubled)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock)
open Aperanton.Klitys (defectSlope hasDerivAt_swapDefect4D continuous_defectSlope)
open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_dyadic_le)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (bareHigher higher_cont higher nonlinear signed_uniform)
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (correction correction_cont)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
  (depth traceError)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (price radius)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (side)
open Aperanton.PlaquetteSliceCumulant4D (continuous_ymExpect4D_param)
open SwapDefectSpine

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

theorem higher_measurable (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] (j : ℕ) :
    Measurable (higher P j) := by
  have hd : Measurable (depth j) := by
    unfold depth price
    apply Measurable.nat_ceil
    fun_prop
  let f : ℝ × ℕ → ℝ := fun p ↦
    ymExpect4D G χ p.1 P (bareHigher (p.2 + p.2)) +
    ymExpect4D G χ p.1 P (correction (p.2 + p.2)) / (2 * p.1)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro m
    have hc := continuous_charPlaq G su2FundRep
    have h₁ := continuous_ymExpect4D_param hc P (fun _ ↦ bareHigher (m+m))
      ((higher_cont _).comp continuous_snd)
    have h₂ := continuous_ymExpect4D_param hc P (fun _ ↦ correction (m+m))
      ((correction_cont _).comp continuous_snd)
    exact h₁.measurable.add (h₂.measurable.div (measurable_const.mul measurable_id))
  exact hf.comp (measurable_id.prodMk hd)

theorem response_measurable (L j : ℕ) [NeZero L] : Measurable (nonlinear L j) :=
  (higher_measurable _ j).sub (measurable_const.mul (higher_measurable _ j))

theorem integrated_response (L j B : ℕ) [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : base ≤ t) :
    IntervalIntegrable (nonlinear L j) volume base t ∧
    |A t L - A base L - ∫ x in base..t, nonlinear L j x| ≤
      207 * traceError B j * (t - base) := by
  let s := fun x ↦ defectSlope χ x L
  have hc : Continuous s :=
    continuous_defectSlope (continuous_charPlaq G su2FundRep) _
  have hi : IntervalIntegrable s volume base t := hc.intervalIntegrable _ _
  have hδ (x : ℝ) (hx : x ∈ uIoc base t) :
      ‖s x - nonlinear L j x‖ ≤ 207 * traceError B j := by
    rw [uIoc_of_le ht] at hx
    rw [Real.norm_eq_abs]
    exact signed_uniform hL hk hv (by linarith only [hx.1])
  have herr : IntervalIntegrable (fun x ↦ s x - nonlinear L j x) volume base t := by
    apply (intervalIntegrable_const (c := 207 * traceError B j)).mono_fun'
      (hc.measurable.sub (response_measurable L j)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx using hδ x hx
  have hh : IntervalIntegrable (nonlinear L j) volume base t := by
    simpa only [sub_sub_cancel] using hi.sub herr
  refine ⟨hh,?_⟩
  have he : (∫ x in base..t, s x) = A t L - A base L := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ A x L) ?_ hi
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (by linarith only [hx.1]) (NeZero.pos L)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x ↦ s x - nonlinear L j x) hδ
  rwa [intervalIntegral.integral_sub hi hh,he,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht)] at h

theorem radius_fits (N : ℕ) (hN : 0 < N) :
    ∀ᶠ k : ℕ in atTop, radius k ≤ dyadicConfBase N k := by
  have hpow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | «base» => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      nlinarith
  filter_upwards [eventually_ge_atTop 32769] with k hk
  have hL : 2 ^ k ≤ dyadicConfBase N k := Nat.le_mul_of_pos_right _ hN
  refine le_trans ?_ ((hpow k (by omega)).trans hL)
  unfold radius side
  have hq := Nat.sqrt_le_self (4096*k)
  nlinarith

variable (N : ℕ) [NeZero N]

/-- The full-box response minus twice the half-box response, integrated
at one scale. Its definition has no crossing times or selected samples. -/
def heatIntegral (k : ℕ) (t : ℝ) :=
  ∫ x in base..t, nonlinear (dyadicConfBase N k) k x

def noise (k : ℕ) :=
  (1 / 2 : ℝ) ^ k + 207 * ((2 * N : ℕ) : ℝ)^4 * (1 + ((2 * N : ℕ) : ℝ)^4) *
    Real.exp (k * (-26 : ℝ))

omit [NeZero N] in
theorem noise_sum : Summable (noise N) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).add
    ((Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-26 : ℝ) < 0)).mul_left _)

omit [NeZero N] in
theorem noise_dominates (k : ℕ) :
    (1 / 2 : ℝ) ^ k + 207 * traceError (2*N) k * k ≤ noise N k := by
  have hm : (k : ℝ) ≤ Real.exp k := by linarith only [Real.add_one_le_exp k]
  unfold traceError noise
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤
    207 * (((2*N : ℕ) : ℝ)^4 * (1 + ((2*N : ℕ) : ℝ)^4) *
      Real.exp (k * (-27 : ℝ))))).trans_eq ?_
  rw [mul_assoc 207 _ (Real.exp k), mul_assoc _ (Real.exp _) (Real.exp k), ← Real.exp_add,
    show (k : ℝ) * (-27) + k = k * (-26) by ring]
  ring

/-- The initial action is small eventually even if the original side is
one. For a fixed cold side, the dyadic iteration gains two exponents. -/
theorem initial_decay :
    ∀ᶠ k : ℕ in atTop, A base (dyadicConfBase N k) ≤ (1 / 2 : ℝ)^k := by
  have ht : Tendsto (dyadicConfBase N) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos N))) tendsto_id
  obtain ⟨m,_,hm⟩ := (ht.eventually starting_sides).exists
  filter_upwards [eventually_ge_atTop (2*m+4)] with k hk
  have hpow (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | «base» => decide
    | succ n hn ih => rw [pow_succ 2 n]; omega
  have h₁ : k ≤ 2 ^ (k-m) := le_trans (by omega) (hpow (k-m) (by omega))
  have h₂ := (forty_mul_swapDefect4D_dyadic_le su2GaugeCarrier base hm (k-m)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h₁)
  rw [show 2 ^ (k-m) * dyadicConfBase N m = dyadicConfBase N k by
    unfold dyadicConfBase
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]] at h₂
  linarith only [h₂,show 0 ≤ (1/2 : ℝ)^k by positivity]

/-- Uniform in every coupling in the growing interval, with the box
volume already included. -/
theorem heat_comparison :
    ∀ᶠ k : ℕ in atTop,
      IntervalIntegrable (nonlinear (dyadicConfBase N k) k) volume base (k : ℝ) ∧
      ∀ t ∈ Icc base (k : ℝ),
        |A t (dyadicConfBase N k) - heatIntegral N k t| ≤ noise N k := by
  filter_upwards [radius_fits N (NeZero.pos N),eventually_ge_atTop 1,
    initial_decay N] with k hk hk' h₂
  have hp := dyadicConfBase_pos (NeZero.pos N) k
  have hL : 2 ≤ dyadicConfBase N k := by
    have h : k < dyadicConfBase N k := Nat.lt_two_pow_self.trans_le
      (Nat.le_mul_of_pos_right _ (NeZero.pos N))
    omega
  have hv : 2 * dyadicConfBase N k ≤ 2 ^ k * (2*N) := by
    unfold dyadicConfBase; exact le_of_eq (by ring)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  refine ⟨(integrated_response _ _ _ hL hk hv (by linarith : base ≤ (k : ℝ))).1,?_⟩
  intro t ht
  have h₁ := (integrated_response _ _ _ hL hk hv ht.1).2
  have h₃ : 0 ≤ A base (dyadicConfBase N k) :=
    su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have h₄ := mul_le_mul_of_nonneg_left (show t - base ≤ k by linarith only [ht.2])
    (by unfold traceError; positivity : 0 ≤ 207 * traceError (2*N) k)
  have h₅ := h₁.trans h₄
  apply le_trans _ (noise_dominates N k)
  unfold heatIntegral
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₅).1,h₃,
    show 0 ≤ (1/2 : ℝ)^k by positivity],by linarith only [(abs_le.mp h₅).2,h₂]⟩

/-- One fixed collection of tori, independent of the starting side of
the Wilson crossings. -/
def reading (k : ℕ) := heatIntegral 1 k

theorem reading_control :
    ∀ᶠ k : ℕ in atTop, ContinuousOn (reading k) (Icc base (k : ℝ)) ∧
      ∀ t ∈ Icc base (k : ℝ), |A t (2^k) - reading k t| ≤ 1/1000 := by
  filter_upwards [heat_comparison 1,eventually_ge_atTop 1,
    (noise_sum 1).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/1000))] with k hk hk₀ he
  have hh : base ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
    linarith
  constructor
  · rw [← uIcc_of_le hh]
    exact intervalIntegral.continuousOn_primitive_interval' hk.1 left_mem_uIcc
  intro t ht
  have ha := (hk.2 t ht).trans he.le
  unfold reading
  simpa only [dyadicConfBase,mul_one] using ha

local notation "window" => Icc ((1 : ℝ)/125) (11/1000)

private theorem separated {i j : ℕ} (h : i < j) {t : ℝ}
    (hi : A t (2 ^ i) ≤ 1 / 80) : A t (2 ^ j) ≤ cap := by
  induction j, h using Nat.le_induction with
  | «base» => rw [pow_succ']; exact doubled hi
  | succ j _ ih =>
    rw [pow_succ']
    exact doubled (ih.trans cap_lt.le)

/-- No two sufficiently late scales can occupy the transition interval
at the same coupling. The integrals themselves detect the separation. -/
theorem single_reading :
    ∃ K : ℕ, ∀ i j : ℕ, K ≤ i → i < j → ∀ t ∈ Icc base (i : ℝ),
      reading i t ∈ window → reading j t < 1/125 := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 reading_control
  refine ⟨K,?_⟩
  intro i j hi hij t ht hu
  have h₁ := (abs_le.mp ((hK i hi).2 t ht)).2
  have h₂ := (abs_le.mp ((hK j (hi.trans hij.le)).2 t
    ⟨ht.1,ht.2.trans (Nat.cast_le.mpr hij.le)⟩)).1
  have hd := separated hij (t := t) (by linarith only [hu.2,h₁])
  unfold cap at hd
  linarith only [hd,h₂]

open Aperanton.SwapDefectEnlargement (carrier_far)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)

theorem time_floor {x : ℝ} (hx : 0 < x) : speed * x ≤ lowerClock x := by
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hs : speed ≤ 13/100 := by
    unfold speed
    have hp := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  have hr : logWeight ≤ 8/100 := by unfold logWeight; linarith only [hu]
  have he := Real.log_le_sub_one_of_pos (add_pos hx coefficients.1)
  have hl := mul_le_mul_of_nonneg_left (show Real.log (x + logWeight) ≤ x by
    linarith only [he,hr]) coefficients.1.le
  unfold lowerClock
  linarith only [hl,mul_le_mul_of_nonneg_right hs hx.le,
    mul_le_mul_of_nonneg_right hr hx.le,hx]

variable (z : ℕ → ℝ)

/-- The last side can be much larger than the side carrying the heat
integral. A first crossing on the former forces a hit on the latter,
unless the physical clock has already paid for the entire prefix. -/
theorem force_hit (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    ∀ᶠ k : ℕ in atTop, ∀ a ∈ window,
      drift N z (k+5) ≤ lowerClock (first N) + 5 * speed ∨
      ∃ t ∈ Icc base (k : ℝ), reading k t = a ∧
        drift N z (k+5) ≤ lowerClock (first N) + 5 * speed + (k * speed - lowerClock t) := by
  filter_upwards [reading_control] with k hk a ha
  let L := dyadicConfBase N (k+5)
  have hp : 0 < L := dyadicConfBase_pos (NeZero.pos N) _
  have hx : base ≤ first L := (least hp).1.1
  have he : drift N z (k+5) =
      lowerClock (first N) + (k+5 : ℝ) * speed - lowerClock (first L) := by
    rw [time_identity hs]
    push_cast
    rfl
  rcases le_or_gt (first L) (k : ℝ) with ht|ht
  · right
    have hL : 32 * 2^k ≤ L := by
      unfold L dyadicConfBase
      rw [pow_add,mul_comm (2^k) (2^5)]
      exact Nat.le_mul_of_pos_right _ (NeZero.pos N)
    have hA : 1/80 < A (first L) (2^k) := by
      by_contra! h
      have hf := (carrier_far su2GaugeCarrier _ (Nat.two_pow_pos k) h hL).2
      have ho : A (first L) L = 1/80 := first_eq hp (dyadic_start hb _)
      linarith only [hf,ho]
    have hr : a ≤ reading k (first L) := by
      linarith only [ha.2,hA,(abs_le.mp (hk.2 _ ⟨hx,ht⟩)).2]
    have hz : reading k base = 0 := by simp [reading,heatIntegral]
    obtain ⟨t,ht',ha'⟩ := intermediate_value_Icc hx
      (hk.1.mono (Icc_subset_Icc le_rfl ht))
      (show a ∈ Icc (reading k base) (reading k (first L)) from
        ⟨by linarith only [ha.1,hz],hr⟩)
    refine ⟨t,⟨ht'.1,ht'.2.trans ht⟩,ha',?_⟩
    have hl : lowerClock t ≤ lowerClock (first L) :=
      ht'.2.eq_or_lt.elim (fun h ↦ (congrArg lowerClock h).le)
        fun h ↦ (time_mono (by linarith only [ht'.1]) h).le
    linarith only [hl,he]
  left
  linarith only [he,time_floor (first_pos hp),mul_lt_mul_of_pos_right ht coefficients.2]

/-- A heat reading in the indicated window forces each sufficiently
smaller side to have already passed its first crossing. -/
theorem below_hit (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc base (k : ℝ), reading k t ∈ window →
      k * speed - lowerClock t ≤
        drift N z (k - 32*N) + (32*N : ℕ) * speed - lowerClock (first N) := by
  filter_upwards [reading_control,eventually_ge_atTop (32*N)] with k hk hkn t ht ha
  let m := k - 32*N
  have hm : m + 32*N = k := Nat.sub_add_cancel hkn
  have hv : 32 * dyadicConfBase N m ≤ 2^k := by
    calc
      _ = 2^m * (32*N) := by unfold dyadicConfBase; ring
      _ ≤ 2^m * 2^(32*N) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add,hm]
  have hx : first (dyadicConfBase N m) < t := by
    by_contra! hh
    have hp := dyadicConfBase_pos (NeZero.pos N) m
    have hc := closed_interval hp (dyadic_start hb m) ⟨ht.1,hh⟩
    have he := (carrier_far su2GaugeCarrier t hp hc hv).2
    linarith only [he,ha.1,(abs_le.mp (hk.2 t ht)).1]
  have hl := time_mono (first_pos (dyadicConfBase_pos (NeZero.pos N) m)) hx
  change _ ≤ drift N z m + _ - _
  rw [time_identity hs]
  have he : (m : ℝ) + ((32*N : ℕ) : ℝ) = k := by exact_mod_cast hm
  rw [← he]
  linarith only [hl]

/-- A one-sided condition on a single signed integral at a fixed level
on each standard torus. The levels can vary arbitrarily in the window. -/
def heatBound (a : ℕ → ℝ) : Prop :=
  ∃ R : ℝ, ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc base (k : ℝ),
    reading k t = a k → k * speed - lowerClock t ≤ R

theorem drift_iff_heat (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {a : ℕ → ℝ} (ha : ∀ k, a k ∈ window) :
    (∃ B : ℝ, ∀ n, drift N z n ≤ B) ↔ heatBound a := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B + (32*N : ℕ) * speed - lowerClock (first N),?_⟩
    filter_upwards [below_hit N z hb hs] with k hk t ht he
    have h := hk t ht (he.symm ▸ ha k)
    linarith only [h,hB (k-32*N)]
  rintro ⟨R,hR⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((force_hit N z hb hs).and hR)
  obtain ⟨D,hD⟩ :=
    ((Finset.range (K+5)).finite_toSet.image (drift N z)).bddAbove
  refine ⟨max D (lowerClock (first N) + 5 * speed + max R 0),?_⟩
  intro n
  rcases lt_or_ge n (K+5) with hn|hn
  · exact le_max_of_le_left (hD (mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  apply le_max_of_le_right
  let k := n-5
  obtain ⟨h₁,h₂⟩ := hK k (by unfold k; omega)
  rw [show n = k+5 by unfold k; omega]
  rcases h₁ _ (ha k) with h|⟨t,ht,he,hh⟩
  · linarith only [h,le_max_right R 0]
  linarith only [hh,h₂ t ht he,le_max_left R 0]

/-- The only reference level used below is 1/100. -/
def control := heatBound (fun _ ↦ 1/100)

theorem bounded_iff_control (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    (∃ B : ℝ, ∀ n, drift N z n ≤ B) ↔ control :=
  drift_iff_heat N z hb hs (a := fun _ ↦ 1/100) (by intro k; constructor <;> norm_num)

theorem every_choice (h : control) :
    ∀ᶠ M : ℕ in atTop, (∃ y, samples M y) ∧
      ∃ B : ℝ, ∀ y, samples M y → ∀ n, drift M y n ≤ B := by
  filter_upwards [starting_sides] with M hM
  let _ : NeZero M := ⟨hM.1.ne'⟩
  obtain ⟨y,hy⟩ := can_sample hM.1 hM.2
  obtain ⟨B,hB⟩ := (bounded_iff_control M y hM.2 hy).mpr h
  refine ⟨⟨y,hy⟩,B,fun v hv n ↦ ?_⟩
  rw [time_identity hv,← time_identity hy]
  exact hB n

theorem wall_of_control (h : control) : Goal₁ := by
  obtain ⟨M,⟨hp,hb⟩,⟨y,hy⟩,B,hB⟩ := (starting_sides.and (every_choice h)).exists
  exact via_collars (one_multiplier hp hb hy (hB y hy))

/-- Failure forces arbitrarily long runs of large integrated responses
at one and the same coupling. Every scale in the run is already beyond
the requested two-loop time by any prescribed amount. -/
theorem simultaneous_excess (h : ¬ control) (R : ℝ) (W K : ℕ) :
    ∃ j : ℕ, K ≤ j ∧ ∃ t ∈ Icc base (j : ℝ),
      R < j * speed - lowerClock t ∧ reading (j+W) t = 1/100 ∧
      ∀ i ∈ Finset.range W,
        11/1000 < reading (j+i) t ∧ 1/80 < A t (2^(j+i)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 reading_control
  let B := max R 0 + (W : ℝ) * speed
  have hh : ¬ ∀ k : ℕ, max K M + W ≤ k → ∀ t ∈ Icc base (k : ℝ),
      reading k t = 1/100 → k * speed - lowerClock t ≤ B := by
    intro hh
    exact h ⟨B,eventually_atTop.2 ⟨max K M + W,hh⟩⟩
  push Not at hh
  obtain ⟨k,hk,t,ht,hr,he⟩ := hh
  let j := k-W
  have hj : j+W = k := by unfold j; omega
  have hm : M ≤ j := by unfold j; omega
  have hej : max R 0 < j * speed - lowerClock t := by
    have hkw : (j : ℝ) + W = k := by exact_mod_cast hj
    unfold B at he
    linarith only [he,congrArg (· * speed) hkw]
  have hjt : t ≤ j := by
    apply le_of_mul_le_mul_left _ coefficients.2
    linarith only [time_floor (show 0 < t by linarith only [ht.1]),hej,le_max_right R 0]
  refine ⟨j,by unfold j; omega,t,⟨ht.1,hjt⟩,
    lt_of_le_of_lt (le_max_left R 0) hej,by rwa [hj],?_⟩
  intro i hi
  have hik : j+i < k := by have := Finset.mem_range.mp hi; omega
  have hf : 1/80 < A t (2^(j+i)) := by
    by_contra! hn
    have hd := separated hik hn
    have hl := (abs_le.mp ((hM k (by omega)).2 t ht)).1
    unfold cap at hd
    linarith only [hl,hr,hd]
  have hti : t ≤ ((j+i : ℕ) : ℝ) := hjt.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have he' := (abs_le.mp ((hM (j+i) (by omega)).2 t ⟨ht.1,hti⟩)).2
  exact ⟨by linarith only [hf,he'],hf⟩

/-- Only the signed sum on a fixed finite run is tested. The constant
and the length of the run are independent of j and t. -/
def blockBound (W : ℕ) : Prop :=
  ∃ R : ℝ, ∀ᶠ j : ℕ in atTop, ∀ t ∈ Icc base (j : ℝ),
    R < j * speed - lowerClock t →
      (∑ i ∈ Finset.range W, reading (j+i) t) ≤ W * (1/100 : ℝ)

theorem control_of_block {W : ℕ} (hW : 0 < W) (h : blockBound W) : control := by
  by_contra hn
  obtain ⟨R,hR⟩ := h
  obtain ⟨K,hK⟩ := eventually_atTop.1 hR
  obtain ⟨j,hj,t,ht,he,_,hhot⟩ := simultaneous_excess hn R W K
  have hl := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hW.ne')
    (f := fun _ ↦ (1/100 : ℝ)) (g := fun i ↦ reading (j+i) t)
    (fun i hi ↦ by linarith only [(hhot i hi).1])
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
  exact (not_lt_of_ge (hK j hj t ht he)) hl

open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_le_of_far)

/-- In the bounded case, move the time threshold by a fixed amount.
The sum of absolute values is then small uniformly in the number of
larger boxes included. -/
def absoluteControl : Prop :=
  ∃ R : ℝ, ∀ᶠ j : ℕ in atTop, ∀ t ∈ Icc base (j : ℝ),
    R < j * speed - lowerClock t →
      ∀ W : ℕ, (∑ i ∈ Finset.range W, |reading (j+i) t|) ≤ 1/100

theorem absolute_of_control (h : control) : absoluteControl := by
  obtain ⟨M,⟨hp,hb⟩,⟨y,hy⟩,B,hB⟩ := (starting_sides.and (every_choice h)).exists
  let q := 512*M
  have hn := (tendsto_sum_nat_add (noise 1)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/200))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (heat_comparison 1)
  refine ⟨B + q * speed - lowerClock (first M),?_⟩
  filter_upwards [hn,eventually_ge_atTop q,eventually_ge_atTop K] with j hj hq hk t ht he W
  let m := j-q
  have hm : m+q = j := Nat.sub_add_cancel hq
  have hc : A t (dyadicConfBase M m) ≤ 1/80 := by
    apply closed_interval (dyadicConfBase_pos hp m) (dyadic_start hb m)
    refine ⟨ht.1,?_⟩
    by_contra! hlt
    have hu := time_mono (first_pos (dyadicConfBase_pos hp m)) hlt
    have hd := hB y hy m
    rw [time_identity hy] at hd
    have hcast : (m : ℝ) + q = j := by exact_mod_cast hm
    linarith only [he,hu,hd,congrArg (· * speed) hcast]
  have hi (i : ℕ) : |reading (j+i) t| ≤
      noise 1 (i+j) + (1/2 : ℝ)^i / 640 := by
    have hf : 32 * (2^(i+4) * dyadicConfBase M m) ≤ 2^(j+i) := by
      calc
        _ = 2^m * (512*M) * 2^i := by
          unfold dyadicConfBase; rw [pow_add]; ring
        _ ≤ 2^m * 2^q * 2^i := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
        _ = _ := by rw [← pow_add,hm,pow_add]
    have h₁ := forty_mul_swapDefect4D_le_of_far su2GaugeCarrier t
      (dyadicConfBase_pos hp m) hc (i+4) hf
    have h₂ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) (Nat.lt_two_pow_self (n := i+4)).le
    rw [pow_add (1/2 : ℝ) i 4] at h₂
    have hti : t ≤ ((j+i : ℕ) : ℝ) := ht.2.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    have h₃ : |A t (2^(j+i)) - reading (j+i) t| ≤ noise 1 (j+i) := by
      unfold reading
      simpa only [dyadicConfBase,mul_one] using (hK (j+i) (by omega)).2 t ⟨ht.1,hti⟩
    have h₄ : 0 ≤ A t (2^(j+i)) :=
      su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
    rw [Nat.add_comm i j]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₃).2,h₁,h₂,h₄],
      by linarith only [(abs_le.mp h₃).1,h₁,h₂]⟩
  have hx := Finset.sum_le_sum (s := Finset.range W) fun i _ ↦ hi i
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hx
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).sum_le_tsum (Finset.range W) (fun i _ ↦ by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg
  have hn' : Summable (fun i ↦ noise 1 (i+j)) := (summable_nat_add_iff j).2 (noise_sum 1)
  have hb' := hn'.sum_le_tsum (Finset.range W) (fun i _ ↦ by unfold noise; positivity)
  have ht' : (∑' i : ℕ, noise 1 (i+j)) < 1/200 := hj
  linarith only [hx,hg,hb',ht']

theorem block_of_absolute (h : absoluteControl) (W : ℕ) (hW : 0 < W) : blockBound W := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,?_⟩
  filter_upwards [hR] with j hj t ht he
  have hh := (Finset.sum_le_sum (s := Finset.range W)
    (fun i _ ↦ le_abs_self (reading (j+i) t))).trans (hj t ht he W)
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  linarith only [hw,hh]

/-- The test is independent of the starting side. It is enough to bound
the signed average on one fixed nonempty block of scales. -/
theorem drift_iff_block (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (W : ℕ) (hW : 0 < W) :
    (∃ B : ℝ, ∀ n, drift N z n ≤ B) ↔ blockBound W := by
  rw [bounded_iff_control N z hb hs]
  exact ⟨fun h ↦ block_of_absolute (absolute_of_control h) W hW,control_of_block hW⟩

theorem wall_of_block {W : ℕ} (hW : 0 < W) (h : blockBound W) : Goal₁ :=
  wall_of_control (control_of_block hW h)

/-! ## Cancellation of the common action and the two fluctuation terms -/

open Aperanton.Klitys (meanActionHalf meanActionFull meanActionHalf_of_pos
  meanActionFull_of_pos meanActionHalf_mono meanActionFull_mono actionVarianceHalf
  actionVarianceFull hasDerivAt_meanActionHalf hasDerivAt_meanActionFull
  analyticAt_meanActionHalf analyticAt_meanActionFull carrier_abs_defectSlope_le)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
  (equipartition)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (lastCap ascent)

local notation "rise" => ((1 : ℝ) / 80 - cap)
local notation "S" => defectSlope χ
local notation "HA" => meanActionHalf χ
local notation "FA" => meanActionFull χ
local notation "HV" => actionVarianceHalf χ
local notation "FV" => actionVarianceFull χ

def boxVolume (L : ℕ) : ℝ := 16 * (L : ℝ)^4

/-- Both boxes are compared in full-box units. -/
def commonAction (L : ℕ) (t : ℝ) :=
  12 * boxVolume L - 9 * boxVolume L / (2*t)

theorem simultaneous_centering {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∃ R : ℕ, 0 < T ∧ ∀ L : ℕ, R ≤ L → Even L → ∀ t : ℝ, T ≤ t →
      |2 * HA t L - commonAction L t| ≤ ε * boxVolume L / t ∧
      |FA t L - commonAction L t| ≤ ε * boxVolume L / t := by
  obtain ⟨T,R,hT,hR,h⟩ := equipartition hε
  refine ⟨T,max R 4,hT,?_⟩
  intro L hL he t ht
  have hL' : 0 < L := by omega
  let _ : NeZero L := ⟨hL'.ne'⟩
  obtain ⟨m,hm⟩ := he
  have eh : EvenPeriods (boxHalf4D L) := by
    intro i
    fin_cases i
    · exact ⟨m,by simp [boxHalf4D]; omega,by omega⟩
    all_goals exact ⟨L,by simp [boxHalf4D],by omega⟩
  have ef : EvenPeriods (boxFull4D L) :=
    fun i ↦ ⟨L,by fin_cases i <;> rfl,by omega⟩
  have hh := h (boxHalf4D L) eh (by
    intro i; fin_cases i <;> simp [boxHalf4D] <;> omega) t ht
  have hf := h (boxFull4D L) ef (by intro i; fin_cases i <;> simp [boxFull4D] <;> omega) t ht
  have ht' := hT.trans_le ht
  have hcalc (v x : ℝ) (hv : 0 < v)
      (hx : |t * (12 * v - x) / v - 9/2| < ε) :
      |x - (12 * v - 9 * v / (2*t))| ≤ ε * v / t := by
    have heq : x - (12 * v - 9 * v / (2*t)) =
        -(t * (12 * v - x) / v - 9/2) * v / t := by field_simp; ring
    rw [heq,abs_div,abs_mul,abs_neg,abs_of_pos hv,abs_of_pos ht']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.le hv.le) ht'.le
  dsimp only at hh hf
  rw [card_site4D_half] at hh
  rw [card_site4D_full] at hf
  push_cast at hh hf
  rw [meanActionHalf_of_pos χ t hL',meanActionFull_of_pos χ t hL']
  unfold commonAction boxVolume
  constructor
  · have h₁ := hcalc _ _ (by positivity) hh
    rw [abs_le] at h₁ ⊢
    simp only [div_eq_mul_inv] at h₁ ⊢
    constructor <;> linarith only [h₁.1,h₁.2]
  exact hcalc _ _ (by positivity) hf

/-- The 9/2 terms disappear in the signed response before the
heat remainder is estimated. -/
theorem nonlinear_cancellation {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∃ R : ℕ, 0 < T ∧ ∀ (L j B : ℕ) [NeZero L],
      R ≤ L → Even L → radius j ≤ L → 2 * L ≤ 2 ^ j * B → ∀ t : ℝ, T ≤ t →
        |nonlinear L j t| ≤ 2 * ε * boxVolume L / t + 207 * traceError B j := by
  obtain ⟨T,R,hT,h⟩ := simultaneous_centering hε
  refine ⟨max T 1,max R 2,by positivity,?_⟩
  intro L j B _ hL he hk hv t ht
  obtain ⟨hh,hf⟩ := h L (by omega) he t ((le_max_left _ _).trans ht)
  have hs := signed_uniform (by omega : 2 ≤ L) hk hv
    (by linarith only [le_max_right T 1,ht] : 1/10 ≤ t)
  unfold defectSlope at hs
  rw [abs_le] at hs hf hh ⊢
  simp only [div_eq_mul_inv] at hf hh hs ⊢
  constructor <;> linarith only [hs.1,hs.2,hf.1,hf.2,hh.1,hh.2]

def mixedAction (L : ℕ) (t : ℝ) :=
  (A t L - cap) * (2 * HA t L) + (1/80 - A t L) * FA t L

def mixedVariance (L : ℕ) (t : ℝ) :=
  (A t L - cap) * (2 * HV t L) + (1/80 - A t L) * FV t L

theorem mixed_derivative (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mixedAction L) ((S t L)^2 + mixedVariance L t) t := by
  have hc := continuous_charPlaq G su2FundRep
  have hd := hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq ht (NeZero.pos L)
  have hh := (hasDerivAt_meanActionHalf hc t L).const_mul 2
  have hf := hasDerivAt_meanActionFull hc t L
  have hm := ((hd.sub_const cap).mul hh).add ((hd.const_sub (1/80)).mul hf)
  change HasDerivAt (mixedAction L)
    (S t L * (2 * HA t L) + (A t L - cap) * (2 * HV t L) +
    (-S t L * FA t L + (1/80 - A t L) * FV t L)) t at hm
  convert hm using 1
  unfold defectSlope mixedVariance
  ring

theorem variance_continuous (L : ℕ) : Continuous (mixedVariance L) := by
  have hc := continuous_charPlaq G su2FundRep
  have hh : Continuous (fun t ↦ HV t L) := by
    rw [show (fun t ↦ HV t L) = deriv (fun t ↦ HA t L) from
      funext fun t ↦ (hasDerivAt_meanActionHalf hc t L).deriv.symm]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (analyticAt_meanActionHalf hc t L).deriv.continuousAt
  have hf : Continuous (fun t ↦ FV t L) := by
    rw [show (fun t ↦ FV t L) = deriv (fun t ↦ FA t L) from
      funext fun t ↦ (hasDerivAt_meanActionFull hc t L).deriv.symm]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (analyticAt_meanActionFull hc t L).deriv.continuousAt
  have hd := Psychrotes.carrier_defect_continuous su2GaugeCarrier L
  exact ((hd.sub continuous_const).mul (continuous_const.mul hh)).add
    ((continuous_const.sub hd).mul hf)

theorem variance_positive (L : ℕ) {t : ℝ} (ht : A t L ∈ Icc cap (1 / 80)) :
    0 ≤ mixedVariance L t := by
  have hc := continuous_charPlaq G su2FundRep
  have hm : Monotone (fun x ↦ HA x L) := fun _ _ h ↦ meanActionHalf_mono hc h _
  have fm : Monotone (fun x ↦ FA x L) := fun _ _ h ↦ meanActionFull_mono hc h _
  have hh : 0 ≤ HV t L := by
    rw [← (hasDerivAt_meanActionHalf hc t L).deriv]
    exact hm.deriv_nonneg
  have hf : 0 ≤ FV t L := by
    rw [← (hasDerivAt_meanActionFull hc t L).deriv]
    exact fm.deriv_nonneg
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (by positivity))
    (mul_nonneg (sub_nonneg.mpr ht.2) hf)

/-- The full fluctuation identity on a complete rise. Both terms on
the left are nonnegative. No monotonicity of the defect is required. -/
theorem square_balance (L : ℕ) [NeZero L] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : A a L = cap) (hd : A b L = 1 / 80) :
    (∫ t in a..b, (S t L)^2) + (∫ t in a..b, mixedVariance L t) =
      rise * (2 * HA b L - FA a L) := by
  have hs : Continuous (fun t ↦ (S t L)^2) :=
    (continuous_defectSlope (continuous_charPlaq G su2FundRep) L).pow 2
  rw [← intervalIntegral.integral_add (hs.intervalIntegrable a b)
    ((variance_continuous L).intervalIntegrable a b)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := mixedAction L)
    (fun t ht ↦ mixed_derivative L (ha.trans_le (by rw [uIcc_of_le hab] at ht; exact ht.1)))
    ((hs.add (variance_continuous L)).intervalIntegrable a b)]
  rw [mixedAction,mixedAction,hc,hd]
  ring

/-- Both end values and the entire interval are those of root 1871. -/
theorem first_ascent_balance (hb : A base N ≤ 1 / 80) (k : ℕ) :
    let L := dyadicConfBase N k
    let a := lastCap L
    let b := first (2 * L)
    (∫ t in a..b, (S t (2 * L))^2) + (∫ t in a..b, mixedVariance (2 * L) t) =
      rise * (2 * HA b (2 * L) - FA a (2 * L)) ∧
    0 ≤ ∫ t in a..b, mixedVariance (2 * L) t := by
  let L := dyadicConfBase N k
  have hp : 0 < L := dyadicConfBase_pos (NeZero.pos N) k
  have h₀ := dyadic_start hb k
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ascent hp h₀
  have hf := first_eq (Nat.mul_pos two_pos hp) ((doubled h₀).trans cap_lt.le)
  refine ⟨square_balance _ ((first_pos hp).trans_le h₁) h₂.le h₃ hf,
    intervalIntegral.integral_nonneg h₂.le ?_⟩
  intro t ht
  apply variance_positive
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,h₃]; exact ⟨le_rfl,cap_lt.le⟩
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h',hf]; exact ⟨cap_lt.le,le_rfl⟩
  exact Ioo_subset_Icc_self (h₄ _ ⟨h,h'⟩)

/-- Error for the square of the unnormalized nonlinear response.
The box factor multiplies an exponentially small error. -/
def squareError (L j B : ℕ) :=
  (207 * traceError B j) * (384 * (L : ℝ)^4 + 207 * traceError B j)

theorem square_error_at (L j B : ℕ) [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : base ≤ t) :
    |nonlinear L j t ^ 2 - (S t L)^2| ≤ squareError L j B := by
  have he := signed_uniform hL hk hv (by linarith only [ht] : 1/10 ≤ t)
  have hh : |S t L| ≤ 192 * (L : ℝ)^4 := by
    have h := carrier_abs_defectSlope_le su2GaugeCarrier
      (show 0 ≤ t by linarith only [ht]) L
    norm_num at h
    exact h
  rw [← abs_sub_comm] at he
  have hl : |nonlinear L j t + S t L| ≤ 384 * (L : ℝ)^4 + 207 * traceError B j := by
    rw [abs_le] at hh he ⊢
    constructor <;> linarith only [hh.1,hh.2,he.1,he.2]
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul he hl (abs_nonneg _) ((abs_nonneg _).trans he)

theorem square_integral_error (L j B : ℕ) [NeZero L] (hL : 2 ≤ L)
    (hk : radius j ≤ L) (hv : 2 * L ≤ 2 ^ j * B)
    {a b : ℝ} (ha : base ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ nonlinear L j t ^ 2) volume a b ∧
    |(∫ t in a..b, nonlinear L j t ^ 2) - (∫ t in a..b, (S t L)^2)| ≤
      squareError L j B * (b - a) := by
  have hs : Continuous (fun t ↦ (S t L)^2) :=
    (continuous_defectSlope (continuous_charPlaq G su2FundRep) L).pow 2
  have hi := hs.intervalIntegrable a b (μ := volume)
  let f (t : ℝ) := nonlinear L j t ^ 2 - (S t L)^2
  have hm : Measurable f := ((response_measurable L j).pow_const 2).sub hs.measurable
  have hδ (x : ℝ) (hx : x ∈ uIoc a b) : ‖f x‖ ≤ squareError L j B := by
    rw [uIoc_of_le hab] at hx
    rw [Real.norm_eq_abs]
    exact square_error_at L j B hL hk hv (ha.trans hx.1.le)
  have herr : IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_const (c := squareError L j B)).mono_fun'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx using hδ x hx
  have hh : IntervalIntegrable (fun t ↦ nonlinear L j t ^ 2) volume a b := by
    simpa only [f,sub_add_cancel] using herr.add hi
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) hδ
  unfold f at h
  rw [intervalIntegral.integral_sub hh hi,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact ⟨hh,h⟩

/-- Subtract the whole common action increment from the two
fluctuations and from the endpoint term. -/
def centeredVariance (L : ℕ) (a b : ℝ) :=
  (∫ t in a..b, mixedVariance L t) - rise * (commonAction L b - commonAction L a)

theorem centered_cancellation {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∃ R : ℕ, 0 < T ∧ ∀ (L j B : ℕ) [NeZero L],
      R ≤ L → Even L → radius j ≤ L → 2 * L ≤ 2 ^ j * B →
      ∀ {a b : ℝ}, T ≤ a → a ≤ b → A a L = cap → A b L = 1 / 80 →
        |(∫ t in a..b, nonlinear L j t ^ 2) + centeredVariance L a b| ≤
          rise * (ε * boxVolume L / a + ε * boxVolume L / b) +
            squareError L j B * (b - a) := by
  obtain ⟨T,R,hT,h⟩ := simultaneous_centering hε
  refine ⟨max T base,max R 2,by positivity,?_⟩
  intro L j B _ hL he hk hv a b ha hab hc hd
  have hp : T ≤ a := (le_max_left _ _).trans ha
  have hr := sub_pos.mpr cap_lt
  have hf := (h L (by omega) he a hp).2
  have hh := (h L (by omega) he b (hp.trans hab)).1
  have hs := (square_integral_error L j B (by omega) hk hv
    ((le_max_right _ _).trans ha) hab).2
  have ho := square_balance L (hT.trans_le hp) hab hc hd
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hr.le
  have hv' := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hr.le
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hr.le
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp hf).2 hr.le
  unfold centeredVariance
  rw [abs_le] at hs ⊢
  constructor <;> linarith only [ho,hs.1,hs.2,hu,hv',hl,hw]

omit [NeZero N] in
/-- Even after multiplying by the entire box volume to compare squares,
the error is summable on the actual sequence of doubled sides. -/
theorem square_errors_summable :
    Summable (fun k ↦ squareError (2 * dyadicConfBase N k) k (4*N)) := by
  let C := 207 * ((((4*N : ℕ) : ℝ))^4 * (1 + ((4*N : ℕ) : ℝ)^4))
  let D := 384 * (2 * (N : ℝ))^4
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have hsum : Summable (fun k : ℕ ↦ C * (D+C) * Real.exp (k * (-23 : ℝ))) :=
    (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-23 : ℝ) < 0)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum
  · unfold squareError traceError; positivity
  have ht : 207 * traceError (4*N) k = C * Real.exp (k * (-27 : ℝ)) := by
    unfold traceError C; ring
  have hl : 384 * (((2 * dyadicConfBase N k : ℕ) : ℝ))^4 ≤
      D * Real.exp (4 * (k : ℝ)) := by
    have h₂ : (2 : ℝ)^k ≤ Real.exp k := by
      simpa only [← Real.exp_nat_mul, mul_one] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) k
    have h₄ : (Real.exp (k : ℝ))^4 = Real.exp (4 * (k : ℝ)) := by
      simpa using (Real.exp_nat_mul (k : ℝ) 4).symm
    rw [← h₄]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂ 4) hd)
    unfold D dyadicConfBase
    push_cast
    exact le_of_eq (by ring)
  have hu : C * Real.exp (k * (-27 : ℝ)) ≤ C * Real.exp (4 * (k : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) k])) hc
  unfold squareError
  rw [ht]
  refine (mul_le_mul_of_nonneg_left (add_le_add hl hu)
    (mul_nonneg hc (Real.exp_pos _).le)).trans_eq ?_
  rw [← add_mul, mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (time_deriv credit credit_nonneg)

theorem short_of_positive_drift (hb : A base N ≤ 1 / 80) (hs : samples N z)
    (k : ℕ) (h : drift N z k < drift N z (k + 1)) :
    first (2 * dyadicConfBase N k) - lastCap (dyadicConfBase N k) ≤ 1 := by
  let L := dyadicConfBase N k
  have hp : 0 < L := dyadicConfBase_pos (NeZero.pos N) k
  have h₀ := dyadic_start hb k
  obtain ⟨h₁,h₂,_⟩ := ascent hp h₀
  have ha := (first_pos hp).trans_le h₁
  have he : lowerClock (first L) ≤ lowerClock (lastCap L) :=
    sub_nonneg.mp (credit_nonneg hp h₀)
  rw [time_identity hs,time_identity hs,successor,Nat.cast_succ] at h
  have hh : lowerClock (first (2*L)) - lowerClock (lastCap L) < speed := by
    change lowerClock (first N) + k * speed - lowerClock (first L) <
      lowerClock (first N) + (k + 1 : ℝ) * speed - lowerClock (first (2 * L)) at h
    linarith only [he,h]
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun t ↦ t / (t + logWeight)) h₂
    (fun _ hu ↦ (time_deriv (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu ↦ time_deriv (ha.trans hu.1))
  have hu := faithfulOneLoopSlope_le_window su2F rfl
  have hv : speed ≤ 13/100 := by
    unfold speed
    have hx := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
    linarith only [hu,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hx]
  have hw : logWeight ≤ base := by unfold logWeight; linarith only [hu]
  have hw' := hw.trans (((least hp).1.1.trans h₁).trans ht.1.le)
  have hl : (1:ℝ)/2 ≤ t / (t + logWeight) := by
    apply (le_div_iff₀ (add_pos (ha.trans ht.1) coefficients.1)).mpr
    linarith only [hw']
  rw [ht',le_div_iff₀ (sub_pos.mpr h₂)] at hl
  change first (2*L) - lastCap L ≤ 1
  linarith only [hl,hh,hv]

/-- The exact square balance with the nonlinear response on root 1871's
last ascent. The error is summable over ascents of positive drift. -/
theorem signed_square_on_crossings (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ᶠ k : ℕ in atTop,
      let L := dyadicConfBase N k
      let a := lastCap L
      let b := first (2 * L)
      drift N z k < drift N z (k+1) →
      |(∫ t in a..b, nonlinear (2*L) k t ^ 2) +
        (∫ t in a..b, mixedVariance (2*L) t) -
          rise * (2 * HA b (2*L) - FA a (2*L))| ≤ e k := by
  refine ⟨_,square_errors_summable N,?_⟩
  filter_upwards [radius_fits N (NeZero.pos N)] with k hk
  intro L a b hd
  have hp : 0 < L := dyadicConfBase_pos (NeZero.pos N) k
  have hv : 2 * (2*L) ≤ 2 ^ k * (4*N) := by
    unfold L dyadicConfBase
    exact le_of_eq (by ring)
  obtain ⟨h₁,h₂,_⟩ := ascent hp (dyadic_start hb k)
  have ha : base ≤ lastCap L := (least hp).1.1.trans h₁
  have he := (square_integral_error (2*L) k (4*N) (by omega : 2 ≤ 2*L)
    (hk.trans (show L ≤ 2*L by omega)) hv ha h₂.le).2
  have hl := short_of_positive_drift N z hb hs k hd
  have h : (∫ t in a..b, (S t (2*L))^2) + (∫ t in a..b, mixedVariance (2*L) t) =
      rise * (2 * HA b (2*L) - FA a (2*L)) := (first_ascent_balance N hb k).1
  rw [← h,add_sub_add_right_eq_sub]
  refine he.trans (mul_le_of_le_one_right ?_ hl)
  unfold squareError traceError
  positivity

private theorem common_increment {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hab : a ≤ b) (hs : b - a ≤ 1) (ht : 5 / ε ≤ a) (L : ℕ) :
    commonAction L b - commonAction L a ≤ ε * boxVolume L / a := by
  have hb := ha.trans_le hab
  have h₁ := (div_le_iff₀ hε).mp (ht.trans hab)
  have h₂ : 9 * (b-a) ≤ 2 * ε * b := by linarith only [h₁,hs]
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ boxVolume L by unfold boxVolume; positivity)
  unfold commonAction
  field_simp
  linarith only [h₃]

/-- On the actual ascents that increase the drift, at arbitrarily small
relative cost in units V/a, bound the square of the signed nonlinear
response and the positive fluctuation integral simultaneously. The
absolute error is summable. The ultraviolet threshold depends on ε. -/
theorem rising_square_saving (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∃ e : ℕ → ℝ, 0 < T ∧ Summable e ∧ ∀ᶠ k : ℕ in atTop,
      let L := dyadicConfBase N k
      let a := lastCap L
      let b := first (2 * L)
      drift N z k < drift N z (k+1) → T ≤ a →
        (∫ t in a..b, nonlinear (2*L) k t ^ 2) +
          (∫ t in a..b, mixedVariance (2*L) t) ≤
            ε * boxVolume (2*L) / a + e k := by
  obtain ⟨T,R,hT,h⟩ := simultaneous_centering hε
  obtain ⟨e,he,hh⟩ := signed_square_on_crossings N z hb hs
  refine ⟨max T (5 / ε),e,by positivity,he,?_⟩
  filter_upwards [hh,eventually_ge_atTop R] with k hk hR
  intro L a b hd ht
  have hp : 0 < L := dyadicConfBase_pos (NeZero.pos N) k
  have hl : k < L := Nat.lt_two_pow_self.trans_le
    (Nat.le_mul_of_pos_right _ (NeZero.pos N))
  have hr : R ≤ 2 * L := by omega
  have heven : Even (2*L) := ⟨L,by omega⟩
  have hab : a ≤ b := (ascent hp (dyadic_start hb k)).2.1.le
  have ht₁ : T ≤ a := (le_max_left _ _).trans ht
  have ht₂ : 5 / ε ≤ a := (le_max_right _ _).trans ht
  have ha := hT.trans_le ht₁
  have hu := (abs_le.mp (h _ hr heven b (ht₁.trans hab)).1).2
  have hv := (abs_le.mp (h _ hr heven a ht₁).2).1
  have hc := common_increment hε ha hab (short_of_positive_drift N z hb hs k hd) ht₂ (2*L)
  have hdv := div_le_div_of_nonneg_left
    (show 0 ≤ ε * boxVolume (2*L) by unfold boxVolume; positivity) ha hab
  have hloss : 2 * HA b (2*L) - FA a (2*L) ≤ 3 * (ε * boxVolume (2*L) / a) := by
    linarith only [hu,hv,hc,hdv]
  have hprice : rise * (2 * HA b (2*L) - FA a (2*L)) ≤ ε * boxVolume (2*L) / a := by
    have hmul := mul_le_mul_of_nonneg_left hloss (sub_pos.mpr cap_lt).le
    have hx : 0 ≤ ε * boxVolume (2*L) / a := by unfold boxVolume; positivity
    unfold cap at hmul ⊢
    linarith only [hmul,hx]
  exact (sub_le_iff_le_add'.mp (abs_le.mp (hk hd)).2).trans
    (add_le_add hprice le_rfl)

end Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D
