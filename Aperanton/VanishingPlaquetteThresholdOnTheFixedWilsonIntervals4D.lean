import Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
import Aperanton.SparseWilsonResponse4D
import Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D

/-!
# A vanishing plaquette cutoff on the fixed SU(2) Wilson intervals

For any fixed polynomial radius and desired exponential rate, the
plaquette threshold may decrease like log(j)/j. The number of exceptional
plaquettes allowed per ball is sublinear in j. The bounds on the omitted
Wilson mass hold simultaneously for the two boxes and all even sides up
to B times 2^j, uniformly over the whole reference interval.

The fixed-side question for the signed comparison of retained integrals
is stated separately from the error incurred by restricting each integral.
-/

noncomputable section

open Filter Set Topology
open Aperanton.LatticeGaugeModel4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.SparseWilson (radius cap escape)
open Aperanton.CarrierSmallBallRate4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.OptimalFourDimSymBoxContraction4D Aperanton.OneColdBoxClusteringRate4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ClayYangMillsDefs

namespace Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

private lemma speed_bounds : 0 < speed ∧ speed ≤ 1 := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold speed
  refine ⟨mul_pos hc hl, ?_⟩
  linarith only [mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc,
    faithfulOneLoopSlope_le_window su2F rfl, hc]

def band (j : ℕ) := Icc (reference (j + 1)) (target (reference j))

theorem band_floor {j : ℕ} {β : ℝ} (hβ : β ∈ band j) : speed * j ≤ β := by
  have h := reference_linear (j + 1)
  rw [Nat.cast_succ] at h
  linarith only [h, hβ.1, speed_bounds.1]

/-- The integer p is arbitrary. All balls of radius j^(p+1) are covered. -/
def cutoff (p j : ℕ) : ℝ := 384 * ((p : ℝ) + 1) * Real.log j / (speed * j)

def allowance (p : ℕ) (q : ℝ) (j : ℕ) := cap (cutoff p j) speed (q + 1)

def tailCost (B : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  (2 * (B : ℝ)) ^ 4 * Real.exp (j * (-q))

theorem cutoff_zero (p : ℕ) : Tendsto (cutoff p) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ ↦ Real.log j / (j : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he : cutoff p = fun j : ℕ ↦
      (384 * ((p : ℝ) + 1) / speed) * (Real.log j / (j : ℝ)) := by
    funext j
    rw [cutoff, div_mul_div_comm]
  rw [he]
  simpa using h.const_mul (384 * ((p : ℝ) + 1) / speed)

theorem tailCost_summable (B : ℕ) {q : ℝ} (hq : 0 < q) : Summable (tailCost B q) :=
  (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hq)).mul_left _

private lemma cutoff_mul (p : ℕ) {j : ℕ} (hj : 0 < (j : ℝ)) :
    cutoff p j * (speed * j) = 384 * ((p : ℝ) + 1) * Real.log j :=
  div_mul_cancel₀ _ (mul_pos speed_bounds.1 hj).ne'

private lemma logs_grow :
    Tendsto (fun j : ℕ ↦ Real.log j) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem radius_lower (p : ℕ) :
    ∀ᶠ j in atTop, 0 < cutoff p j ∧ ∀ β ∈ band j, j ^ (p + 1) ≤ radius (cutoff p j) β := by
  filter_upwards [logs_grow.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0)] with j hl hj
  have hs := speed_bounds.1
  have he : 0 < cutoff p j := by unfold cutoff; positivity
  refine ⟨he, fun β hβ ↦ Nat.le_floor ?_⟩
  push_cast
  have hh := mul_le_mul_of_nonneg_left (band_floor hβ) he.le
  rw [cutoff_mul p hj] at hh
  have h : ((p + 1 : ℕ) : ℝ) * Real.log j ≤ cutoff p j * β / 384 := by
    push_cast
    linarith only [hh]
  have hx := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul, Real.exp_log hj] at hx
  exact hx

/-! ## Uniform entry into the Peierls estimate at the moving cutoff -/

private lemma rate_log {x ε : ℝ} (hx : 1 ≤ x) (he : 4 / x ≤ ε)
    (hc : (max 0 (carrierRateConst 2) + 1) * ((Nat.factorial 64 : ℝ) + 1) ≤ x) :
    Real.log ((max 0 (carrierRateConst 2) + 1) *
      (((Nat.factorial 64 : ℝ) / (ε / 4) ^ 64) + 1)) ≤ 65 * Real.log x := by
  have hx' : 0 < x := by linarith
  have he' : 0 < ε := lt_of_lt_of_le (by positivity) he
  have h₁ : (ε / 4)⁻¹ ≤ x := by
    rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < ε / 4)]
    linarith only [(div_le_iff₀ hx').mp he]
  have h₂ : (Nat.factorial 64 : ℝ) / (ε / 4) ^ 64 ≤ (Nat.factorial 64 : ℝ) * x ^ 64 := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 64) (by positivity)
  have h₃ := one_le_pow₀ hx (n := 64)
  have hm : (max 0 (carrierRateConst 2) + 1) *
      (((Nat.factorial 64 : ℝ) / (ε / 4) ^ 64) + 1) ≤ x ^ 65 := by
    calc
      _ ≤ (max 0 (carrierRateConst 2) + 1) * (((Nat.factorial 64 : ℝ) + 1) * x ^ 64) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [add_mul, one_mul]
        exact add_le_add h₂ h₃
      _ ≤ x ^ 65 := by
        rw [← mul_assoc, pow_succ' x 64]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h := Real.log_le_log (by positivity) hm
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem peierls_entry (p : ℕ) :
    ∀ᶠ j in atTop, slrpPeierlsBetaMin 2 (cutoff p j) 1 ≤ speed * j := by
  have hs := speed_bounds.1
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop
      ((max 0 (carrierRateConst 2) + 1) * ((Nat.factorial 64 : ℝ) + 1))),
    logs_grow.eventually (eventually_ge_atTop 1),
    (SparseWilson.grows hs).eventually (eventually_ge_atTop 1), radius_lower p]
    with j hj hc hl hb hp
  have hj' : 0 < (j : ℝ) := by linarith only [hj]
  have he := cutoff_mul p hj'
  have ht : 384 * Real.log j ≤ cutoff p j * (speed * j) := by
    rw [he]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) p)
      (show 0 ≤ Real.log j by linarith only [hl])]
  have hu : 4 / (j : ℝ) ≤ cutoff p j := by
    apply (div_le_iff₀ hj').mpr
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right speed_bounds.2 hj'.le)
      hp.1.le
    linarith only [ht, hl, hm]
  unfold slrpPeierlsBetaMin
  rw [max_self, one_pow, mul_one]
  refine max_le hb ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp.1]
  linarith only [rate_log hj hu hc, ht, hl]

/-- The exceptional count is eventually smaller than any fixed positive
fraction of j. In particular its exponential combinatorial cost is absorbed. -/
theorem allowance_sublinear (p : ℕ) {q : ℝ} (hq : 0 < q) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j in atTop, C * (allowance p q j : ℝ) ≤ (j : ℝ) := by
  let b := (4 * Real.log 2 + (q + 1)) * 96
  have hb : 0 < b := by
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    unfold b
    positivity
  filter_upwards [radius_lower p, logs_grow.eventually (eventually_ge_atTop (C * b)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 * C))]
    with j he hl hj
  have hj' : 0 < (j : ℝ) := by linarith only [hj, hC]
  have hp := mul_pos he.1 speed_bounds.1
  have h : (allowance p q j : ℝ) < b / (cutoff p j * speed) + 1 :=
    Nat.ceil_lt_add_one (div_pos hb hp).le
  have hs : C * (b / (cutoff p j * speed)) ≤ j / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hh := cutoff_mul p hj'
    have hl' := (mul_pos hC hb).le.trans hl
    linarith only [hh, hl, hl', mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hl']
  linarith only [mul_lt_mul_of_pos_left h hC, hs, hj]

theorem cost_absorption (p B : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, SparseWilson.bound B (allowance p q j) (q + 1) j ≤ tailCost B q j := by
  filter_upwards [allowance_sublinear p hq (by norm_num : (0 : ℝ) < 486)] with j hj
  have he : (486 : ℝ) ^ allowance p q j ≤ Real.exp j := by
    have h : (486 : ℝ) ≤ Real.exp 486 := by linarith only [Real.add_one_le_exp (486 : ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h (allowance p q j)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [hj]
  unfold SparseWilson.bound tailCost
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_)
    (by positivity)
  rw [← Real.exp_add]
  exact (congrArg Real.exp (by ring)).le

open Aperanton.DefectSlopeLocalShift4D

open Aperanton.SparseResponse (fixed_escape frozen frozen_cost pathLog)
open Aperanton.Klitys (plaqSum continuous_plaqSum)
open MeasureTheory

/-- One fixed event for the entire interval. Its radius is defined at the left
endpoint, so the domain of integration stays fixed when β varies. -/
def fixedRadius (p j : ℕ) := radius (cutoff p j) (reference (j + 1))

theorem fixedRadius_lower (p : ℕ) :
    ∀ᶠ j in atTop, j ^ (p + 1) ≤ fixedRadius p j := by
  filter_upwards [radius_lower p] with j hj
  exact hj.2 _ ⟨le_rfl, (interval_strict j).le⟩

/-- The same error bound holds all the way down from the largest candidate
side to the smallest even side. No coldness hypothesis is used. -/
theorem escape_all_even (p B : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ (L : ℕ) [NeZero L], Even L → L ≤ 2 ^ j * B →
      let ε := cutoff p j
      let k := allowance p q j
      escape su2F ε β (fixedRadius p j) k (boxHalf4D L) ≤ tailCost B q j ∧
      escape su2F ε β (fixedRadius p j) k (boxFull4D L) ≤ tailCost B q j := by
  filter_upwards [peierls_entry p, radius_lower p, cost_absorption p B hq] with j hp he hc
  intro β hβ L _ hL hmax
  obtain ⟨t, ht⟩ := hL
  have ht' : L = 2 * t := by omega
  have hf : ∀ μ, boxFull4D L μ = 2 * L := by intro μ; fin_cases μ <;> rfl
  have hh : ∀ μ, boxHalf4D L μ = 2 * boxHalf4D t μ := by
    intro μ
    rw [ht']
    fin_cases μ <;> rfl
  have hv := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hmax) 4
  have vh : Fintype.card (Site4D (boxHalf4D L)) ≤ (2 * (2 ^ j * B)) ^ 4 := by
    refine le_trans ?_ hv
    rw [card_site4D_half, mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have vf : Fintype.card (Site4D (boxFull4D L)) ≤ (2 * (2 ^ j * B)) ^ 4 := by
    refine le_trans ?_ hv
    rw [card_site4D_full, mul_pow]
    exact le_rfl
  have hy := band_floor (j := j) (β := reference (j + 1)) ⟨le_rfl, (interval_strict j).le⟩
  exact ⟨(fixed_escape su2F (q := q + 1) (boxHalf4D t) hh vh he.1 speed_bounds.1
    (hp.trans hy) hy hβ.1).trans hc,
    (fixed_escape su2F (q := q + 1) (fun _ ↦ L) hf vf he.1 speed_bounds.1
      (hp.trans hy) hy hβ.1).trans hc⟩

def restricted (p : ℕ) (q : ℝ) (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  frozen su2F (cutoff p j) (fixedRadius p j) (allowance p q j) N

def logTotal (p : ℕ) (q : ℝ) (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  pathLog (restricted p q j N) (plaqSum su2F.wilsonPlaq)

/-- The signed, unnormalized comparison of the restricted Wilson integrals. -/
def retained (p : ℕ) (q : ℝ) (j L : ℕ) [NeZero L] (β : ℝ) :=
  2 * logTotal p q j (boxHalf4D L) β - logTotal p q j (boxFull4D L) β

theorem logTotal_analytic (p : ℕ) (q : ℝ) (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (β : ℝ) :
    AnalyticAt ℝ (logTotal p q j N) β := by
  let X := (plaqSum su2F.wilsonPlaq : (Link4D N → SU2Group) → ℝ)
  have hx : Continuous X := continuous_plaqSum (continuous_charPlaq SU2Group su2FundRep)
  let ν := restricted p q j N
  have hν : IsFiniteMeasure ν := by
    unfold ν restricted frozen
    infer_instance
  have hi : ProbabilityTheory.integrableExpSet X ν = univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact (Real.continuous_exp.comp (continuous_const.mul hx)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change AnalyticAt ℝ (ProbabilityTheory.cgf X ν) β
  exact ProbabilityTheory.analyticAt_cgf (by rw [hi, interior_univ]; exact mem_univ _)

theorem retained_analytic (p : ℕ) (q : ℝ) (j L : ℕ) [NeZero L] (β : ℝ) :
    AnalyticAt ℝ (retained p q j L) β :=
  (analyticAt_const.mul (logTotal_analytic p q j (boxHalf4D L) β)).sub
    (logTotal_analytic p q j (boxFull4D L) β)

theorem uniform_signed_error (p B : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ (L : ℕ) [NeZero L], Even L → L ≤ 2 ^ j * B →
      NeZero (restricted p q j (boxHalf4D L)) ∧ NeZero (restricted p q j (boxFull4D L)) ∧
      |A β L - retained p q j L β| ≤ 4 * tailCost B q j := by
  filter_upwards [escape_all_even p B hq,
    (tailCost_summable B hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j h hd
  intro β hβ L _ hL hs
  obtain ⟨hh, hf⟩ := h β hβ L hL hs
  obtain ⟨ph, h₁, h₂⟩ := frozen_cost su2F hh hd.le
  obtain ⟨pf, h₃, h₄⟩ := frozen_cost su2F hf hd.le
  refine ⟨ph, pf, ?_⟩
  have hb : 0 ≤ β := (mul_nonneg speed_bounds.1.le (Nat.cast_nonneg _)).trans (band_floor hβ)
  change |swapDefect4D SU2Group su2F.wilsonPlaq β L - _| ≤ _
  rw [swapDefect4D_eq_logs su2F.wilsonPlaq hb, retained, logTotal, logTotal,
    restricted, restricted, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

/-- The quantifiers in the fixed-B question, with the actual Wilson defect. -/
def fixedBoxes : Prop := ∃ B : ℕ, ∀ᶠ j in atTop, intervalTest B j

/-- An unrestricted successful test gives a small retained comparison
at every sufficiently large multiple of the dyadic scale. -/
theorem amplification (p : ℕ) {q : ℝ} (hq : 0 < q) {B : ℕ}
    (hB : ∀ᶠ j in atTop, intervalTest B j) (k : ℕ) (M : ℕ) [NeZero M]
    (hM : 512 * (2 ^ k * B) ≤ M) :
    ∀ᶠ j in atTop, ∃ β ∈ band j,
      |retained p q j (2 ^ j * M) β| ≤ (1 / 2 : ℝ) ^ (2 ^ k) / 40 + 4 * tailCost M q j := by
  filter_upwards [hB, uniform_signed_error p M hq, eventually_ge_atTop 1] with j hj he hj1
  obtain ⟨L, hL, hs, β, hβ, ha⟩ := hj
  have hc : A β (16 * L) ≤ 1 / 80 :=
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth SU2Group su2FundRep β L ha
  have hn : 32 * (2 ^ k * (16 * L)) ≤ 2 ^ j * M := by
    calc
      _ ≤ 32 * (2 ^ k * (16 * (2 ^ j * B))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))
      _ = 2 ^ j * (512 * (2 ^ k * B)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hM
  have hd := forty_mul_swapDefect4D_le_of_far su2GaugeCarrier β (by omega) hc k hn
  have hp := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg β (2 ^ j * M)
  have hv : Even (2 ^ j * M) := by
    cases j with
    | zero => omega
    | succ i => exact ⟨2 ^ i * M, by ring⟩
  have h := abs_le.mp (he β hβ _ hv le_rfl).2.2
  refine ⟨β, hβ, abs_le.mpr ?_⟩
  constructor <;> linarith only [h.1, h.2, hp, hd]

/-- Arbitrarily small retained comparisons over all sufficiently large
fixed base sides. The start of the tail is allowed to depend on M. -/
theorem retained_small (p : ℕ) {q : ℝ} (hq : 0 < q) (hf : fixedBoxes)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ β ∈ band j,
      |retained p q j (2 ^ j * M) β| ≤ δ := by
  obtain ⟨B, hB⟩ := hf
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds (show 0 < 20 * δ by positivity))).exists
  have hk' : (1 / 2 : ℝ) ^ (2 ^ k) < 20 * δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.lt_two_pow_self : k < 2 ^ k).le) hk
  filter_upwards [eventually_ge_atTop (512 * (2 ^ k * B)), eventually_gt_atTop 0] with M hM hm
  let _ : NeZero M := ⟨hm.ne'⟩
  refine ⟨inferInstance, ?_⟩
  filter_upwards [amplification p hq hB k M hM,
    (tailCost_summable M hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (show 0 < δ / 8 by positivity))] with j hj hd
  obtain ⟨β, hβ, h⟩ := hj
  exact ⟨β, hβ, h.trans (by linarith only [hk', hd])⟩

/-- A one-sided comparison on just one fixed base side is sufficient.
The sign is important. The allowance is independent of B and j. -/
theorem fixedBoxes_of_retained (p : ℕ) {q : ℝ} (hq : 0 < q) (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ β ∈ band j, retained p q j (2 ^ j * M) β ≤ 1 / 46) :
    fixedBoxes := by
  refine ⟨M, ?_⟩
  filter_upwards [h, uniform_signed_error p M hq, eventually_ge_atTop 1,
    (tailCost_summable M hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with j hj he hj1 hd
  obtain ⟨β, hβ, h⟩ := hj
  have hv : Even (2 ^ j * M) := by
    cases j with
    | zero => omega
    | succ i => exact ⟨2 ^ i * M, by ring⟩
  have hb := (abs_le.mp (he β hβ _ hv le_rfl).2.2).2
  refine ⟨2 ^ j * M, NeZero.pos _, le_rfl, β, hβ, ?_⟩
  linarith only [h, hb, hd]

/-- Pointwise choices of coupling, one fixed spatial scale and a threshold
tending to zero. Both directions preserve the eventual quantifier. -/
theorem fixedBoxes_iff (p : ℕ) {q : ℝ} (hq : 0 < q) :
    fixedBoxes ↔ ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ β ∈ band j,
      retained p q j (2 ^ j * M) β ≤ 1 / 46 := by
  constructor
  · intro hf
    obtain ⟨M, hM, h⟩ := (retained_small p hq hf (by norm_num : (0 : ℝ) < 1 / 46)).exists
    refine ⟨M, hM, ?_⟩
    filter_upwards [h] with j hj
    obtain ⟨β, hb, ha⟩ := hj
    exact ⟨β, hb, (abs_le.mp ha).2⟩
  · rintro ⟨M, hM, h⟩
    exact fixedBoxes_of_retained p hq M h

theorem wall1_of_retained (p : ℕ) {q : ℝ} (hq : 0 < q) (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ β ∈ band j, retained p q j (2 ^ j * M) β ≤ 1 / 46) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D SU2Group su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  obtain ⟨B, hB⟩ := fixedBoxes_of_retained p hq M h
  exact wall1_of_eventual_interval_tests hB

end Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
