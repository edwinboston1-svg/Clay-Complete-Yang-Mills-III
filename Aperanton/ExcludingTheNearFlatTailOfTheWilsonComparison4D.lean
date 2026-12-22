import Aperanton.StraightWilsonConstraintsAsAMixedPlaquetteSpinIntegral4D
import Aperanton.SU2WilsonVariance4D
import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D

/-!
# Weight of the fields nearest the Wilson maximum

Use the action-variance lower bound at positive coupling to compare the
partition functions at two couplings. The second coupling may be taken
in the interval with six times the index. This puts both partition
functions within the range of the straight winding estimates.

Remove the low-cost tail by increasing the coupling. Remove the high-cost
tail by the axial loss bound at a smaller coupling. Both estimates apply
to the original Wilson integral and to the three-frame integral uniformly
over the indicated intervals. All costs here are sums over plaquettes.
-/

noncomputable section

open MeasureTheory Filter Finset Topology Set
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Klitys
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.SU2RotationVariance
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D (loss)
open Aperanton.StraightWilsonConstraintsAsAMixedPlaquetteSpinIntegral4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

namespace Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D

local notation "G" => SU2Group

theorem rates : 0 < speed ∧ speed ≤ 187 / 1000 ∧ 0 < logWeight ∧
    logWeight ≤ faithfulOneLoopSlope su2F := by
  have hp := faithfulOneLoopSlope_pos su2F
  have he := faithfulOneLoopSlope_le_window su2F rfl
  unfold speed logWeight
  refine ⟨mul_pos hp (Real.log_pos (by norm_num)), ?_, by positivity, ?_⟩
  · linarith only [he, hp, mul_lt_mul_of_pos_left Real.log_two_lt_d9 hp]
  · linarith only [hp]

theorem band_limits {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    187 / 1000 + j * speed ≤ t ∧ t ≤ 187 / 1000 + 2 * speed * (j + 1) := by
  obtain ⟨ha, -, -, hl⟩ := rates
  have bound (i : ℕ) : target (reference i) ≤ reference i + 2 * speed := by
    have h : speed * logWeight / reference i ≤ speed :=
      (div_le_iff₀ (reference_pos i)).mpr
        (mul_le_mul_of_nonneg_left (hl.trans (reference_floor i)) ha.le)
    rw [target_eq]
    linarith only [h]
  have hu (i : ℕ) : reference i ≤ 187 / 1000 + 2 * speed * i := by
    induction i with
    | zero => simp [reference]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, bound i, interval_strict i]
  have h₁ := (reference_linear (j+1)).trans ht.1
  rw [Nat.cast_succ] at h₁
  constructor
  · linarith only [ha, h₁]
  · linarith only [ht.2, bound j, hu j]

theorem shifted_band {j : ℕ} {t : ℝ} (ht : t ∈ band j) (ht' : 2 ≤ t) :
    ∃ u ∈ band (6 * j), 2 * t ≤ u ∧ u ≤ 12 * t := by
  have hu : reference (6 * j + 1) ∈ band (6 * j) := ⟨le_rfl, (interval_strict _).le⟩
  refine ⟨_, hu, ?_⟩
  obtain ⟨h₁, h₂⟩ := band_limits ht
  obtain ⟨h₃, h₄⟩ := band_limits hu
  push_cast at h₃ h₄
  constructor <;> linarith only [rates.2.1, h₁, h₂, h₃, h₄, ht']

section Weights

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N

def ceiling (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] := 2 * (Fintype.card (Plaquette4D N) : ℝ)

theorem mean_ceiling (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    mean N t ≤ ceiling N :=
  Aperanton.WeakCouplingFloor4D.ymExpect4D_plaqSum_le_max cs
    (fun g ↦ (abs_le.mp (su2_abs_charPlaq_le_two g)).2) t N

theorem tilted_pressure :
    ∃ b : ℝ, 2 ≤ b ∧ ∀ t u : ℝ, b ≤ t → 2 * t ≤ u →
      ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) →
        logZ N u - logZ N t ≤ (u - t) * ceiling N - sites N / 1536 := by
  obtain ⟨b, hb, hp⟩ := su2_tangent_separation
  refine ⟨max 2 b, le_max_left _ _, ?_⟩
  intro t u ht hu N _ hn
  have ht' : 0 < t := by linarith only [(le_max_left _ _).trans ht]
  have hh : 0 < u - t := by linarith
  have hu' : 0 < u := by linarith
  have he := (hp t (u - t) ((le_max_right _ _).trans ht) hh N hn).2
  unfold penalty at he
  rw [show t + (u - t) = u by ring] at he
  have hv : 0 ≤ sites N := by unfold sites; positivity
  have hp' : sites N / 1536 ≤ sites N / (192 * u ^ 2) / 2 * (u - t) ^ 2 := by
    have hs : u ^ 2 ≤ 4 * (u - t) ^ 2 := by nlinarith
    field_simp
    linarith only [hs, mul_le_mul_of_nonneg_left hs hv]
  linarith only [he, hp', mul_le_mul_of_nonneg_left (mean_ceiling N u) hh.le]

theorem winding_precision {j : ℕ} (hj : 120 ≤ j) :
    Fintype.card (Link4D N) * loss j ≤ sites N / 16384 := by
  have hj' : (120 : ℝ) ≤ j := by exact_mod_cast hj
  have h : 131072 ≤ Real.exp (10 * j) := by
    have h₀ : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h₁ := pow_le_pow_left₀ (by norm_num) h₀ 17
    rw [← Real.exp_nat_mul] at h₁
    exact le_trans (by norm_num) (h₁.trans (Real.exp_le_exp.mpr (by norm_num; linarith)))
  rw [sites, card_site4D, card_link4D, loss, neg_mul, Real.exp_neg]
  push_cast
  have h' : (Real.exp (10 * j))⁻¹ ≤ 1 / 131072 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  have h'' : 0 ≤ (∏ i, (N i : ℝ)) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h' h'']

end Weights

section Truncation

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

def partition (μ : Measure Y) (f : Y → ℝ) (t : ℝ) := ∫ x, Real.exp (t * f x) ∂μ

def part (μ : Measure Y) (f : Y → ℝ) (t : ℝ) (E : Set Y) :=
  ∫ x in E, Real.exp (t * f x) ∂μ

theorem exp_int {f : Y → ℝ} (hf : Continuous f) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * f x)) μ :=
  (continuous_const.mul hf).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Tilting on a set only needs a pointwise bound there. -/
theorem tilted_set {f : Y → ℝ} (hf : Continuous f) {E : Set Y} (hE : MeasurableSet E)
    {t u a b : ℝ} (ht : 0 < partition μ f t) (hu : 0 < partition μ f u)
    (he : ∀ x ∈ E, (t - u) * f x ≤ a)
    (hp : Real.log (partition μ f u) - Real.log (partition μ f t) ≤ b - a) :
    part μ f t E ≤ Real.exp b * partition μ f t := by
  calc
    _ ≤ ∫ x in E, Real.exp a * Real.exp (u * f x) ∂μ := by
      refine setIntegral_mono_on (exp_int hf t).integrableOn
        ((exp_int hf u).const_mul _).integrableOn hE ?_
      intro x hx
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [he x hx]
    _ ≤ ∫ x, Real.exp a * Real.exp (u * f x) ∂μ :=
      setIntegral_le_integral ((exp_int hf u).const_mul _)
        (Eventually.of_forall fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    _ = Real.exp a * partition μ f u := integral_const_mul _ _
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hu) (mul_pos (Real.exp_pos _) ht),
        Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_mul (Real.exp_pos _).ne' ht.ne',
        Real.log_exp, Real.log_exp]
      linarith only [hp]

theorem log_cost {f : Y → ℝ} (hf : Continuous f) {E : Set Y} (hE : MeasurableSet E)
    {t ε : ℝ} (ht : 0 < partition μ f t) (he : ε ≤ 1 / 2)
    (h : part μ f t E ≤ ε * partition μ f t) :
    0 < part μ f t Eᶜ ∧
      Real.log (partition μ f t) - Real.log (part μ f t Eᶜ) ∈ Icc 0 (2 * ε) := by
  have hs : part μ f t E + part μ f t Eᶜ = partition μ f t :=
    integral_add_compl hE (exp_int hf t)
  have hp : partition μ f t / 2 ≤ part μ f t Eᶜ := by
    linarith only [hs, h, mul_le_mul_of_nonneg_right he ht.le]
  have hq : 0 < part μ f t Eᶜ := (half_pos ht).trans_le hp
  have hn : 0 ≤ part μ f t E := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨hq, sub_nonneg.mpr (Real.log_le_log hq (by linarith only [hs, hn])), ?_⟩
  rw [← Real.log_div ht.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ht hq)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (hn.trans h) ht
  linarith only [hs, h, mul_le_mul_of_nonneg_left hp hε]

end Truncation

section Application

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N

def score (U : X) := plaqSum chi U

def frameScore (g : X) := score (gradient (static g))

theorem score_cont : Continuous (score (N := N)) := continuous_plaqSum cs

theorem frame_cont : Continuous (frameScore (N := N)) :=
  score_cont.comp (gradient_cont.comp static_cont)

theorem score_cost (g : X) : ceiling N - frameScore g = cost g := by
  have he := spinWeight_cost 1 g
  rw [spinWeight_eq] at he
  change Real.exp (1 * frameScore g) = _ at he
  rw [Real.exp_eq_exp, one_mul, one_mul] at he
  unfold ceiling
  linarith only [he]

theorem spin_partition (t : ℝ) : partition Ω frameScore t = spinZ N t := by
  unfold spinZ
  simp_rw [spinWeight_eq]
  rfl

def nearFlat (f : X → ℝ) (t : ℝ) : Set X :=
  {x | t * (ceiling N - f x) ≤ sites N / 65536}

theorem nearFlat_frame (t : ℝ) :
    nearFlat (N := N) frameScore t = {g | t * cost g ≤ sites N / 65536} := by
  ext g
  simp only [nearFlat, Set.mem_ofPred_eq, score_cost]

theorem nearFlat_measurable {f : X → ℝ} (hf : Continuous f) (t : ℝ) :
    MeasurableSet (nearFlat f t) :=
  (isClosed_le (continuous_const.mul (continuous_const.sub hf)) continuous_const).measurableSet

def tailBound (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] := Real.exp (-sites N / 4096)

theorem tail_of_tilt {f : X → ℝ} (hf : Continuous f)
    {t u : ℝ} (ht : 0 < t) (htu : 2 * t ≤ u) (hut : u ≤ 12 * t)
    (h₁ : 0 < partition Ω f t) (h₂ : 0 < partition Ω f u)
    (hz : logZ N u - logZ N t ≤ (u - t) * ceiling N - sites N / 1536)
    (h₃ : logZ N t - Real.log (partition Ω f t) ≤ sites N / 16384)
    (h₄ : Real.log (partition Ω f u) - logZ N u ≤ sites N / 16384) :
    part Ω f t (nearFlat f t) ≤ tailBound N * partition Ω f t := by
  have hv : 0 ≤ sites N := by unfold sites; positivity
  refine tilted_set hf (nearFlat_measurable hf t) (a := sites N / 4096 - (u - t) * ceiling N)
    h₁ h₂ ?_ ?_
  · intro x hx
    change t * (ceiling N - f x) ≤ sites N / 65536 at hx
    by_cases he : 0 ≤ ceiling N - f x
    · linarith only [mul_le_mul_of_nonneg_right hut he, hx, hv]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u - t by linarith)
        (le_of_not_ge he), hv]
  · linarith only [h₃, h₄, hz, hv]

theorem both_tails :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) →
      part (linkHaar4D G N) score t (nearFlat score t) ≤
        tailBound N * wilsonPartition4D G chi t N ∧
      part (linkHaar4D G N) frameScore t {g | t * cost g ≤ sites N / 65536} ≤
        tailBound N * spinZ N t := by
  obtain ⟨b, hb, hp⟩ := tilted_pressure
  have hg : Tendsto (fun j : ℕ ↦ speed * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop rates.1
  filter_upwards [eventually_ge_atTop 120, hg.eventually (eventually_ge_atTop b)]
    with j hj hb'
  intro t ht N _ hn
  have hbt := hb'.trans (band_floor ht)
  have ht' : 2 ≤ t := hb.trans hbt
  have ht₀ : 0 < t := by linarith
  obtain ⟨u, hu, htu, hut⟩ := shifted_band ht ht'
  have hn' (i : Fin 4) : 8192 * j ^ 2 ≤ N i := by
    exact le_trans (by nlinarith) (hn i)
  have hz := hp t u hbt htu N (fun i ↦ le_trans (by nlinarith) (hn' i))
  have hv : 0 ≤ sites N / 16384 := by unfold sites; positivity
  constructor
  · apply tail_of_tilt score_cont ht₀ htu hut (wilsonPartition4D_pos G cs t N)
      (wilsonPartition4D_pos G cs u N) hz
    all_goals exact (sub_self _).le.trans hv
  · rw [← nearFlat_frame, ← spin_partition]
    refine tail_of_tilt frame_cont ht₀ htu hut ?_ ?_ hz ?_ ?_
    · rw [spin_partition]; exact spinZ_pos _
    · rw [spin_partition]; exact spinZ_pos _
    · rw [spin_partition]
      exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans
        ((spinZ_log hj ht hn').trans (winding_precision hj)))
    · rw [spin_partition]
      have hk : 120 ≤ 6 * j := by omega
      exact (le_abs_self _).trans ((spinZ_log hk hu hn).trans (winding_precision hk))

end Application

section HighTail

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N
local notation "LC" => Aperanton.SignedWilson.loss su2F

open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
  (half_loss siteCost)

theorem smaller_band {j : ℕ} {t : ℝ} (ht : t ∈ band j) (ht' : 4 ≤ t) :
    ∃ u ∈ band (j / 8), t / 16 ≤ u ∧ u ≤ t / 2 := by
  have h := interval_strict (j / 8)
  have hu : reference (j / 8 + 1) ∈ band (j / 8) := ⟨le_rfl, h.le⟩
  refine ⟨_, hu, ?_⟩
  obtain ⟨h₁, h₂⟩ := band_limits ht
  have h₃ := reference_linear (j / 8 + 1)
  rw [Nat.cast_succ] at h₃
  have h₄ := (band_limits hu).2
  have hl : 8 * ((j / 8 : ℕ) : ℝ) ≤ j := by exact_mod_cast (show 8 * (j / 8) ≤ j by omega)
  have hr : (j : ℝ) + 1 ≤ 8 * (((j / 8 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show j + 1 ≤ 8 * (j / 8 + 1) by omega)
  constructor
  · linarith only [h₂, h₃, mul_le_mul_of_nonneg_right hr rates.1.le]
  · linarith only [h₁, h₄, ht', rates.2.1, mul_le_mul_of_nonneg_right hl rates.1.le]

theorem fractional_pressure {t u : ℝ} (ht : 0 < t) (hn : t ≤ N 3) (hu : t / 16 ≤ u) :
    logZ N u - logZ N t ≤ (u - t) * ceiling N + 160 * sites N := by
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ t) :
      LC N x - LC N (x / 2) ≤ sites N * siteCost := half_loss hx (hx'.trans hn)
  have h₁ := h t ht.le le_rfl
  have h₂ := h (t / 2) (by positivity) (by linarith)
  have h₃ := h (t / 2 / 2) (by positivity) (by linarith)
  have h₄ := h (t / 2 / 2 / 2) (by positivity) (by linarith)
  have hm := Aperanton.SignedWilson.loss_mono su2F N
    (show t / 2 / 2 / 2 / 2 ≤ u by linarith)
  have hc : siteCost ≤ 40 := by
    have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 50) (by norm_num : (50 : ℝ) ≤ 2 ^ 6)
    rw [Real.log_pow] at h'
    norm_num at h'
    unfold siteCost
    linarith only [h', Real.log_two_lt_d9]
  have hv : 0 ≤ sites N := by unfold sites; positivity
  have hh : LC N t - LC N u ≤ 160 * sites N := by
    linarith only [h₁, h₂, h₃, h₄, hm, mul_le_mul_of_nonneg_left hc hv]
  have he (x : ℝ) : LC N x = x * ceiling N - logZ N x := by
    unfold Aperanton.SignedWilson.loss
    have hd : (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) = 2 := by
      change ((2 : ℕ) : ℝ) = 2
      norm_num
    rw [hd]
    rfl
  rw [he, he] at hh
  linarith only [hh]

def highCost (f : X → ℝ) (t : ℝ) : Set X := {x | 384 * sites N ≤ t * (ceiling N - f x)}

theorem highCost_measurable {f : X → ℝ} (hf : Continuous f) (t : ℝ) :
    MeasurableSet (highCost f t) :=
  (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub hf))).measurableSet

theorem high_of_tilt {f : X → ℝ} (hf : Continuous f) {t u : ℝ}
    (ht : 0 < t) (hu : u ≤ t / 2) (h₁ : 0 < partition Ω f t) (h₂ : 0 < partition Ω f u)
    (hz : logZ N u - logZ N t ≤ (u - t) * ceiling N + 160 * sites N)
    (h₃ : logZ N t - Real.log (partition Ω f t) ≤ sites N / 16384)
    (h₄ : Real.log (partition Ω f u) - logZ N u ≤ sites N / 16384) :
    part Ω f t (highCost f t) ≤ Real.exp (-31 * sites N) * partition Ω f t := by
  have hv : 0 ≤ sites N := by unfold sites; positivity
  refine tilted_set hf (highCost_measurable hf t) (a := (t - u) * ceiling N - 192 * sites N)
    h₁ h₂ ?_ ?_
  · intro x hx
    change 384 * sites N ≤ t * (ceiling N - f x) at hx
    have he : 0 ≤ ceiling N - f x := nonneg_of_mul_nonneg_right (by linarith only [hx, hv]) ht
    linarith only [mul_le_mul_of_nonneg_right hu he, hx]
  · linarith only [h₃, h₄, hz, hv]

theorem both_high :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) →
      part (linkHaar4D G N) score t (highCost score t) ≤
        Real.exp (-31 * sites N) * wilsonPartition4D G chi t N ∧
      part (linkHaar4D G N) frameScore t (highCost frameScore t) ≤
        Real.exp (-31 * sites N) * spinZ N t := by
  have hg : Tendsto (fun j : ℕ ↦ speed * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop rates.1
  filter_upwards [eventually_ge_atTop 960, hg.eventually (eventually_ge_atTop 4)]
    with j hj hb'
  intro t ht N _ hn
  have hbt := hb'.trans (band_floor ht)
  have ht₀ : 0 < t := by linarith
  have hj' : 120 ≤ j := by omega
  obtain ⟨u, hu, htu, hut⟩ := smaller_band ht hbt
  have hn' (i : Fin 4) : 8192 * j ^ 2 ≤ N i :=
    le_trans (by nlinarith) (hn i)
  have h₃ : (j : ℝ) ≤ N 3 := by exact_mod_cast (show j ≤ N 3 by nlinarith [hn' 3])
  have hz := fractional_pressure ht₀ (show t ≤ N 3 by linarith [(band_bound hj' ht).2]) htu
  have hv : 0 ≤ sites N / 16384 := by unfold sites; positivity
  constructor
  · apply high_of_tilt score_cont ht₀ hut (wilsonPartition4D_pos G cs t N)
      (wilsonPartition4D_pos G cs u N) hz
    all_goals exact (sub_self _).le.trans hv
  · rw [← spin_partition]
    refine high_of_tilt frame_cont ht₀ hut ?_ ?_ hz ?_ ?_
    · rw [spin_partition]; exact spinZ_pos _
    · rw [spin_partition]; exact spinZ_pos _
    · rw [spin_partition]
      exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans
        ((spinZ_log hj' ht hn').trans (winding_precision hj')))
    · rw [spin_partition]
      have hk : 120 ≤ j / 8 := by omega
      have hk' (i : Fin 4) : 8192 * (j / 8) ^ 2 ≤ N i :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)) (hn' i)
      exact (le_abs_self _).trans ((spinZ_log hk hu hk').trans (winding_precision hk))

end HighTail

section Middle

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N

def bulkSet (f : X → ℝ) (t : ℝ) := (nearFlat f t ∪ highCost f t)ᶜ

theorem bulk_iff (f : X → ℝ) (t : ℝ) (x : X) :
    x ∈ bulkSet f t ↔ sites N / 65536 < t * (ceiling N - f x) ∧
      t * (ceiling N - f x) < 384 * sites N := by
  simp only [bulkSet, nearFlat, highCost, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le]

theorem bulk_frame (t : ℝ) (g : X) :
    g ∈ bulkSet frameScore t ↔ sites N / 65536 < t * cost g ∧ t * cost g < 384 * sites N := by
  rw [bulk_iff, score_cost]

theorem bulk_log {f : X → ℝ} (hf : Continuous f) {t : ℝ}
    (hz : 0 < partition Ω f t) (hp : 2 * tailBound N ≤ 1 / 2)
    (hl : part Ω f t (nearFlat f t) ≤ tailBound N * partition Ω f t)
    (hu : part Ω f t (highCost f t) ≤ Real.exp (-31 * sites N) * partition Ω f t) :
    0 < part Ω f t (bulkSet f t) ∧
      Real.log (partition Ω f t) - Real.log (part Ω f t (bulkSet f t)) ∈
        Icc 0 (2 * (2 * tailBound N)) := by
  have hv : 0 < sites N := by
    unfold sites
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hd : Disjoint (nearFlat f t) (highCost f t) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change t * (ceiling N - f x) ≤ sites N / 65536 at hx
    change 384 * sites N ≤ t * (ceiling N - f x) at hy
    linarith only [hx, hy, hv]
  apply log_cost hf ((nearFlat_measurable hf t).union (highCost_measurable hf t)) hz hp
  have he : Real.exp (-31 * sites N) ≤ tailBound N :=
    Real.exp_le_exp.mpr (by linarith only [hv])
  have hs : part Ω f t (nearFlat f t ∪ highCost f t) =
      part Ω f t (nearFlat f t) + part Ω f t (highCost f t) :=
    setIntegral_union hd (highCost_measurable hf t)
      (exp_int hf t).integrableOn (exp_int hf t).integrableOn
  linarith only [hs, hl, hu, mul_le_mul_of_nonneg_right he hz.le]

end Middle

section Comparison

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

def trimmed (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  part (linkHaar4D G N) frameScore t (bulkSet frameScore t)

def trimmedComparison (t : ℝ) (j : ℕ) :=
  2 * Real.log (trimmed (boxHalf4D (L j)) t) -
    Real.log (trimmed (boxFull4D (L j)) t)

theorem long_side {j : ℕ} (hj : 120 ≤ j) : 8192 * (6 * j) ^ 2 ≤ L j := by
  refine le_trans ?_ (Nat.le_mul_of_pos_right (2 ^ j) (NeZero.pos M))
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih, hj]

theorem tail_small {j : ℕ} (hj : 120 ≤ j) {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (hn : ∀ i, 8192 * (6 * j) ^ 2 ≤ N i) :
    2 * tailBound N ≤ Real.exp (-10 * j) ∧ Real.exp (-10 * j) ≤ 1 / 2 := by
  have hinj : Function.Injective (fun x : ZMod (N 0) ↦
      Function.update (0 : Site4D N) (0 : Fin 4) x) := by
    intro x y h
    simpa using congrFun h 0
  have hv := Fintype.card_le_of_injective _ hinj
  rw [ZMod.card] at hv
  have he : 81920 * j ≤ Fintype.card (Site4D N) :=
    le_trans (by nlinarith) ((hn 0).trans hv)
  have he' : 81920 * (j : ℝ) ≤ sites N := by unfold sites; exact_mod_cast he
  have hj' : (120 : ℝ) ≤ j := by exact_mod_cast hj
  have hu : tailBound N ≤ Real.exp (-10 * j) ^ 2 := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [he'])
  suffices hv' : Real.exp (-10 * j) ≤ 1 / 2 by
    exact ⟨by nlinarith only [hu, mul_le_mul_of_nonneg_left hv' (Real.exp_pos (-10 * j)).le], hv'⟩
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [Real.add_one_le_exp (10 * j), hj']

theorem trimming :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) → 0 < trimmed N t ∧
      Real.log (spinZ N t) - Real.log (trimmed N t) ∈ Icc 0 (loss j) := by
  filter_upwards [both_tails, both_high, eventually_ge_atTop 120] with j h h' hj
  intro t ht N _ hn
  have hh := (h t ht N hn).2
  have hu := (h' t ht N hn).2
  rw [← nearFlat_frame, ← spin_partition] at hh
  rw [← spin_partition] at hu
  have hz := spinZ_pos (N := N) t
  rw [← spin_partition] at hz
  obtain ⟨hp, he⟩ := tail_small hj hn
  obtain ⟨hpos, h₁, h₂⟩ := bulk_log frame_cont hz (hp.trans he) hh hu
  rw [← spin_partition]
  exact ⟨hpos, h₁, h₂.trans (mul_le_mul_of_nonneg_left hp (by norm_num))⟩

theorem signed_trim :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      |trimmedComparison M t j - A t (L j)| ≤
        Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D.price M j + 2 * loss j := by
  filter_upwards [trimming, eventually_ge_atTop 120] with j h hj
  intro t ht
  have hl := long_side M hj
  have hd := hl.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have h₁ := (h t ht (boxHalf4D (L j)) (by
    intro i
    fin_cases i
    · exact hl
    all_goals exact hd)).2
  have h₂ := (h t ht (boxFull4D (L j)) (by intro i; fin_cases i <;> exact hd)).2
  have h₃ := abs_le.mp (spin_error M hj ht)
  unfold spinComparison at h₃
  rw [trimmedComparison, abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem low_of_trimmed :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j, trimmedComparison M t j ≤ 1 / 50 →
      lowTrace M j t ≤ 1 + 1 / 94 := by
  have he := (matrixError_summable M).tendsto_atTop_zero
  have hp := (Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D.price_summable
    M).tendsto_atTop_zero
  have hl : Tendsto loss atTop (𝓝 0) := by
    have h := Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-10 : ℝ) < 0)
    apply Summable.tendsto_atTop_zero
    convert h.mul_left (2 : ℝ) using 1
    funext j
    simp only [loss, mul_comm (-10 : ℝ)]
  filter_upwards [signed_trim M, eventually_ge_atTop 120,
    he.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
    hp.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
    hl.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with j h hj e p r
  intro t ht hc
  apply Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D.low_of_purity M hj ht e
  linarith only [Real.add_one_le_exp (-A t (L j)), (abs_le.mp (h t ht)).1, p, r, hc]

end Comparison

end Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
