import Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
import Aperanton.DefectSlopeLocalShift4D

/-!
# A common interval for the action density of the two Wilson boxes

Select the coupling once on the prescribed interval by maximizing the
pressure of the half box minus a quadratic. The resulting linear term
centers both boxes. The full pressure is dominated by the doubled half
pressure at every shifted coupling. Thus only the signed comparison
at the chosen coupling enters the bound on deviations in the full box.

The same estimates hold for the site-frame description, with the
explicit straight-winding price. The common interval shrinks with the
side, and both omitted tails are bounded before taking the signed logs.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.SU2RotationVariance
open Aperanton.SU2StapledNormalizer4D (chi peak)
open Aperanton.Psychrotes Aperanton.SwapDefectEnlargement Aperanton.DefectSlopeLocalShift4D
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D (loss)
open Aperanton.StraightWilsonConstraintsAsAMixedPlaquetteSpinIntegral4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
open Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D

namespace Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D

local notation "G" => SU2Group
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

/-- One interior contact point gives both exponential moments.
The constant 96 leaves three eighths of the interval on each side. -/
theorem contact {z : ℝ → ℝ} {l u : ℝ} (h : l < u) (hc : Continuous z)
    (hlip : ∀ x y : ℝ, |z x - z y| ≤ 12 * |x - y|) :
    ∃ t ∈ Icc l u, ∃ a : ℝ, |a| ≤ 24 ∧ ∀ r : ℝ, |r| ≤ (u - l) / 4 →
      t + r ∈ Icc l u ∧
      z (t + r) - z t ≤ a * r + (96 / (u - l)) * r ^ 2 := by
  let m := (l + u) / 2
  let c := 96 / (u - l)
  have hc' : 0 < c := div_pos (by norm_num) (sub_pos.mpr h)
  have he : c * (u - l) = 96 := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  let φ := fun t ↦ z t - c * (t - m) ^ 2
  have hm : m ∈ Icc l u := by unfold m; constructor <;> linarith
  have hφ : Continuous φ :=
    hc.sub (continuous_const.mul ((continuous_id'.sub continuous_const).pow 2))
  obtain ⟨t, ht, htop⟩ := isCompact_Icc.exists_isMaxOn ⟨m, hm⟩ hφ.continuousOn
  have hnear : c * |t - m| ≤ 12 := by
    by_cases hz : t = m
    · rw [hz, sub_self, abs_zero, mul_zero]; norm_num
    have h₁ := htop hm
    change z m - c * (m - m) ^ 2 ≤ z t - c * (t - m) ^ 2 at h₁
    apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr hz))
    rw [mul_assoc, ← sq, sq_abs]
    linarith only [h₁, (abs_le.mp (hlip t m)).2]
  have hs : |t - m| ≤ (u - l) / 8 := by
    apply le_of_mul_le_mul_left _ hc'
    linarith only [he, hnear]
  refine ⟨t, ht, 2 * c * (t - m), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
    linarith only [hnear]
  intro r hr
  have ht' : t + r ∈ Icc l u := by
    rw [abs_le] at hs hr
    unfold m at hs
    constructor <;> linarith only [h, hs.1, hs.2, hr.1, hr.2]
  refine ⟨ht', ?_⟩
  have hu := htop ht'
  change z (t + r) - c * (t + r - m) ^ 2 ≤ z t - c * (t - m) ^ 2 at hu
  change z (t + r) - z t ≤ 2 * c * (t - m) * r + c * r ^ 2
  linarith only [hu]

section Concentration

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

def window (V a r : ℝ) (f : Y → ℝ) := {x | |f x - V * a| < V * r}

omit [CompactSpace Y] in
theorem window_measurable {f : Y → ℝ} (hf : Continuous f) (V a r : ℝ) :
    MeasurableSet (window V a r f) :=
  (isOpen_lt (hf.sub continuous_const).abs continuous_const).measurableSet

theorem tails {f : Y → ℝ} (hf : Continuous f) {V w a r t d : ℝ}
    (hv : 0 < V) (hw : 0 < w) (hr : 0 < r) (hr' : r ≤ 48)
    (hp : ∀ u, 0 < partition μ f u)
    (hc : ∀ s : ℝ, |s| ≤ w / 4 →
      Real.log (partition μ f (t + s)) - Real.log (partition μ f t) ≤
        V * (a * s + (96 / w) * s ^ 2) + d) :
    part μ f t (window V a r f)ᶜ ≤
      2 * Real.exp (d - V * w * r ^ 2 / 384) * partition μ f t := by
  let s := w * r / 192
  have hs : 0 < s := by unfold s; positivity
  have hs' : |s| ≤ w / 4 := by
    rw [abs_of_pos hs]
    unfold s
    linarith only [mul_le_mul_of_nonneg_left hr' hw.le]
  have he : 96 / w * s ^ 2 = w * r ^ 2 / 384 := by
    unfold s
    field_simp
    ring
  let E := {x | V * r ≤ f x - V * a}
  let F := {x | f x - V * a ≤ -(V * r)}
  have hE : MeasurableSet E :=
    (isClosed_le continuous_const (hf.sub continuous_const)).measurableSet
  have hF : MeasurableSet F :=
    (isClosed_le (hf.sub continuous_const) continuous_const).measurableSet
  have hd : Disjoint E F := by
    rw [Set.disjoint_left]
    intro x hx hy
    change V * r ≤ f x - V * a at hx
    change f x - V * a ≤ -(V * r) at hy
    linarith only [hx, hy, mul_pos hv hr]
  have hu : (window V a r f)ᶜ = E ∪ F := by
    ext x
    simp only [window, mem_compl_iff, mem_ofPred_eq, abs_lt, mem_union, E, F]
    constructor
    · intro h
      by_cases hx : V * r ≤ f x - V * a
      · exact Or.inl hx
      · exact Or.inr (le_of_not_gt fun hy ↦ h ⟨hy, lt_of_not_ge hx⟩)
    · rintro (h | h) hh
      · exact (not_lt.mpr h) hh.2
      · exact (not_lt.mpr h) hh.1
  let b := d - V * w * r ^ 2 / 384
  have h₁ : part μ f t E ≤ Real.exp b * partition μ f t := by
    refine tilted_set hf hE (a := -s * (V * a + V * r)) (hp t) (hp (t + s)) ?_ ?_
    · intro x hx
      change V * r ≤ f x - V * a at hx
      linarith only [mul_le_mul_of_nonneg_left hx hs.le]
    · have hh := hc s hs'
      rw [he] at hh
      unfold b
      unfold s at hh ⊢
      linarith only [hh]
  have h₂ : part μ f t F ≤ Real.exp b * partition μ f t := by
    refine tilted_set hf hF (a := s * (V * a - V * r)) (hp t) (hp (t + -s)) ?_ ?_
    · intro x hx
      change f x - V * a ≤ -(V * r) at hx
      linarith only [mul_le_mul_of_nonneg_left hx hs.le]
    · have hh := hc (-s) (by rwa [abs_neg])
      rw [neg_sq, he] at hh
      unfold b
      unfold s at hh ⊢
      linarith only [hh]
  have hu' : part μ f t (window V a r f)ᶜ = part μ f t E + part μ f t F := by
    rw [hu]
    exact setIntegral_union hd hF (exp_int hf t).integrableOn (exp_int hf t).integrableOn
  unfold b at h₁ h₂
  linarith only [hu', h₁, h₂]

end Concentration

section Pressures

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N

theorem volume_pos (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : 0 < sites N :=
  Nat.cast_pos.mpr Fintype.card_pos

def pressure (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) := logZ N t / sites N

theorem pressure_cont (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : Continuous (pressure N) := by
  have h : Continuous (logZ N) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_log_wilsonPartition4D cs t N).continuousAt
  exact h.div_const _

theorem pressure_lipschitz (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (x y : ℝ) :
    |pressure N x - pressure N y| ≤ 12 * |x - y| := by
  have hh := abs_log_wilsonPartition4D_sub_le cs su2_abs_charPlaq_le_two y x N
  rw [pressure, pressure, ← sub_div, abs_div, abs_of_pos (volume_pos N),
    div_le_iff₀ (volume_pos N)]
  unfold logZ sites
  rw [card_site4D, Nat.cast_prod]
  linarith only [hh]

def width (j : ℕ) := target (reference j) - reference (j + 1)

theorem width_pos (j : ℕ) : 0 < width j := sub_pos.mpr (interval_strict j)

theorem curve (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) :
    ∃ t ∈ band j, ∃ a : ℝ, |a| ≤ 24 ∧ ∀ s : ℝ, |s| ≤ width j / 4 →
      t + s ∈ band j ∧ pressure N (t + s) - pressure N t ≤ a * s + 96 / width j * s ^ 2 :=
  contact (interval_strict j) (pressure_cont N) (pressure_lipschitz N)

theorem volume_half (L : ℕ) [NeZero L] :
    sites (boxHalf4D L) = 8 * (L : ℝ) ^ 4 := by
  rw [sites, card_site4D_half]
  push_cast
  rfl

theorem volume_full (L : ℕ) [NeZero L] :
    sites (boxFull4D L) = 16 * (L : ℝ) ^ 4 := by
  rw [sites, card_site4D_full]
  push_cast
  rfl

theorem pressure_gap (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    sites (boxFull4D L) * (pressure (boxHalf4D L) t - pressure (boxFull4D L) t) =
      A t L := by
  have h : sites (boxFull4D L) = 2 * sites (boxHalf4D L) := by
    rw [volume_full, volume_half]
    ring
  rw [mul_sub, pressure, pressure, mul_div_cancel₀ _ (volume_pos _).ne', h,
    mul_assoc, mul_div_cancel₀ _ (volume_pos _).ne',
    swapDefect4D_of_nonneg G _ ht (NeZero.pos L)]
  rfl

theorem pressure_order (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    pressure (boxFull4D L) t ≤ pressure (boxHalf4D L) t := by
  have ha : 0 ≤ A t L := (interfaceICrit_swapDefect4D_char G su2FundRep).hA_nonneg t L
  rw [← pressure_gap L ht] at ha
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ha (volume_pos _))

theorem centered_tails {f : X → ℝ} (hf : Continuous f)
    (hp : ∀ u, 0 < partition Ω f u)
    {a d r t : ℝ} {j : ℕ} (hr : 0 < r) (hr' : r ≤ 48) (z : ℝ → ℝ)
    (hc : ∀ s : ℝ, |s| ≤ width j / 4 →
      t + s ∈ band j ∧ z (t + s) - z t ≤ a * s + 96 / width j * s ^ 2)
    (hd : ∀ u ∈ band j, Real.log (partition Ω f u) - Real.log (partition Ω f t) ≤
      sites N * (z u - z t) + d) :
    part Ω f t (window (sites N) a r f)ᶜ ≤
      2 * Real.exp (d - sites N * width j * r ^ 2 / 384) * partition Ω f t := by
  refine tails hf (volume_pos N) (width_pos j) hr hr' hp ?_
  intro s hs
  obtain ⟨hb, hh⟩ := hc s hs
  exact (hd _ hb).trans (add_le_add (mul_le_mul_of_nonneg_left hh (volume_pos N).le) le_rfl)

theorem center_eq {a t : ℝ} {j : ℕ}
    (hc : ∀ s : ℝ, |s| ≤ width j / 4 → t + s ∈ band j ∧
      pressure N (t + s) - pressure N t ≤ a * s + 96 / width j * s ^ 2) :
    a = mean N t / sites N := by
  let p := fun x : ℝ ↦ pressure N x - (a * (x - t) + 96 / width j * (x - t) ^ 2)
  have hm : IsLocalMax p t := by
    filter_upwards [Metric.ball_mem_nhds t (show 0 < width j / 4 by
      have := width_pos j
      positivity)] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h := (hc _ hx.le).2
    rw [show t + (x - t) = x by ring] at h
    change p x ≤ p t
    unfold p
    linarith only [h]
  have hp : HasDerivAt (pressure N) (mean N t / sites N) t :=
    (hasDerivAt_log_wilsonPartition4D cs t N).div_const _
  have hd := (hasDerivAt_id' t).sub_const t
  have he := hm.hasDerivAt_eq_zero (hp.sub ((hd.const_mul a).add
    ((hd.pow 2).const_mul (96 / width j))))
  norm_num at he
  exact (sub_eq_zero.mp he).symm

theorem volume_ceiling (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    ceiling N = 12 * sites N := by
  rw [ceiling, sites, card_plaquette4D, ← card_site4D N]
  push_cast
  ring

theorem center_size :
    ∃ b : ℝ, 2 ≤ b ∧ ∀ t : ℝ, b ≤ t →
      ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) → t ≤ N 3 →
      t * (12 - mean N t / sites N) ∈ Icc (1 / 1536) 320 := by
  obtain ⟨b, hb, hp⟩ := tilted_pressure
  refine ⟨b, hb, ?_⟩
  intro t ht N _ hn hs
  have ht' : 0 < t := by linarith
  have hh := hp t (2 * t) ht le_rfl N hn
  have hl := fractional_pressure ht' hs (show t / 16 ≤ t / 2 by linarith)
  have htgt (u : ℝ) : logZ N t + (u - t) * mean N t ≤ logZ N u :=
    log_wilsonPartition4D_tangent cs t u N
  rw [volume_ceiling] at hh hl
  have hv := volume_pos N
  constructor
  · field_simp
    linarith only [hh, htgt (2 * t)]
  · field_simp
    linarith only [hl, htgt (t / 2)]

end Pressures

section Comparison

variable (L : ℕ) [NeZero L]
local notation "H" => boxHalf4D L
local notation "F" => boxFull4D L

theorem defect_surface {j : ℕ} (hj : 120 ≤ j) (hl : j ≤ L) {t : ℝ} (ht : t ∈ band j) :
    A t L ≤ 512 * (L : ℝ) ^ 3 := by
  obtain ⟨ht₀, ht₁⟩ := band_bound hj ht
  have hk : peak t ≤ 4 * t := by
    have hc : Continuous (linkWeight t) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub cs))
    have hb : ∀ g, Real.exp (-(4 * t)) ≤ linkWeight t g := by
      intro g
      have h := (abs_le.mp (su2_abs_charPlaq_le_two g)).1
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h ht₀.le])
    have h := integral_mono (integrable_const _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := probHaar G)) hb
    rwa [integral_const, probReal_univ, one_smul, link_integral, Real.exp_le_exp,
      neg_le_neg_iff] at h
  have hp : peak t ≤ L := by
    have hx : (j : ℝ) ≤ L := by exact_mod_cast hl
    linarith only [hx, ht₁, hk, ht₀]
  have hlog : Real.log 25 ≤ 4 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 25) (by norm_num : (25 : ℝ) ≤ 2 ^ 5)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  refine (wilson_surface L ht₀).trans ?_
  calc
    _ ≤ 12 * 4 * (2 * (L : ℝ)) ^ 3 + 8 * L * (2 * (L : ℝ)) ^ 2 := by gcongr
    _ ≤ _ := by linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 3]

theorem half_log (t u : ℝ) :
    logZ H u - logZ H t = sites H * (pressure H u - pressure H t) := by
  rw [pressure, pressure, mul_sub, mul_div_cancel₀ _ (volume_pos _).ne',
    mul_div_cancel₀ _ (volume_pos _).ne']

theorem full_log {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    logZ F u - logZ F t ≤ sites F * (pressure H u - pressure H t) + A t L := by
  have h₁ := pressure_gap L ht
  have h₂ := mul_le_mul_of_nonneg_left (pressure_order L hu) (volume_pos F).le
  have he (x : ℝ) : sites F * pressure F x = logZ F x :=
    mul_div_cancel₀ _ (volume_pos F).ne'
  linarith only [h₁, h₂, he t, he u]

end Comparison

section FourLaws

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N

def tail (f : X → ℝ) (t a r : ℝ) :=
  part Ω f t (window (sites N) a r f)ᶜ / partition Ω f t

theorem two_descriptions {z : ℝ → ℝ} {a d r t : ℝ} {j : ℕ}
    (hj : 120 ≤ j) (hn : ∀ i, 8192 * j ^ 2 ≤ N i) (ht : t ∈ band j)
    (hr : 0 < r) (hr' : r ≤ 48)
    (hc : ∀ s : ℝ, |s| ≤ width j / 4 →
      t + s ∈ band j ∧ z (t + s) - z t ≤ a * s + 96 / width j * s ^ 2)
    (hd : ∀ u ∈ band j, logZ N u - logZ N t ≤ sites N * (z u - z t) + d) :
    tail (N := N) score t a r ≤ 2 * Real.exp (d - sites N * width j * r ^ 2 / 384) ∧
    tail (N := N) frameScore t a r ≤
      2 * Real.exp (d + 8 * sites N * loss j - sites N * width j * r ^ 2 / 384) := by
  have hp (u : ℝ) : 0 < partition Ω score u := wilsonPartition4D_pos G cs u N
  have hq (u : ℝ) : 0 < partition Ω frameScore u := by
    rw [spin_partition]
    exact spinZ_pos _
  constructor
  · exact (div_le_iff₀ (hp t)).mpr (centered_tails score_cont hp hr hr' z hc hd)
  · apply (div_le_iff₀ (hq t)).mpr
    refine centered_tails frame_cont hq hr hr' z hc ?_
    intro u hu
    have he (x : ℝ) (hx : x ∈ band j) :
        |Real.log (partition Ω frameScore x) - logZ N x| ≤ 4 * sites N * loss j := by
      rw [spin_partition, sites, card_site4D]
      have hw := spinZ_log hj hx hn
      rw [card_link4D, Nat.cast_mul, Nat.cast_ofNat] at hw
      exact hw
    linarith only [(abs_le.mp (he u hu)).2, (abs_le.mp (he t ht)).1, hd u hu]

def center (L : ℕ) [NeZero L] (t : ℝ) := mean (boxHalf4D L) t / sites (boxHalf4D L)

def bound (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) (r d : ℝ) :=
  2 * Real.exp (d - sites N * width j * r ^ 2 / 384)

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)
local notation:max "H" j:max => boxHalf4D (L j)
local notation:max "F" j:max => boxFull4D (L j)

/-- One coupling and one center for all four distributions and every radius. -/
theorem common_tails {j : ℕ} (hj : 120 ≤ j) :
    ∃ t ∈ band j, ∀ r : ℝ, 0 < r → r ≤ 48 →
      let a := center (L j) t
      let d := A t (L j)
      tail (N := H j) score t a r ≤ bound (H j) j r 0 ∧
      tail (N := H j) frameScore t a r ≤ bound (H j) j r (8 * sites (H j) * loss j) ∧
      tail (N := F j) score t a r ≤ bound (F j) j r d ∧
      tail (N := F j) frameScore t a r ≤ bound (F j) j r (d + 8 * sites (F j) * loss j) := by
  obtain ⟨t, ht, a, -, hc⟩ := curve (H j) j
  have ha : a = center (L j) t := center_eq hc
  subst a
  have h₀ : 8192 * j ^ 2 ≤ L j :=
    le_trans (by nlinarith) (long_side M hj)
  have h₂ := h₀.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have hn : ∀ i, 8192 * j ^ 2 ≤ (H j) i := by
    intro i
    fin_cases i
    · exact h₀
    all_goals exact h₂
  have hf : ∀ i, 8192 * j ^ 2 ≤ (F j) i := by intro i; fin_cases i <;> exact h₂
  refine ⟨t, ht, ?_⟩
  intro r hr hr'
  obtain ⟨h₁, h₁'⟩ := two_descriptions hj hn ht hr hr' hc (d := 0) (by
    intro u _
    rw [add_zero, half_log])
  have hfull := two_descriptions hj hf ht hr hr' hc (d := A t (L j)) (by
    intro u hu
    exact full_log _ (band_bound hj ht).1.le (band_bound hj hu).1.le)
  rw [zero_add] at h₁'
  exact ⟨h₁, h₁', hfull⟩

end FourLaws

section Radius

theorem width_lower {j : ℕ} (hj : 120 ≤ j) :
    speed * logWeight ^ 2 / (j : ℝ) ^ 2 ≤ width j := by
  obtain ⟨ha, -, hr, hr'⟩ := rates
  have hp := reference_pos j
  have hb := (band_bound hj
    (show target (reference j) ∈ band j from ⟨(interval_strict j).le, le_rfl⟩)).2
  rw [target_eq] at hb
  have hx : reference j + logWeight ≤ j := by
    linarith only [hr'.trans (reference_floor j), hb, hp, ha,
      div_pos (mul_pos ha hr) hp]
  rw [width, interval_width]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [sq]
  exact mul_le_mul (by linarith only [hx, hr]) hx (by positivity) (by positivity)

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)
local notation:max "H" j:max => boxHalf4D (L j)
local notation:max "F" j:max => boxFull4D (L j)

def radius (M j : ℕ) := Real.sqrt (49152 / ((↑(2 ^ j * M : ℕ) : ℝ) * width j))

theorem radius_pos (j : ℕ) : 0 < radius M j := by
  have hw := width_pos j
  have hm := NeZero.pos M
  unfold radius
  positivity

omit [NeZero M] in
theorem radius_sq (j : ℕ) :
    radius M j ^ 2 = 49152 / ((↑(L j : ℕ) : ℝ) * width j) := by
  have := width_pos j
  exact Real.sq_sqrt (by positivity)

theorem radius_zero : Tendsto (radius M) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  let K := 49152 / (speed * logWeight ^ 2)
  have hz : Tendsto (fun j : ℕ ↦ K * ((j : ℝ) ^ 2 / 2 ^ j)) atTop (𝓝 0) := by
    simpa using h.const_mul K
  have hs : Tendsto (fun j ↦ radius M j ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 120] with j hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hl : (2 : ℝ) ^ j ≤ (↑(L j : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right (2 ^ j) (NeZero.pos M)
    have ha := rates.1
    have hr := rates.2.2.1
    have hw := width_lower hj
    rw [radius_sq]
    calc
      _ ≤ 49152 / ((2 : ℝ) ^ j * (speed * logWeight ^ 2 / (j : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul hl hw (by positivity) (by positivity))
      _ = _ := by unfold K; field_simp
  have hh := hs.sqrt
  have he (j : ℕ) := Real.sqrt_sq (radius_pos M j).le
  simpa only [he, Real.sqrt_zero] using hh

omit [NeZero M] in
theorem loss_side {j : ℕ} (hj : 2 * M ≤ j) :
    (↑(L j : ℕ) : ℝ) * loss j ≤ 1 := by
  have he : (2 : ℝ) ^ j ≤ Real.exp j := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) j
  have hj' : 2 * (M : ℝ) ≤ j := by exact_mod_cast hj
  have hh : 2 * (M : ℝ) ≤ Real.exp (9 * j) := by
    linarith only [Real.add_one_le_exp (9 * j), hj', Nat.cast_nonneg (α := ℝ) j]
  rw [loss]
  push_cast
  calc
    _ = (2 : ℝ) ^ j * (2 * (M : ℝ)) * Real.exp (-10 * j) := by ring
    _ ≤ Real.exp j * Real.exp (9 * j) * Real.exp (-10 * j) := by gcongr
    _ = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show (j : ℝ) + 9 * j + -10 * j = 0 by ring,
        Real.exp_zero]

def error (M j : ℕ) := 2 * Real.exp (-512 * (↑(2 ^ j * M : ℕ) : ℝ) ^ 3)

theorem bound_small (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (hv : 8 * (↑(L j : ℕ) : ℝ) ^ 4 ≤ sites N) {d : ℝ}
    (hd : d * (↑(L j : ℕ) : ℝ) ≤ 64 * sites N) :
    bound N j (radius M j) d ≤ error M j := by
  have hl : (0 : ℝ) < (↑(L j : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hw := width_pos j
  have he : sites N * width j * radius M j ^ 2 / 384 = 128 * sites N / (↑(L j : ℕ) : ℝ) := by
    rw [radius_sq]
    field_simp
    ring
  rw [bound, error, he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  field_simp
  linarith only [hv, hd]

end Radius

section Shrinking

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)
local notation:max "H" j:max => boxHalf4D (L j)
local notation:max "F" j:max => boxFull4D (L j)

omit [NeZero M] in
theorem error_pos (j : ℕ) : 0 < error M j := by unfold error; positivity

theorem error_small {j : ℕ} (hj : 120 ≤ j) : error M j ≤ 1 / 100000 := by
  have hl : (120 : ℝ) ≤ (↑(L j : ℕ) : ℝ) := by
    exact_mod_cast (show 120 ≤ L j from (le_trans hj Nat.lt_two_pow_self.le).trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos M)))
  have he := pow_le_pow_left₀ (by norm_num) hl 3
  have hg : (200000 : ℝ) ≤ Real.exp (512 * (↑(L j : ℕ) : ℝ) ^ 3) := by
    linarith only [he, Real.add_one_le_exp (512 * (↑(L j : ℕ) : ℝ) ^ 3)]
  rw [error, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hg]

theorem simultaneous :
    ∀ᶠ j : ℕ in atTop, ∃ t ∈ band j,
      let a := center (L j) t
      let r := radius M j
      t * (12 - a) ∈ Icc (1 / 1536) 320 ∧
      tail (N := H j) score t a r ≤ error M j ∧
      tail (N := H j) frameScore t a r ≤ error M j ∧
      tail (N := F j) score t a r ≤ error M j ∧
      tail (N := F j) frameScore t a r ≤ error M j := by
  obtain ⟨b, -, hs⟩ := center_size
  have hg : Tendsto (fun j : ℕ ↦ speed * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop rates.1
  filter_upwards [eventually_ge_atTop 120, eventually_ge_atTop (2 * M),
    hg.eventually (eventually_ge_atTop b),
    (radius_zero M).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 48))]
    with j hj hm hb hr
  obtain ⟨t, ht, hh⟩ := common_tails M hj
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hh (radius M j) (radius_pos M j) hr
  have hl : j ≤ L j := Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have hn (i : Fin 4) : j ≤ (H j) i := by
    fin_cases i
    · exact hl
    all_goals exact hl.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have hu : t ≤ (H j) 3 := by
    have he : (j : ℝ) ≤ (H j) 3 := by exact_mod_cast hn 3
    linarith only [he, (band_bound hj ht).2, Nat.cast_nonneg (α := ℝ) j]
  have hmean := hs t (hb.trans (band_floor ht)) (H j)
    (fun i ↦ le_trans (by omega) (hn i)) hu
  have hv : 8 * (↑(L j : ℕ) : ℝ) ^ 4 ≤ sites (H j) := (volume_half _).ge
  refine ⟨t, ht, hmean, ?_, ?_, ?_, ?_⟩
  · apply h₁.trans
    apply bound_small M j _ hv
    rw [zero_mul]
    exact mul_nonneg (by norm_num) (volume_pos _).le
  · apply h₂.trans
    apply bound_small M j _ (volume_half _).ge
    have hpos := volume_pos (H j)
    linarith only [hpos, mul_le_mul_of_nonneg_left (loss_side M hm) hpos.le]
  · apply h₃.trans
    have he := mul_le_mul_of_nonneg_right (defect_surface _ hj hl ht)
      (Nat.cast_nonneg (L j) : 0 ≤ (↑(L j : ℕ) : ℝ))
    apply bound_small M j
    · rw [volume_full]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · rw [volume_full]
      linarith only [he, pow_nonneg (Nat.cast_nonneg (α := ℝ) (L j)) 4]
  · apply h₄.trans
    have he := mul_le_mul_of_nonneg_right (defect_surface _ hj hl ht)
      (Nat.cast_nonneg (L j) : 0 ≤ (↑(L j : ℕ) : ℝ))
    have hf := mul_le_mul_of_nonneg_left (loss_side M hm) (volume_pos (F j)).le
    rw [volume_full] at hf
    apply bound_small M j
    · rw [volume_full]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · rw [volume_full]
      linarith only [he, hf, pow_nonneg (Nat.cast_nonneg (α := ℝ) (L j)) 4]

end Shrinking

section Traces

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N

def restrictedZ (f : X → ℝ) (t a r : ℝ) := part Ω f t (window (sites N) a r f)

theorem restricted_log {f : X → ℝ} (hf : Continuous f) {t a r ε : ℝ}
    (hp : 0 < partition Ω f t) (he : ε ≤ 1 / 2) (hh : tail f t a r ≤ ε) :
    0 < restrictedZ f t a r ∧
      Real.log (partition Ω f t) - Real.log (restrictedZ f t a r) ∈ Icc 0 (2 * ε) := by
  have h := log_cost hf (window_measurable hf (sites N) a r).compl hp he
    ((div_le_iff₀ hp).mp hh)
  rwa [compl_compl] at h

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)
local notation:max "H" j:max => boxHalf4D (L j)
local notation:max "F" j:max => boxFull4D (L j)

def truncated (f : {N : Fin 4 → ℕ} → [∀ i, NeZero (N i)] → (Link4D N → G) → ℝ)
    (j : ℕ) (t : ℝ) :=
  let a := center (L j) t
  let r := radius M j
  2 * Real.log (restrictedZ (N := H j) f t a r) - Real.log (restrictedZ (N := F j) f t a r)

theorem signed_transfer {x y u v ε : ℝ}
    (hx : x - u ∈ Icc 0 (2 * ε)) (hy : y - v ∈ Icc 0 (2 * ε)) :
    |(2 * u - v) - (2 * x - y)| ≤ 4 * ε := by
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

theorem signed_window :
    ∀ᶠ j : ℕ in atTop, ∃ t ∈ band j,
      |truncated M @score j t - A t (L j)| ≤ 4 * error M j ∧
      |truncated M @frameScore j t - spinComparison M t j| ≤ 4 * error M j := by
  filter_upwards [simultaneous M, eventually_ge_atTop 120] with j h hj
  obtain ⟨t, ht, -, h₁, h₂, h₃, h₄⟩ := h
  have he : error M j ≤ 1 / 2 := (error_small M hj).trans (by norm_num)
  have hi := (restricted_log score_cont (wilsonPartition4D_pos G cs t (H j)) he h₁).2
  have hk := (restricted_log score_cont (wilsonPartition4D_pos G cs t (F j)) he h₃).2
  have hp (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
      0 < partition (linkHaar4D G N) frameScore t := by
    rw [spin_partition]
    exact spinZ_pos _
  have hl := (restricted_log frame_cont (hp _) he h₂).2
  have hm := (restricted_log frame_cont (hp _) he h₄).2
  rw [spin_partition] at hl hm
  refine ⟨t, ht, ?_, ?_⟩
  · rw [swapDefect4D_of_nonneg G _ (band_bound hj ht).1.le (NeZero.pos _)]
    exact signed_transfer hi hk
  · exact signed_transfer hl hm

end Traces

end Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D
