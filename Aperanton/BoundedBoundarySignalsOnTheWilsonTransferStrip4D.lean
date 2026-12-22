import Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D

/-!
# A bounded experiment on the Wilson transfer strip

At one end compare a prescribed column with an unpinned boundary. At
the far end give equal weight to the same pin and to no pin. Normalize
the two alternatives before mixing them with equal prior probability.

The signed posterior mean lies between minus one and one. If a column
retains more than 95/94 of the vacuum mass in squared norm at the middle,
the score has variance at least 1/300000 at every earlier time. Predicting
the score one layer later gives exactly the next score. The total squared
change on the entire strip is at most one after normalizing the measure.

The transfer joint uses the unprojected temporal Wilson factors. All the
weights are positive functions on the original continuous group.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (mean)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D
  (Invariant energy pair pair_joint pair_pos pair_action pair_marginal)
open Aperanton.GeometricLinkRotationsAndTheWilsonTransferEnergy4D (symmetry)
open Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D
  (pin pin_mass pin_pos pin_invariant pin_next hot_pin)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}

local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "P" => mean S t k b

variable (ht : 0 ≤ t)
  (hb : gramEig SU2Group S su2FundRep t k b = gramTopEig SU2Group S su2FundRep t k)
  (x : Config S) (N : ℕ)

local notation "H" => pin ht hb x

def overlap (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ) :=
  (gramTopEig G S R t k + energy t b (pin ht hb x N)) / (2 * gramTopEig G S R t k)

local notation "A" => overlap ht hb x N

theorem top_mass (hb : E b = Λ) : ∫ y, V y ^ 2 ∂μS = Λ := by
  simp_rw [sq]
  rw [vacuum_norm, hb]

theorem overlap_pos : 0 < A := by
  have hp := gramTopEig_pos G R ht S k
  have hu : 0 ≤ energy t b (H N) := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact div_pos (add_pos_of_pos_of_nonneg hp hu) (by positivity)

theorem overlap_large (h : (1 + 1 / 94) * Λ ≤ energy t b (H N)) :
    189 / 188 ≤ A := by
  have hp := gramTopEig_pos G R ht S k
  exact (le_div_iff₀ (by positivity : 0 < 2 * Λ)).mpr (by linarith only [h])

def backward (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) (y : X) :=
  (1 + pin ht hb x (2 * N - n) y) / 2

def forward (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) (y : X) :=
  (1 + pin ht hb x n y / overlap ht hb x N) / 2

def signal (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) (y : X) :=
  (pin ht hb x n y / overlap ht hb x N - 1) / (1 + pin ht hb x n y / overlap ht hb x N)

local notation "D" => backward ht hb x N
local notation "F" => forward ht hb x N
local notation "U" => signal ht hb x N

theorem backward_cont (n) : Continuous (D n) :=
  (continuous_const.add (H (2 * N - n)).continuous).div_const _

theorem forward_cont (n) : Continuous (F n) :=
  (continuous_const.add ((H n).continuous.div_const _)).div_const _

theorem signal_cont (n) : Continuous (U n) :=
  (((H n).continuous.div_const A).sub continuous_const).div
    (continuous_const.add ((H n).continuous.div_const A)) (fun y ↦
      (add_pos zero_lt_one (div_pos (pin_pos ht hb x n y) (overlap_pos ht hb x N))).ne')

theorem backward_half (n) (y : X) : 1 / 2 ≤ D n y := by
  unfold backward
  linarith only [pin_pos ht hb x (2 * N - n) y]

theorem backward_pos (n) (y : X) : 0 < D n y :=
  lt_of_lt_of_le (by norm_num) (backward_half ht hb x N n y)

theorem forward_pos (n) (y : X) : 0 < F n y :=
  half_pos (add_pos zero_lt_one (div_pos (pin_pos ht hb x n y) (overlap_pos ht hb x N)))

theorem signal_abs (n) (y : X) : |U n y| ≤ 1 := by
  have hp := div_pos (pin_pos ht hb x n y) (overlap_pos ht hb x N)
  rw [signal, abs_div, abs_of_pos (add_pos zero_lt_one hp)]
  exact (div_le_one (add_pos zero_lt_one hp)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem weighted_signal (n) (y : X) : F n y * U n y = F n y - 1 := by
  have hp := div_pos (pin_pos ht hb x n y) (overlap_pos ht hb x N)
  have he := (add_pos zero_lt_one hp).ne'
  unfold forward signal
  field_simp
  ring

theorem forward_inv (n) : Invariant (F n) := by
  intro u y
  simp only [forward, pin_invariant ht hb x n u y]

theorem backward_inv (n) : Invariant (D n) := by
  intro u y
  simp only [backward, pin_invariant ht hb x _ u y]

theorem pair_symm (y z : X) : pair t b y z = pair t b z y := by
  unfold pair
  rw [Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D.raw_symm t k y z]
  ring

theorem step_pin (n) (y : X) :
    ∫ z, pair t b y z * H n z ∂μS = V y ^ 2 * H (n + 1) y := by
  rw [pair_action ht hb (H n).continuous (pin_invariant ht hb x n), pin_next]

theorem step_forward (n) (y : X) :
    ∫ z, pair t b y z * F n z ∂μS = V y ^ 2 * F (n + 1) y := by
  have he (z) : pair t b y z * F n z = (pair t b y z + pair t b y z * H n z / A) / 2 := by
    unfold forward
    ring
  have hc := Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D.pair_cont t b y
  simp_rw [he]
  rw [integral_div, integral_add, integral_div, pair_marginal ht hb, step_pin ht hb x]
  · unfold forward
    ring
  · exact cInt hc
  · exact cInt ((hc.mul (H n).continuous).div_const _)

theorem step_backward {n : ℕ} (hn : n < N) (y : X) :
    ∫ z, pair t b y z * D (n + 1) z ∂μS = V y ^ 2 * D n y := by
  have he (z) : pair t b y z * D (n + 1) z =
      (pair t b y z + pair t b y z * H (2 * N - (n + 1)) z) / 2 := by
    unfold backward
    ring
  have hc := Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D.pair_cont t b y
  simp_rw [he]
  rw [integral_div, integral_add, pair_marginal ht hb, step_pin ht hb x,
    show 2 * N - (n + 1) + 1 = 2 * N - n by omega]
  · unfold backward
    ring
  · exact cInt hc
  · exact cInt (hc.mul (H _).continuous)

theorem step_signal (n) (y : X) :
    ∫ z, pair t b y z * F n z * U n z ∂μS = V y ^ 2 * F (n + 1) y * U (n + 1) y := by
  have hc := Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D.pair_cont t b y
  simp_rw [mul_assoc, weighted_signal ht hb x N, mul_sub, mul_one]
  rw [integral_sub, step_forward ht hb x N, pair_marginal ht hb]
  · exact cInt (hc.mul (forward_cont ht hb x N n))
  · exact cInt hc

def law (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) (y : X) :=
  vacuum S t k b y ^ 2 * forward ht hb x N n y * backward ht hb x N n y

def link (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) (y z : X) :=
  pair t b y z * forward ht hb x N n y * backward ht hb x N (n + 1) z

local notation "W" => law ht hb x N
local notation "J" => link ht hb x N

theorem law_cont (n) : Continuous (W n) :=
  (((vacuum_cont S t k b).pow 2).mul (forward_cont ht hb x N n)).mul
    (backward_cont ht hb x N n)

theorem link_cont (n) : Continuous (Function.uncurry (J n)) :=
  ((pair_joint t b).mul ((forward_cont ht hb x N n).comp continuous_fst)).mul
    ((backward_cont ht hb x N (n + 1)).comp continuous_snd)

theorem law_pos (n) (y : X) : 0 < W n y :=
  mul_pos (mul_pos (pow_pos (vacuum_pos S t k ht hb _) 2) (forward_pos ht hb x N n y))
    (backward_pos ht hb x N n y)

theorem link_pos (n) (y z : X) : 0 < J n y z :=
  mul_pos (mul_pos (pair_pos ht hb _ _) (forward_pos ht hb x N n y))
    (backward_pos ht hb x N _ z)

theorem first {n : ℕ} (hn : n < N) (y : X) : ∫ z, J n y z ∂μS = W n y := by
  have he (z) : J n y z = pair t b y z * D (n + 1) z * F n y := by unfold link; ring
  simp_rw [he]
  rw [integral_mul_const, step_backward ht hb x N hn, law]
  ring

theorem second (n) (z : X) : ∫ y, J n y z ∂μS = W (n + 1) z := by
  unfold link law
  simp_rw [pair_symm (t := t) (b := b) _ z]
  rw [integral_mul_const, step_forward ht hb x N]

theorem predict (n) (z : X) : ∫ y, J n y z * U n y ∂μS = W (n + 1) z * U (n + 1) z := by
  have he (y) : J n y z * U n y = pair t b z y * F n y * U n y * D (n + 1) z := by
    rw [link, pair_symm y z]
    ring
  simp_rw [he]
  rw [integral_mul_const, step_signal ht hb x N, law]
  ring

theorem free_right (n) : ∫ y, V y ^ 2 * D n y ∂μS = Λ := by
  have he (y) : V y ^ 2 * D n y =
      (V y ^ 2 + V y ^ 2 * H (2 * N - n) y) / 2 := by unfold backward; ring
  have hv := (vacuum_cont S t k b).pow 2
  simp_rw [he]
  rw [integral_div, integral_add, top_mass hb, pin_mass]
  · ring
  · exact cInt hv
  · exact cInt (hv.mul (H _).continuous)

theorem mass_end : ∫ y, W N y ∂μS = Λ := by
  have he (y) : W N y =
      (V y ^ 2 + V y ^ 2 * H N y + (V y ^ 2 * H N y + V y ^ 2 * H N y ^ 2) / A) / 4 := by
    unfold law forward backward
    rw [show 2 * N - N = N by omega]
    ring
  have hv : Continuous (fun y ↦ V y ^ 2) := (vacuum_cont S t k b).pow 2
  have ha : Continuous (fun y ↦ V y ^ 2 * H N y) := hv.mul (H N).continuous
  have hc : Continuous (fun y ↦ V y ^ 2 * H N y ^ 2) := hv.mul ((H N).continuous.pow 2)
  simp_rw [he]
  rw [integral_div, integral_add, integral_add (cInt hv) (cInt ha), integral_div,
    integral_add (cInt ha) (cInt hc), top_mass hb, pin_mass]
  · change (Λ + Λ + (Λ + energy t b (H N)) / A) / 4 = Λ
    have hi : (Λ + energy t b (H N)) / A = 2 * Λ := by
      exact (div_eq_iff (overlap_pos ht hb x N).ne').mpr
        (mul_div_cancel₀ _ (mul_pos (by norm_num) (gramTopEig_pos G R ht S k)).ne').symm
    rw [hi]
    ring
  · exact cInt (hv.add ha)
  · exact cInt ((ha.add hc).div_const _)

theorem law_mass {n : ℕ} (hn : n ≤ N) : ∫ y, W n y ∂μS = Λ := by
  induction hn using Nat.decreasingInduction with
  | self => exact mass_end ht hb x N
  | of_succ n hn ih =>
    simp_rw [← first ht hb x N hn]
    rw [integral_integral_swap]
    · simp_rw [second ht hb x N n]
      exact ih
    · exact cInt (link_cont ht hb x N n)

theorem law_centered {n : ℕ} (hn : n ≤ N) : ∫ y, W n y * U n y ∂μS = 0 := by
  have he (y) : W n y * U n y = W n y - V y ^ 2 * D n y := by
    unfold law
    linear_combination V y ^ 2 * D n y * weighted_signal ht hb x N n y
  simp_rw [he]
  rw [integral_sub, law_mass ht hb x N hn, free_right ht hb x N, sub_self]
  · exact cInt (law_cont ht hb x N n)
  · exact cInt (((vacuum_cont S t k b).pow 2).mul (backward_cont ht hb x N n))

def variance (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) :=
  ∫ y, law ht hb x N n y * signal ht hb x N n y ^ 2 ∂μS

local notation "q" => variance ht hb x N

theorem variance_le {n : ℕ} (hn : n ≤ N) : q n ≤ Λ := by
  refine le_trans ?_ (law_mass ht hb x N hn).le
  refine integral_mono (cInt ((law_cont ht hb x N n).mul ((signal_cont ht hb x N n).pow 2)))
    (cInt (law_cont ht hb x N n)) fun y ↦ ?_
  exact mul_le_of_le_one_right (law_pos ht hb x N n y).le
    (by simpa using sq_le_sq.mpr (show |U n y| ≤ |(1 : ℝ)| by
      rw [abs_one]; exact signal_abs ht hb x N n y))

theorem variance_ge (h : (1 + 1 / 94) * Λ ≤ energy t b (H N)) (n : ℕ) :
    Λ / 300000 ≤ q n := by
  let c := (1 / 378 : ℝ)
  have h₀ (y) : V y ^ 2 * (2 * c - c ^ 2) -
      (2 * c + c ^ 2) / A * (V y ^ 2 * H n y) ≤ 4 * (W n y * U n y ^ 2) := by
    have hu := weighted_signal ht hb x N n y
    have hv := mul_nonneg (sq_nonneg (V y))
      (mul_nonneg (forward_pos ht hb x N n y).le (sq_nonneg (U n y + c)))
    have hd := mul_nonneg (sub_nonneg.mpr (backward_half ht hb x N n y))
      (mul_nonneg (sq_nonneg (V y))
        (mul_nonneg (forward_pos ht hb x N n y).le (sq_nonneg (U n y))))
    have hh := congrArg (fun u ↦ V y ^ 2 * u) hu
    unfold law
    unfold forward at hv hd hh ⊢
    linear_combination 4 * hd + 2 * hv + 4 * c * hh
  have hv := (vacuum_cont S t k b).pow 2
  have hh : ∫ y, V y ^ 2 * (2 * c - c ^ 2) - (2 * c + c ^ 2) / A * (V y ^ 2 * H n y) ∂μS ≤
      ∫ y, 4 * (W n y * U n y ^ 2) ∂μS :=
    integral_mono (cInt ((hv.mul continuous_const).sub
      (continuous_const.mul (hv.mul (H n).continuous)))) (cInt (continuous_const.mul
        ((law_cont ht hb x N n).mul ((signal_cont ht hb x N n).pow 2)))) h₀
  rw [integral_sub, integral_mul_const, integral_const_mul, integral_const_mul, top_mass hb,
    pin_mass] at hh
  · have he : (2 * c + c ^ 2) / A ≤ (2 * c + c ^ 2) * (188 / 189) := by
      apply (div_le_iff₀ (overlap_pos ht hb x N)).mpr
      unfold c
      linarith only [overlap_large ht hb x N h]
    have hp := gramTopEig_pos G R ht S k
    have hl := mul_le_mul_of_nonneg_right he hp.le
    unfold variance
    unfold c at hh hl
    linarith only [hh, hl, hp]
  · exact cInt (hv.mul continuous_const)
  · exact cInt (continuous_const.mul (hv.mul (H n).continuous))

theorem link_first {n : ℕ} (hn : n < N) (f : X → ℝ) :
    ∫ y, ∫ z, J n y z * f y ∂μS ∂μS = ∫ y, W n y * f y ∂μS := by
  simp_rw [integral_mul_const, first ht hb x N hn]

theorem link_second (n) {f : X → ℝ} (hf : Continuous f) :
    ∫ y, ∫ z, J n y z * f z ∂μS ∂μS = ∫ z, W (n + 1) z * f z ∂μS := by
  rw [integral_integral_swap]
  · simp_rw [integral_mul_const, second ht hb x N n]
  · exact cInt ((link_cont ht hb x N n).mul (hf.comp continuous_snd))

theorem link_test (n) {f : X → ℝ} (hf : Continuous f) :
    ∫ y, ∫ z, J n y z * U n y * f z ∂μS ∂μS =
      ∫ z, W (n + 1) z * U (n + 1) z * f z ∂μS := by
  rw [integral_integral_swap]
  · simp_rw [integral_mul_const, predict ht hb x N n]
  · exact cInt (((link_cont ht hb x N n).mul
      ((signal_cont ht hb x N n).comp continuous_fst)).mul (hf.comp continuous_snd))

def dissipation (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) :=
  ∫ y, ∫ z, link ht hb x N n y z *
    (signal ht hb x N n y - signal ht hb x N (n + 1) z) ^ 2 ∂μS ∂μS

theorem dissipation_eq {n : ℕ} (hn : n < N) :
    dissipation ht hb x N n = q n - q (n + 1) := by
  let F₁ := fun r : X × X ↦ J n r.1 r.2 * U n r.1 ^ 2
  let H₂ := fun r : X × X ↦ J n r.1 r.2 * U (n + 1) r.2 ^ 2
  let H₃ := fun r : X × X ↦ J n r.1 r.2 * U n r.1 * U (n + 1) r.2
  let μ := (μS).prod μS
  have hc := link_cont ht hb x N n
  have hu := signal_cont ht hb x N n
  have hv := signal_cont ht hb x N (n + 1)
  have cf : Continuous F₁ := hc.mul ((hu.comp continuous_fst).pow 2)
  have c₂ : Continuous H₂ := hc.mul ((hv.comp continuous_snd).pow 2)
  have c₃ : Continuous H₃ := (hc.mul (hu.comp continuous_fst)).mul (hv.comp continuous_snd)
  have h₁ : ∫ r, F₁ r ∂μ = q n := by
    rw [integral_prod _ (cInt cf)]
    exact link_first ht hb x N hn (fun y ↦ U n y ^ 2)
  have h₂ : ∫ r, H₂ r ∂μ = q (n + 1) := by
    rw [integral_prod _ (cInt c₂)]
    exact link_second ht hb x N n (f := fun y ↦ U (n + 1) y ^ 2) (hv.pow 2)
  have h₃ : ∫ r, H₃ r ∂μ = q (n + 1) := by
    rw [integral_prod _ (cInt c₃)]
    refine (link_test ht hb x N n hv).trans ?_
    simp only [variance, sq, mul_assoc]
  have he (y z) : J n y z * (U n y - U (n + 1) z) ^ 2 =
      F₁ (y,z) + H₂ (y,z) - 2 * H₃ (y,z) := by unfold F₁ H₂ H₃; ring
  have hi : Continuous (fun r ↦ F₁ r + H₂ r - 2 * H₃ r) :=
    (cf.add c₂).sub (continuous_const.mul c₃)
  unfold dissipation
  simp_rw [he]
  rw [← integral_prod _ (cInt hi), integral_sub, integral_add, integral_const_mul, h₁, h₂, h₃]
  · ring
  · exact cInt cf
  · exact cInt c₂
  · exact cInt (cf.add c₂)
  · exact cInt (continuous_const.mul c₃)

theorem dissipation_sum {s r : ℕ} (hs : s + r ≤ N) :
    ∑ j ∈ Finset.range r, dissipation ht hb x N (s + j) = q s - q (s + r) := by
  rw [Finset.sum_congr (s₂ := Finset.range r) rfl
    (g := fun j ↦ q (s + j) - q (s + j + 1)) (fun j hj ↦
      dissipation_eq ht hb x N (by have := Finset.mem_range.mp hj; omega))]
  simpa only [Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub' (fun i ↦ q (s + i)) r

theorem low_step {s r : ℕ} (hs : s + r ≤ N) (hr : 0 < r) :
    ∃ n, s ≤ n ∧ n < s + r ∧ r * dissipation ht hb x N n ≤ Λ := by
  obtain ⟨n, hn, hu, he⟩ :=
    Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D.time_choice
      (variance ht hb x N) s r hr
  refine ⟨n, hn, hu, ?_⟩
  rw [dissipation_eq ht hb x N (hu.trans_le hs)]
  have hp : 0 ≤ q (s + r) :=
    integral_nonneg fun y ↦ mul_nonneg (law_pos ht hb x N _ _).le (sq_nonneg _)
  exact he.trans ((sub_le_self _ hp).trans (variance_le ht hb x N (by omega)))

/-- Bounded and centered over the whole first half. Pick a consecutive
pair of layers in its latter half with squared change at most 4 / L. -/
theorem strip {L : ℕ} (hL : 4 ∣ L) (hmin : 8 ≤ L)
    (h : 1 + 1 / 94 < ∑ i, (E i / Λ) ^ L) :
    let m := L / 2 - 1
    ∃ y : X, (1 + 1 / 94) * Λ ≤ energy t b (pin ht hb y m) ∧
      (∀ n ≤ m, (∀ z, |signal ht hb y m n z| ≤ 1) ∧
        (∫ z, law ht hb y m n z ∂μS) = Λ ∧
        (∫ z, law ht hb y m n z * signal ht hb y m n z ∂μS) = 0 ∧
        Λ / 300000 ≤ variance ht hb y m n ∧ variance ht hb y m n ≤ Λ) ∧
      ∃ n, 1 ≤ n ∧ L ≤ 4 * (n + 1) ∧ n < m ∧
        L * dissipation ht hb y m n ≤ 4 * Λ := by
  intro m
  have hl : 2 * (m + 1) = L := by omega
  rw [← hl] at h
  obtain ⟨y, hy⟩ := hot_pin ht hb m h
  refine ⟨y, hy, fun n hn ↦ ⟨signal_abs ht hb y m n, law_mass ht hb y m hn,
    law_centered ht hb y m hn, variance_ge ht hb y m hy n, variance_le ht hb y m hn⟩, ?_⟩
  obtain ⟨n, hn, hu, he⟩ := low_step ht hb y m (s := L / 4 - 1) (r := L / 4)
    (by omega) (by omega)
  refine ⟨n, by omega, by omega, by omega, ?_⟩
  have h₀ : (L : ℝ) = 4 * ((L / 4 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hL).symm
  rw [h₀, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

section Interval

variable (D₀ : ℕ) [NeZero D₀] {j : ℕ}

local notation "L" => (2 ^ j * D₀)
local notation "T" => space L

theorem hot_strip (hj : 120 ≤ j) (hβ : t ∈ band j)
    (h : 1 + 1 / 94 < lowTrace D₀ j t) {c : label L j}
    (hc : gramEig G T R t (4 * j) c = gramTopEig G T R t (4 * j)) :
    let ht' := (band_bound hj hβ).1.le
    let m := L / 2 - 1
    let top := gramTopEig G T R t (4 * j)
    ∃ (y : Config T) (n : ℕ), 1 ≤ n ∧ (L : ℕ) ≤ 4 * (n + 1) ∧ n < m ∧
      (1 + 1 / 94) * top ≤ energy t c (pin ht' hc y m) ∧
      (∫ z, law ht' hc y m (n + 1) z * signal ht' hc y m (n + 1) z ∂sliceHaar3D G T) = 0 ∧
      top / 300000 ≤ variance ht' hc y m (n + 1) ∧
      ((L : ℕ) : ℝ) * dissipation ht' hc y m n ≤ 4 * top := by
  intro ht' m top
  have hl : 4 ∣ L := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ j by omega)) _
  have he : 8 ≤ L := (by decide : 8 ≤ 18240).trans
    (Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D.large_side D₀ hj)
  have hall : 1 + 1 / 94 <
      ∑ i, (gramEig G T R t (4 * j) i / gramTopEig G T R t (4 * j)) ^ (L : ℕ) := by
    refine h.trans_le ?_
    unfold lowTrace
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      pow_nonneg (div_nonneg (gramEig_nonneg G T R t (4 * j) i) (gramTopEig_pos G R ht' T _).le) _
  obtain ⟨y, hy, ha, n, hn, hu, hv, hc'⟩ := strip ht' hc hl he hall
  exact ⟨y, n, hn, hu, hv, hy, (ha (n + 1) hv).2.2.1, (ha (n + 1) hv).2.2.2.1, hc'⟩

end Interval

end Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D
