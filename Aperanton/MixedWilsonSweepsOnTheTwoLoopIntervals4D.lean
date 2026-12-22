import Aperanton.OneInteriorWilsonAverageAtEveryResamplingScale4D

/-!
# Mixed sweeps of the exact exponential Wilson strip

At a violation of the retained trace threshold, the same bounded
observable withstands joint resampling of separated spatial columns
and volume updates that leave a staggered cut in each time window.
The windows can change width from one move to the next. No common
frozen bond is needed.

The total cost is bounded by the sum of squared window widths and
the squared line comparison lengths, divided by the squared size
of the averaging interval. The order of the two kinds of updates
is arbitrary.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D (variance variance_ge hot_strip)
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (pairing_comm square_cost test_triangle)
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D
open Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
open Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D (Spatial)
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Bounded uniform_comparison)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D (spacing spacing_pos)
open Aperanton.AveragedSpatialSignalForFullWilsonColumnLayers4D (fits count count_pos list_bound)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (exceeds_sqrt)
open Aperanton.OneInteriorWilsonAverageAtEveryResamplingScale4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound matrixError matrixError_summable wall1_of_low)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.MixedWilsonSweepsOnTheTwoLoopIntervals4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep

theorem round_width {d j M : ℕ} (hd : 0 < d) (hu : d ≤ 2 ^ j) :
    ∃ D, d ≤ D ∧ D ≤ 2 * d ∧ D ∣ 2 ^ j * M := by
  have hb : 1 < (2 : ℕ) := by decide
  refine ⟨2 ^ Nat.clog 2 d, Nat.le_pow_clog hb d, ?_,
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.clog_le_of_le_pow hu)) _⟩
  by_cases he : 1 < d
  · have hh := Nat.pow_pred_clog_lt_self hb he
    rw [Nat.pred_eq_sub_one] at hh
    have hp := Nat.clog_pos hb he
    calc
      _ = 2 ^ (Nat.clog 2 d - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ 2 * d := by omega
  · have : d = 1 := by omega
    simp [this]

theorem spacing_le {j : ℕ} (hj : 30000 ≤ j) : spacing j ≤ 2 ^ (j - 3) := by
  have hf := fits (M := 1) hj
  rw [mul_one, show (2 : ℕ) ^ j = 8 * 2 ^ (j - 3) by
    rw [show 8 = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_of_le (show 3 ≤ j by omega)]] at hf
  have := Nat.le_mul_of_pos_left (spacing j) (count_pos j)
  omega

theorem length_identity {j : ℕ} (hj : 3 ≤ j) (M : ℕ) :
    2 ^ j * M = 8 * (2 ^ (j - 3) * M) := by
  rw [← mul_assoc, show 8 = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_of_le hj]

theorem side_summable (M : ℕ) :
    Summable (fun j : ℕ ↦ (spacing j : ℝ) ^ 2 / (↑(2 ^ j * M : ℕ) : ℝ)) := by
  let a := (2 / 3 : ℝ) - Real.log 2
  have ha : a < 0 := by unfold a; linarith only [Real.log_two_gt_d9]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    ((Real.summable_exp_nat_mul_iff.mpr ha).mul_left (144 / (M : ℝ)))
  intro j
  have hs : (spacing j : ℝ) ≤ 12 * Real.exp ((j : ℝ) / 3) := by
    unfold spacing
    push_cast
    linarith only [Aperanton.AveragedSpatialSignalForFullWilsonColumnLayers4D.ceil_twice
      (show 0 ≤ (j : ℝ) / 3 by positivity),
      Real.one_le_exp (show 0 ≤ (j : ℝ) / 3 by positivity)]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2)
    (Nat.cast_nonneg _)).trans_eq ?_
  unfold a
  push_cast
  have ht : Real.exp ((j : ℝ) * Real.log 2) = 2 ^ j := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [mul_sub, Real.exp_sub, ht, mul_pow,
    sq (Real.exp _), ← Real.exp_add, show (j : ℝ) / 3 + j / 3 = j * (2 / 3) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem remainder_le {j L k : ℕ} (hj : 30000 ≤ j) (hL : 0 < L)
    (hl : k ≤ L) (he : (L : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20)) ^ 2)
    {a : ℕ} (ha : a ≤ 48 * L ^ 3) :
    ((k : ℝ) ^ 2 + 2 * k) * a * (2 * Real.exp (-(4 * j))) ≤ 1 := by
  have hj' : (30000 : ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : (k : ℝ) ^ 2 + 2 * k ≤ 3 * (L : ℝ) ^ 2 := by
    have hu : (k : ℝ) ≤ L := by exact_mod_cast hl
    have hv : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith only [hu, mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) L),
      pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2]
  have h₂ : (a : ℝ) ≤ 48 * (L : ℝ) ^ 3 := by exact_mod_cast ha
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity)).trans ?_
  calc
    _ = 288 * (L : ℝ) ^ 5 * Real.exp (-(4 * j)) := by ring
    _ ≤ 288 * (Real.exp ((j : ℝ) * (7 / 20)) ^ 2) ^ 5 * Real.exp (-(4 * j)) := by
      gcongr
    _ = 288 * Real.exp (-(j / 2 : ℝ)) := by
      rw [mul_assoc, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact le_trans (by linarith only [hj'] : (288 : ℝ) ≤ j / 2 + 1) (Real.add_one_le_exp _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ} {t : ℝ}
  {p : ℕ} {b : Modes S p}
variable (ht : 0 ≤ t) (hb : gramEig G S R t p b = gramTopEig G S R t p)
  (x : Config S)

local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "Z" => Link3D S
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "Q" => cylinder ht hb x N
local notation "Qc" => cylinder_cont ht hb x N
local notation "Qp" => cylinder_pos ht hb x N
local notation "P" => resample Qc Qp
local notation "U" => consecutive ht hb x N

theorem layer_step {L : List Z} (hl : L.Pairwise Separate) (f g : Y) :
    cost πN Q f (layer ht hb x L g) ≤ cost πN Q f g + cost πN Q f (layer ht hb x L f) := by
  have hn := residual_nonneg ht hb x hl (f - g)
  rw [residual_minus, residual_comm ht hb x hl f (f - g),
    residual_comm ht hb x hl g (f - g), residual_minus, residual_minus,
    residual_comm ht hb x hl g f] at hn
  have he := layer_test ht hb x L g _ (layer_omits ht hb x hl g)
  rw [pairing_comm Q _ g] at he
  rw [← residual_self ht hb x hl, square_cost Qc, square_cost Qc, he]
  unfold Aperanton.LayerEnergyOfSpacedWilsonObservations4D.residual at hn ⊢
  linarith only [hn]

abbrev Move (S : Fin 3 → ℕ) := (ℕ × Mask S) ⊕ List (Link3D S)

def Legal (n j : ℕ) : Move S → Prop
  | .inl (d,m) => 0 < d ∧ d ≤ 2 ^ (j - 3) ∧ Mesh m n d
  | .inr L => L.Pairwise Separate

def width (j : ℕ) : Move S → ℕ
  | .inl (d,_) => d
  | .inr _ => spacing j

def update : Move S → Y → Y
  | .inl (_,m) => P m
  | .inr L => layer ht hb x L

def run (plan : ℕ → Move S) (f : Y) : ℕ → Y
  | 0 => f
  | i + 1 => update ht hb x (plan i) (run plan f i)

def budget (j : ℕ) (plan : ℕ → Move S) (k : ℕ) :=
  ∑ i ∈ range k, (width j (plan i) : ℝ) ^ 2

def Affordable (n j : ℕ) (f : Y) : Prop :=
  ∀ a : Move S, Legal n j a →
    (n : ℝ) ^ 2 * cost πN Q f (update ht hb x a f) ≤
      12 * (width j a : ℝ) ^ 2 * weight πN Q

theorem sequence_cost {n j : ℕ} {f : Y} (h : Affordable ht hb x n j f)
    (plan : ℕ → Move S) (k : ℕ) (ha : ∀ i < k, Legal n j (plan i)) :
    (n : ℝ) ^ 2 * cost πN Q f (run ht hb x plan f k) ≤
      12 * budget j plan k * weight πN Q := by
  induction k with
  | zero => simp [run,budget,cost]
  | succ k ih =>
    have hk := ha k (Nat.lt_succ_self _)
    have h₁ := ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)
    have h₂ := h (plan k) hk
    let g := run ht hb x plan f k
    have hh : cost πN Q f (update ht hb x (plan k) g) ≤
        cost πN Q f g + cost πN Q f (update ht hb x (plan k) f) := by
      cases he : plan k with
      | inl a => exact resample_step a.2 Qc Qp f g _ (resample_fixed a.2 Qc Qp f)
      | inr L =>
        rw [he] at hk
        exact layer_step ht hb x hk f g
    rw [run, budget, sum_range_succ, mul_add, add_mul, ← budget]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (n : ℝ))).trans ?_
    rw [mul_add]
    exact add_le_add h₁ h₂

theorem run_floor {n j : ℕ} (hn : 0 < n) {f : Y}
    (h : Affordable ht hb x n j f)
    (hf : ∀ s, weight πN Q / 600000 ≤ cost πN Q f (fun _ ↦ s))
    (plan : ℕ → Move S) (k : ℕ) (ha : ∀ i < k, Legal n j (plan i))
    (hu : 28800000 * budget j plan k ≤ (n : ℝ) ^ 2) (s : ℝ) :
    weight πN Q / 2400000 ≤ cost πN Q (run ht hb x plan f k) (fun _ ↦ s) := by
  have he := (hf s).trans (test_triangle Qc Qp f (run ht hb x plan f k) s)
  have hc := sequence_cost ht hb x h plan k ha
  have hw : 0 ≤ weight πN Q := integral_nonneg fun _ ↦ (Qp _).le
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  linarith only [hc, mul_le_mul_of_nonneg_right hu hw,
    mul_le_mul_of_nonneg_left he (sq_nonneg (n : ℝ))]

variable {j M n : ℕ}

theorem licensed (hj : 30000 ≤ j) (hn : 0 < n) (he : n = 2 ^ (j - 3) * M)
    (hN : N = 4 * n - 1) (hS : ∀ i, 2 ≤ S i)
    (hQ : ∀ a, Tube (Real.log 2) (pathWeight ht hb x N a) (Q a))
    (hu : Uniform t (1 + Real.exp (-(4 * j))) ⌈Real.exp ((j : ℝ) / 3)⌉₊)
    (hr : ∀ k ≤ n, ∀ L : List Z, L.Pairwise Separate →
      ((k : ℝ) ^ 2 + 2 * k) * L.length * (2 * Real.exp (-(4 * j))) ≤ 1) :
    Affordable ht hb x n j (U n) := by
  have h₀ : 3 * n ≤ N := by omega
  have hw : 0 ≤ weight πN Q := integral_nonneg fun _ ↦ (Qp _).le
  rintro (⟨d,m⟩|L) ha
  · obtain ⟨hd,hj',hm⟩ := ha
    obtain ⟨D,h₁,h₂,h₃⟩ := round_width (M := M) hd hj'
    have hs : Mesh m n D := by
      intro i hi hi'
      obtain ⟨r,hl,hu',hr'⟩ := hm i hi hi'
      exact ⟨r,hl,by omega,hr'⟩
    have hd' : D ∣ n := he.symm ▸ h₃
    refine (consecutive_cut ht hb x N hQ h₀ hn hd' hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ hw
    change 2 * (D : ℝ) ^ 2 ≤ 12 * (d : ℝ) ^ 2
    have ht' : (D : ℝ) ≤ 2 * d := by exact_mod_cast h₂
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2, sq_nonneg (d : ℝ)]
  · obtain ⟨D,h₁,h₂,h₃⟩ := round_width (M := M) (spacing_pos j) (spacing_le hj)
    have hd' : D ∣ n := he.symm ▸ h₃
    obtain ⟨k,hk⟩ := hd'
    have hk' : 0 < k := Nat.pos_of_ne_zero fun hz ↦ by rw [hz,mul_zero] at hk; omega
    have hk'' := (Nat.le_mul_of_pos_left k ((spacing_pos j).trans_le h₁)).trans_eq hk.symm
    refine (consecutive_layer ht hb x N hQ hk hk' h₀ h₁ hS (Real.exp_pos _).le hu ha
      (hr k hk'' L ha)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hw
    change 3 * (D : ℝ) ^ 2 ≤ 12 * (spacing j : ℝ) ^ 2
    have ht' : (D : ℝ) ≤ 2 * spacing j := by exact_mod_cast h₂
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2]

def Persistent (n j : ℕ) : Prop :=
  0 < weight πN Q ∧ ∃ f : Y, Bounded f ∧ Spatial N f ∧ Interior N f ∧
    (∀ s, weight πN Q / 600000 ≤ cost πN Q f (fun _ ↦ s)) ∧
    ∀ (plan : ℕ → Move S) (k : ℕ), (∀ i < k, Legal n j (plan i)) →
      28800000 * budget j plan k ≤ (n : ℝ) ^ 2 →
      ∀ s, weight πN Q / 2400000 ≤ cost πN Q (run ht hb x plan f k) (fun _ ↦ s)

def Obstruction (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  ∃ (ht' : 0 ≤ t) (c : label l j)
    (hc : gramEig G (space l) R t (4 * j) c = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), Persistent (N := l / 2 - 1) ht' hc u (2 ^ (j - 3) * M) j

theorem hot_sweeps (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → Obstruction M j t := by
  have hv := (matrixError_summable M).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop (30000 : ℕ), uniform_comparison 4, exceeds_sqrt M,
    hv.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
      with j hj hu hm he t hβ h
  have hj' : 120 ≤ j := by omega
  let l := 2 ^ j * M
  let m := l / 2 - 1
  let n := 2 ^ (j - 3) * M
  have hl : l = 8 * n := length_identity (by omega : 3 ≤ j) M
  have hn : 0 < n := Nat.mul_pos (by positivity) (NeZero.pos M)
  have hN : m = 4 * n - 1 := by omega
  have ht' := (band_bound hj' hβ).1.le
  obtain ⟨c,hc⟩ := exists_gramEig_eq_top G (space l) R t (4 * j)
  obtain ⟨u,_,_,_,_,hw,_⟩ := hot_strip M hj' hβ h hc
  have hs : ∀ i, 2 ≤ space l i := by intro i; change 2 ≤ 2 * l; omega
  have hQ := fun a ↦ (physical_tube M hj' hβ hc u a).enlarge he.le
  obtain ⟨hp,hb',hg,hi,hf⟩ :=
    consecutive_floor ht' hc u m hQ hn hN (variance_ge ht' hc u m hw m)
  have ha := licensed (N := m) ht' hc u hj hn (show n = 2 ^ (j - 3) * M by rfl) hN hs hQ
    (hu t hβ) (fun k hk _ hL ↦ remainder_le hj (by omega : 0 < l) (by omega : k ≤ l)
      hm (list_bound hL))
  exact ⟨ht',c,hc,u,hp,_,hb',hg,hi,hf,run_floor ht' hc u hn ha hf⟩

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

/-- The same fixed multiplier is used for all sufficiently late intervals. -/
theorem wall1_of_sweep_exclusion (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ¬ Obstruction M j t) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_low M
  filter_upwards [h, hot_sweeps M] with j hj hi
  obtain ⟨t,hβ,ht'⟩ := hj
  exact ⟨t,hβ,le_of_not_gt (fun hh ↦ ht' (hi t hβ hh))⟩

theorem obstruction_if_failure (M : ℕ) [NeZero M]
    (h : ¬ TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F)) :
    ∃ᶠ j in atTop, ∀ t ∈ band j, Obstruction M j t := by
  intro hn
  refine h (wall1_of_sweep_exclusion M ?_)
  filter_upwards [hn] with j hj
  push Not at hj
  exact hj

end Aperanton.MixedWilsonSweepsOnTheTwoLoopIntervals4D
