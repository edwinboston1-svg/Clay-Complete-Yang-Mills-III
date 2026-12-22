import Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D

/-!
# Consecutive discrepancies in unweighted SU(2) Wilson energy volumes

Measure scores in cells of width 1/(1000 j). At the left end of each
cell compare its half-pair Haar volume with 101/100 times its full-box
Haar volume. Mark only the larger half-pair cells that also pass the
supporting-line test.

A small full-to-pair partition ratio forces many starting indices of
long consecutive runs of marked cells. This comes from the total
variation under one-cell shifts of the two probability laws. A second
count sums over the grid of couplings with the help of the tangent
separation of the half-box pressure.
-/

noncomputable section

open MeasureTheory Filter Topology Set Finset
open Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.ClayYangMillsDefs
open Aperanton.LinkForceSchwingerDyson4D Aperanton.SU2RotationVariance
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
open Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D
  (width width_pos volume_pos volume_half volume_full)
open Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D
open Aperanton.UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (low_of_purity)

namespace Aperanton.ConsecutiveHaarVolumeDiscrepanciesInTheWilsonComparison4D

local notation "G" => SU2Group
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

section Discrete

/-- At every finite collection of indices take one simultaneous shift. -/
def Stable (p : ℤ → ℝ) (c : ℝ) :=
  ∀ I : Finset ℤ, |∑ k ∈ I, (p (k + 1) - p k)| ≤ c

theorem variation {p : ℤ → ℝ} {c : ℝ} (h : Stable p c) (I : Finset ℤ) :
    ∑ k ∈ I, |p (k + 1) - p k| ≤ 2 * c := by
  classical
  let J := fun k ↦ 0 ≤ p (k + 1) - p k
  have he : ∑ k ∈ I, |p (k + 1) - p k| =
      ∑ k ∈ I.filter J, (p (k + 1) - p k) -
      ∑ k ∈ I.filter (fun k ↦ ¬ J k), (p (k + 1) - p k) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 0 ≤ p (k + 1) - p k
    · simp only [J, hk, ↓reduceIte, not_true_eq_false, sub_zero, abs_of_nonneg]
    · simp only [J, hk, ↓reduceIte, not_false_eq_true, zero_sub, abs_of_neg (lt_of_not_ge hk)]
  rw [he]
  linarith only [(abs_le.mp (h (I.filter J))).2,
    (abs_le.mp (h (I.filter (fun k ↦ ¬ J k)))).1]

def expense (p : ℤ → ℝ) (m : ℕ) (k : ℤ) :=
  ∑ i ∈ Finset.range m, |p (k + i + 1) - p (k + i)|

theorem expense_nonneg (p : ℤ → ℝ) (m : ℕ) (k : ℤ) : 0 ≤ expense p m k :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

theorem shifted_le (p : ℤ → ℝ) (k : ℤ) {m i : ℕ} (hi : i ≤ m) :
    p k ≤ p (k + i) + expense p m k := by
  have h : |p (k + i) - p k| ≤ expense p m k := by
    have he : (∑ r ∈ Finset.range i, (p (k + r + 1) - p (k + r))) =
        p (k + i) - p k := by
      simpa only [Nat.cast_zero, Nat.cast_succ, ← add_assoc,
        add_zero] using Finset.sum_range_sub (fun r : ℕ ↦ p (k + r)) i
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun _ _ _ ↦ abs_nonneg _)
  linarith only [(abs_le.mp h).1]

theorem expenses {p : ℤ → ℝ} {c : ℝ} (h : Stable p c) (I : Finset ℤ) (m : ℕ) :
    ∑ k ∈ I, expense p m k ≤ m * (2 * c) := by
  unfold expense
  rw [Finset.sum_comm]
  have he (i : ℕ) : ∑ k ∈ I, |p (k + i + 1) - p (k + i)| ≤ 2 * c := by
    have hh := variation h (I.image (fun k ↦ k + (i : ℤ)))
    rwa [Finset.sum_image (fun _ _ _ _ he ↦ add_right_cancel he)] at hh
  refine (Finset.sum_le_sum (fun i _ ↦ he i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem stable_difference {p q : ℤ → ℝ} {c : ℝ} (hp : Stable p c) (hq : Stable q c) :
    Stable (fun k ↦ p k - 991 / 1000 * q k) (2 * c) := by
  intro I
  have he : (∑ k ∈ I, (p (k + 1) - 991 / 1000 * q (k + 1) -
      (p k - 991 / 1000 * q k))) =
      (∑ k ∈ I, (p (k + 1) - p k)) - 991 / 1000 * ∑ k ∈ I, (q (k + 1) - q k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hp I)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (hq I)
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

def starts (I J : Finset ℤ) (m : ℕ) :=
  I.filter (fun k ↦ ∀ i ∈ Finset.range m, k + (i : ℤ) ∈ J)

theorem run_mass {p q : ℤ → ℝ} {c : ℝ} (hp : Stable p c) (hq : Stable q c)
    {I J : Finset ℤ} (hi : 0 < (I.card : ℝ)) (hs : ∑ k ∈ I, p k = 1)
    (hs' : ∑ k ∈ I, q k = 1) (hn : ∀ k, 0 ≤ q k)
    (h : ∀ k ∉ J, p k - 991 / 1000 * q k ≤ 1 / (50000 * I.card))
    {m : ℕ} (hm : m * (4 * c) ≤ 3 / 1000) :
    59 / 10000 ≤ ∑ k ∈ starts I J m, p k := by
  let r := fun k ↦ p k - 991 / 1000 * q k
  let d := 1 / (50000 * (I.card : ℝ))
  have hd : 0 ≤ d := by unfold d; positivity
  have he (k : ℤ) (hk : k ∈ I) : r k ≤
      (if k ∈ starts I J m then p k else 0) + d + expense r m k := by
    by_cases ha : k ∈ starts I J m
    · rw [ite_eq_left ha]
      unfold r
      linarith only [hn k, hd, expense_nonneg (fun l ↦ p l - 991 / 1000 * q l) m k]
    rw [ite_eq_right ha, zero_add]
    have hb : ¬ ∀ i ∈ Finset.range m, k + (i : ℤ) ∈ J :=
      fun hb ↦ ha (Finset.mem_filter.mpr ⟨hk, hb⟩)
    push Not at hb
    obtain ⟨i, hi, hg⟩ := hb
    exact (shifted_le r k (Finset.mem_range.mp hi).le).trans
      (add_le_add_left (h _ hg) _)
  have ht := Finset.sum_le_sum he
  have hx : I.filter (fun k ↦ k ∈ starts I J m) = starts I J m := by
    ext k
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  have hu : ∑ k ∈ I, r k = 1 - 991 / 1000 := by
    unfold r
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hs', mul_one]
  rw [hu, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, hx,
    Finset.sum_const, nsmul_eq_mul] at ht
  have hc : (I.card : ℝ) * d = 1 / 50000 := by unfold d; field_simp
  have hv : ∑ k ∈ I, expense r m k ≤ m * (2 * (2 * c)) :=
    expenses (stable_difference hp hq) I m
  linarith only [ht, hc, hv, hm]

end Discrete

section Cells

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {P : Measure Y} [IsFiniteMeasure P]

def weight (P : Measure Y) (j : ℕ) (f : Y → ℝ) (t : ℝ) (k : ℤ) :=
  part P f t (cell j f k) / partition P f t

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure P] in
theorem weight_nonneg {f : Y → ℝ} (j : ℕ) (t : ℝ) (k : ℤ) : 0 ≤ weight P j f t k :=
  div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

theorem unit_mass {f : Y → ℝ} (hf : Continuous f) (j : ℕ) (t : ℝ)
    (I : Finset ℤ) (hi : ∀ y, ⌊scale j * f y⌋ ∈ I) (hp : 0 < partition P f t) :
    ∑ k ∈ I, weight P j f t k = 1 := by
  unfold weight
  rw [← Finset.sum_div, ← partition_cells hf j t I hi, div_self hp.ne']

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsFiniteMeasure P] in
theorem outside_mass {f : Y → ℝ} (j : ℕ) (t : ℝ)
    (I : Finset ℤ) (hi : ∀ y, ⌊scale j * f y⌋ ∈ I) {k : ℤ} (hk : k ∉ I) :
    weight P j f t k = 0 := by
  have he : cell j f k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    exact hk ((cell_iff _ _ _ _).mp hy ▸ hi y)
  rw [weight, part, he, setIntegral_empty, zero_div]

def staircase (j : ℕ) (t : ℝ) (I : Finset ℤ) :=
  {x : ℝ | ⌊scale j * (x / t)⌋ ∈ I}

theorem measurable_staircase (j : ℕ) (t : ℝ) (I : Finset ℤ) :
    MeasurableSet (staircase j t I) :=
  I.finite_toSet.measurableSet.preimage
    (measurable_const.mul (measurable_id'.div_const t)).floor

theorem shift_cells {f : Y → ℝ} (hf : Continuous f) {j : ℕ} (hj : 0 < scale j)
    {t : ℝ} (ht : 0 < t) (I : Finset ℤ) (r : ℤ) :
    shifted P f t (-(t / scale j * r)) (staircase j t I) =
      ∑ k ∈ I, weight P j f t (k + r) := by
  have he : {y | t * f y + -(t / scale j * r) ∈ staircase j t I} =
      ⋃ k ∈ I, cell j f (k + r) := by
    ext y
    have h : scale j * ((t * f y + -(t / scale j * r)) / t) = scale j * f y - r := by
      field_simp
      ring
    simp only [staircase, Set.mem_ofPred_eq, h, Int.floor_sub_intCast, Set.mem_iUnion, cell_iff]
    constructor
    · exact fun hx ↦ ⟨_, hx, (sub_add_cancel _ _).symm⟩
    · rintro ⟨k, hk, he⟩
      rwa [he, add_sub_cancel_right]
  have hd : Set.Pairwise (I : Set ℤ) (fun k l ↦
      Disjoint (cell j f (k + r)) (cell j f (l + r))) := by
    intro k _ l _ hkl
    rw [Set.disjoint_left]
    intro y hy hz
    exact hkl (add_right_cancel (((cell_iff _ _ _ _).mp hy).symm.trans
      ((cell_iff _ _ _ _).mp hz)))
  unfold shifted weight part
  rw [he, ← Finset.sum_div]
  exact congrArg (fun z ↦ z / partition P f t)
    (integral_biUnion_finset (s := fun k ↦ cell j f (k + r)) I
      (fun k _ ↦ cell_measurable hf j _) hd
      (fun _ _ ↦ (exp_int (μ := P) hf t).integrableOn))

theorem stable_cells {f : Y → ℝ} (hf : Continuous f) {j : ℕ} (hj : 120 ≤ j)
    {t : ℝ} (ht : t ∈ band j) {V : ℝ}
    (h : ∀ (a : ℝ) (D : Set ℝ), MeasurableSet D →
      |shifted P f t a D - shifted P f t 0 D| ≤ (52 * |a| + 128) / Real.sqrt V) :
    Stable (weight P j f t) (129 / Real.sqrt V) := by
  intro I
  obtain ⟨ht₀, ht₁⟩ := band_bound hj ht
  have hs : 0 < scale j := by
    unfold scale
    have : 0 < j := by omega
    positivity
  have he : t / scale j ≤ 1 / 6000 := by
    rw [div_le_iff₀ hs]
    unfold scale
    linarith only [ht₁, ht₀]
  have hp := shift_cells (P := P) hf hs ht₀ I 1
  have hq := shift_cells (P := P) hf hs ht₀ I 0
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, neg_zero, add_zero] at hp hq
  rw [Finset.sum_sub_distrib, ← hp, ← hq]
  refine (h _ _ (measurable_staircase j t I)).trans ?_
  rw [abs_neg, abs_of_pos (div_pos ht₀ hs)]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (Real.sqrt_nonneg _)

end Cells

section Wilson

variable (L : ℕ) [NeZero L]
local notation "H" => boxHalf4D L
local notation "F" => boxFull4D L
local notation "ν" => linkHaar4D G (boxHalf4D L)
local notation "ν₂" => Measure.prod (linkHaar4D G (boxHalf4D L)) (linkHaar4D G (boxHalf4D L))
local notation "ω" => linkHaar4D G (boxFull4D L)

def depth (L : ℕ) := L ^ 2 / 100000

def runs (j : ℕ) := starts (bins L j) (bad L j) (depth L)

theorem depth_cost :
    (depth L : ℝ) * (4 * (129 / Real.sqrt (sites H))) ≤ 3 / 1000 := by
  have hv := volume_pos H
  have hx : (depth L : ℝ) * 100000 ≤ (L : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (L ^ 2) 100000
  have hl : 2 * (L : ℝ) ^ 2 ≤ Real.sqrt (sites H) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hv.le, volume_half]
    nlinarith only [sq_nonneg ((L : ℝ) ^ 2)]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hv)]
  linarith only [hx, hl, sq_nonneg (L : ℝ)]

theorem small_pair {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (k : ℤ) :
    (1 - 1 / 6000) * weight ν₂ j together t k ≤ mass H j k t := by
  unfold weight mass
  rw [together_partition, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weighted_bounds hj ht together_cont k).1 (sq_nonneg _)

theorem split_partition {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-A t L) = partition ω score t / partition ν score t ^ 2 := by
  have hv : 0 < partition ν score t := wilsonPartition4D_pos G cs t H
  have hw : 0 < partition ω score t := wilsonPartition4D_pos G cs t F
  rw [swapDefect4D_of_nonneg G _ ht (NeZero.pos L)]
  change Real.exp (-(2 * Real.log (partition ν score t) -
    Real.log (partition ω score t))) = _
  rw [neg_sub, Real.exp_sub, Real.exp_log hw, two_mul, Real.exp_add, Real.exp_log hv, sq]

theorem good_volume {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (k : ℤ)
    (he : Real.exp (-A t L) < 49 / 50)
    (hk : count ν₂ j together k ≤ 101 / 100 * count ω j score k) :
    weight ν₂ j together t k ≤ 991 / 1000 * weight ω j score t k := by
  have hw : 0 < partition ω score t := wilsonPartition4D_pos G cs t F
  have h₁ : mass H j k t ≤ 101 / 100 * weight ω j score t k * Real.exp (-A t L) := by
    rw [split_partition L (band_bound hj ht).1.le, weight, ← mul_div_assoc (101 / 100 : ℝ),
      div_mul_div_cancel₀ hw.ne']
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_bounds hj ht score_cont k).2
      (by norm_num))
    unfold term
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
  have hp : 0 ≤ weight ω j score t k := weight_nonneg _ _ _
  linarith only [small_pair L hj ht k, h₁, hp, mul_le_mul_of_nonneg_left he.le hp]

open Classical in
theorem good_bound {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (he : Real.exp (-A t L) < 49 / 50) (k : ℤ) (hk : k ∉ bad L j) :
    weight ν₂ j together t k - 991 / 1000 * weight ω j score t k ≤
      1 / (50000 * (bins L j).card) := by
  have hp : 0 ≤ weight ω j score t k := weight_nonneg _ _ _
  have hc := size_pos L j
  have hq : 0 < 1 / (50000 * ((bins L j).card : ℝ)) := by positivity
  by_cases hi : k ∈ bins L j
  · by_cases ha : active L j k
    · have hl : count ν₂ j together k ≤ 101 / 100 * count ω j score k :=
        le_of_not_gt fun h ↦ hk (Finset.mem_filter.mpr ⟨hi, h, ha⟩)
      linarith only [good_volume L hj ht k he hl, hq]
    have hv : 0 < partition ν score t := wilsonPartition4D_pos G cs t H
    have hm : mass H j k t ≤ 1 / (100000 * (bins L j).card) := by
      rw [mass, div_le_iff₀ (pow_pos hv 2), one_div, inv_mul_eq_div]
      exact inactive_bound L hj ht k ha
    have hh : (1 : ℝ) / (50000 * (bins L j).card) = 2 * (1 / (100000 * (bins L j).card)) := by
      field_simp
      ring
    linarith only [hh, hm, small_pair L hj ht k, hp, hq]
  · rw [outside_mass j t _ (index_pair L j) hi]
    linarith only [hp, hq]

theorem hot_run {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (h₁ : Stable (weight ν₂ j together t) (129 / Real.sqrt (sites H)))
    (h₂ : Stable (weight ω j score t) (129 / Real.sqrt (sites H)))
    (he : Real.exp (-A t L) < 49 / 50) :
    1 / 200 ≤ ∑ k ∈ runs L j, mass H j k t := by
  have hv : 0 < partition ν₂ together t := by
    rw [together_partition]
    exact pow_pos (wilsonPartition4D_pos G cs t H) _
  have hw : 0 < partition ω score t := wilsonPartition4D_pos G cs t F
  have hr : 59 / 10000 ≤ ∑ k ∈ runs L j, weight ν₂ j together t k :=
    run_mass h₁ h₂ (size_pos L j) (unit_mass together_cont j t _ (index_pair L j) hv)
      (unit_mass score_cont j t _ (index_single L j) hw) (weight_nonneg j t)
      (good_bound L hj ht he) (depth_cost L)
  have h := Finset.sum_le_sum (s := runs L j) (fun k _ ↦ small_pair L hj ht k)
  rw [← Finset.mul_sum] at h
  linarith only [h, hr]

theorem late_runs :
    ∀ᶠ j : ℕ in atTop, ∀ (L : ℕ) [NeZero L], 8192 * (6 * j) ^ 2 ≤ L →
      ∀ t ∈ band j, Real.exp (-A t L) < 49 / 50 →
      1 / 200 ≤ ∑ k ∈ runs L j, mass (boxHalf4D L) j k t := by
  filter_upwards [pair_shift, event_shift, eventually_ge_atTop 120] with j hp hq hj
  intro L _ hl t ht
  have hd := hl.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  apply hot_run L hj ht
  · exact stable_cells together_cont hj ht (hp t ht (boxHalf4D L) (by
      intro i
      fin_cases i
      · exact hl
      all_goals exact hd))
  · apply stable_cells score_cont hj ht
    intro a D hD
    rw [shifted_law _ _ _ hD, shifted_law _ _ _ hD]
    refine (hq t ht (boxFull4D L) (by intro i; fin_cases i <;> exact hd) a D hD).trans ?_
    have hv : sites (boxHalf4D L) ≤ sites (boxFull4D L) := by
      rw [volume_half, volume_full]
      nlinarith only [sq_nonneg ((L : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (volume_pos _))
      (Real.sqrt_le_sqrt hv)

end Wilson

section Grid

theorem runs_required :
    ∀ᶠ j : ℕ in atTop, ∀ (L : ℕ) [NeZero L], 8192 * (6 * j) ^ 2 ≤ L →
      (∀ t ∈ band j, Real.exp (-A t L) < 49 / 50) →
        sites (boxHalf4D L) * width j < 512000 * (j : ℝ) * (runs L j).card := by
  filter_upwards [late_runs, mass_sum, eventually_ge_atTop 120] with j hr hs hj
  intro L _ hl he
  let N := boxHalf4D L
  have hn (i : Fin 4) : 8192 * (6 * j) ^ 2 ≤ N i := by
    have hd := hl.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    fin_cases i
    · exact hl
    all_goals exact hd
  have ht : size N j * (1 / 200 : ℝ) ≤ (runs L j).card * (80 / Real.sqrt (sites N)) := by
    have h₁ (i : ℕ) (hi : i ∈ Finset.range (size N j)) :
        1 / 200 ≤ ∑ k ∈ runs L j, mass N j k (point N j i) := by
      have hi' := in_band hj hi
      exact hr L hl _ hi' (he _ hi')
    have h := Finset.sum_le_sum h₁
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at h
    refine h.trans ((Finset.sum_le_sum (fun k _ ↦ hs N hn k)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hv := volume_pos N
  have hw := mul_lt_mul_of_pos_right (many_points N hj) (Real.sqrt_pos.mpr hv)
  rw [mul_assoc (width j), ← sq, Real.sq_sqrt hv.le] at hw
  rw [← mul_div_assoc _ (80 : ℝ), le_div_iff₀ (Real.sqrt_pos.mpr hv)] at ht
  change sites N * width j < _
  linarith only [hw, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) j)]

theorem trace_from_runs (M : ℕ) [NeZero M] :
    ∀ᶠ j : ℕ in atTop, 512000 * (j : ℝ) * (runs (2 ^ j * M) j).card ≤
      sites (boxHalf4D (2 ^ j * M)) * width j →
        ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94 := by
  have he := (matrixError_summable M).tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))
  filter_upwards [eventually_ge_atTop 120, runs_required, he] with j hj h he
  intro hr
  have hn : ¬ ∀ t ∈ band j, Real.exp (-A t (2 ^ j * M)) < 49 / 50 :=
    fun hs ↦ hr.not_gt (h _ (long_side M hj) hs)
  push Not at hn
  obtain ⟨t, ht, hp⟩ := hn
  exact ⟨t, ht, low_of_purity M hj ht (le_of_lt he)
    (le_trans (by norm_num : (95 / 96 : ℝ) ^ 2 ≤ 49 / 50) hp)⟩

local notation "Wall" => TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D G su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

theorem wall1_of_runs (M : ℕ) [NeZero M]
    (h : ∀ᶠ j : ℕ in atTop, 512000 * (j : ℝ) * (runs (2 ^ j * M) j).card ≤
      sites (boxHalf4D (2 ^ j * M)) * width j) : Wall := by
  apply wall1_of_low M
  filter_upwards [h, trace_from_runs M] with j hj ht
  exact ht hj

/-- One interval works for the full range of sides simultaneously. -/
theorem simultaneous_obstruction (h : ¬ Wall) (B K : ℕ) :
    ∃ j ≥ K, ∀ (L : ℕ) [NeZero L], 8192 * (6 * j) ^ 2 ≤ L → L ≤ 2 ^ j * B →
      8 * (L : ℝ) ^ 4 * speed * logWeight ^ 2 <
        512000 * (j : ℝ) ^ 3 * (runs L j).card := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp runs_required
  obtain ⟨j, hj, hx⟩ := late_hot_intervals_of_failure h B (max K (max J 120))
  refine ⟨j, by omega, ?_⟩
  intro L _ hl hb
  have hs (t : ℝ) (ht : t ∈ band j) : Real.exp (-A t L) < 49 / 50 := by
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [hx L (NeZero.pos L) hb t ht, Real.add_one_le_exp (A t L)]
  have hv := hJ j (by omega) L hl hs
  rw [volume_half] at hv
  have hwp := ACommonEnergyWindowForTheTwoWilsonBoxes4D.width_lower (j := j) (by omega)
  have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity)] at hwp
  linarith only [mul_lt_mul_of_pos_right hv (pow_pos hp 2),
    mul_le_mul_of_nonneg_left hwp (by positivity : 0 ≤ 8 * (L : ℝ) ^ 4)]

open Classical in
theorem marked_run {L j : ℕ} [NeZero L] {k : ℤ} (h : k ∈ runs L j)
    {i : ℕ} (hi : i < L ^ 2 / 100000) :
    let H := linkHaar4D G (boxHalf4D L)
    let F := linkHaar4D G (boxFull4D L)
    101 / 100 * count F j score (k + i) < count (H.prod H) j together (k + i) ∧
      active L j (k + i) := by
  exact (Finset.mem_filter.mp ((Finset.mem_filter.mp h).2 i (Finset.mem_range.mpr hi))).2

end Grid

end Aperanton.ConsecutiveHaarVolumeDiscrepanciesInTheWilsonComparison4D
