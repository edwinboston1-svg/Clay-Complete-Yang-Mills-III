import Aperanton.AntiConcentrationOfTheWilsonActionByDirectedLinkRotations4D

/-!
# A quantitative test using only Haar volumes in fixed score intervals

Divide the real line into intervals of length 1/(1000 j) before choosing
the coupling. Compare product Haar measure for the sum of two independent
half-box scores to Haar measure for the full-box score. Count intervals
where the former exceeds 101/100 of the latter.

The rotation estimate bounds the probability of any single interval.
Strict convexity of the Wilson log partition function controls its total
weight over a grid of couplings. Consequently one may leave a positive
number of the comparisons unresolved and still obtain the trace bound.
-/

noncomputable section

open MeasureTheory Filter Topology Set Finset
open Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.ClayYangMillsDefs
open Aperanton.Psychrotes Aperanton.SwapDefectEnlargement
open Aperanton.LinkForceSchwingerDyson4D Aperanton.SU2RotationVariance
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
open Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D
  (width width_pos volume_pos volume_half volume_full)
open Aperanton.AntiConcentrationOfTheWilsonActionByDirectedLinkRotations4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (low_of_purity)

namespace Aperanton.UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D

local notation "G" => SU2Group
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

section Histogram

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

def scale (j : ℕ) := 1000 * (j : ℝ)

def cell (j : ℕ) (f : Y → ℝ) (k : ℤ) : Set Y :=
  {y | scale j * f y ∈ Set.Ico (k : ℝ) (k + 1)}

def count (μ : Measure Y) (j : ℕ) (f : Y → ℝ) (k : ℤ) := μ.real (cell j f k)

def term (μ : Measure Y) (j : ℕ) (f : Y → ℝ) (t : ℝ) (k : ℤ) :=
  count μ j f k * Real.exp (t * (k / scale j))

omit [CompactSpace Y] in
theorem cell_measurable {f : Y → ℝ} (hf : Continuous f) (j : ℕ) (k : ℤ) :
    MeasurableSet (cell j f k) :=
  measurableSet_Ico.preimage (continuous_const.mul hf).measurable

omit [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem cell_iff (f : Y → ℝ) (j : ℕ) (k : ℤ) (y : Y) :
    y ∈ cell j f k ↔ ⌊scale j * f y⌋ = k := Int.floor_eq_iff.symm

theorem partition_cells {f : Y → ℝ} (hf : Continuous f) (j : ℕ) (t : ℝ)
    (I : Finset ℤ) (hi : ∀ y, ⌊scale j * f y⌋ ∈ I) :
    partition μ f t = ∑ k ∈ I, part μ f t (cell j f k) := by
  have h : (⋃ k ∈ I, cell j f k) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, cell_iff, Set.mem_univ, iff_true]
    exact ⟨_, hi y, rfl⟩
  have hd : Set.Pairwise (I : Set ℤ) (fun k l ↦ Disjoint (cell j f k) (cell j f l)) := by
    intro k _ l _ hkl
    rw [Set.disjoint_left]
    exact fun y hy hz ↦ hkl (((cell_iff _ _ _ _).mp hy).symm.trans ((cell_iff _ _ _ _).mp hz))
  have hs := integral_biUnion_finset (s := cell j f) I
    (fun k _ ↦ cell_measurable hf j k) hd
    (fun _ _ ↦ (exp_int (μ := μ) hf t).integrableOn)
  rw [h, setIntegral_univ] at hs
  exact hs

omit [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem cell_cost {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {f : Y → ℝ} {k : ℤ} {y : Y} (hy : y ∈ cell j f k) :
    t * (k / scale j) ≤ t * f y ∧ t * f y ≤ t * (k / scale j) + 1 / 6000 := by
  obtain ⟨h₀, h₁⟩ := band_bound hj ht
  have hs : 0 < scale j := by
    have : 0 < j := by omega
    unfold scale
    positivity
  have h₂ : (k : ℝ) ≤ scale j * f y := hy.1
  have h₃ : scale j * f y < k + 1 := hy.2
  have he : t ≤ scale j / 6000 := by unfold scale; linarith only [h₁, h₀]
  constructor
  · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr (by linarith only [h₂])) h₀.le
  · field_simp
    linarith only [he, mul_lt_mul_of_pos_left h₃ h₀]

theorem weighted_bounds {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {f : Y → ℝ} (hf : Continuous f) (k : ℤ) :
    (1 - 1 / 6000) * part μ f t (cell j f k) ≤ term μ j f t k ∧
    term μ j f t k ≤ part μ f t (cell j f k) := by
  have he : term μ j f t k = ∫ _y in cell j f k, Real.exp (t * (k / scale j)) ∂μ := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  rw [he]
  constructor
  · unfold part
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((exp_int hf t).const_mul _).integrableOn
      (integrable_const _).integrableOn (cell_measurable hf j k)
    intro y hy
    have hn : (1 - 1 / 6000 : ℝ) ≤ Real.exp (-(1 / 6000)) := by
      linarith only [Real.add_one_le_exp (-(1 / 6000))]
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [(cell_cost hj ht hy).2]
  · exact setIntegral_mono_on (integrable_const _).integrableOn (exp_int hf t).integrableOn
      (cell_measurable hf j k) (fun _ h ↦ Real.exp_le_exp.mpr (cell_cost hj ht h).1)

end Histogram

section Pair

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "Ω" => linkHaar4D G N
local notation "Ω₂" => Measure.prod (linkHaar4D G N) (linkHaar4D G N)

def together (p : X × X) := score p.1 + score p.2

theorem together_cont : Continuous (together (N := N)) :=
  (score_cont.comp continuous_fst).add (score_cont.comp continuous_snd)

theorem score_abs (U : X) : |score U| ≤ 12 * sites N := by
  unfold score plaqSum
  calc
    _ ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D N, (2 : ℝ) := sum_le_sum fun _ _ ↦ su2_abs_charPlaq_le_two _
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, card_plaquette4D, ← card_site4D N, sites]
      push_cast
      ring

theorem together_partition (t : ℝ) :
    partition Ω₂ together t = partition Ω score t ^ 2 := by
  unfold partition together
  simp_rw [mul_add, Real.exp_add]
  rw [sq, integral_prod_mul
    (fun x : X ↦ Real.exp (t * score x)) (fun x : X ↦ Real.exp (t * score x))]

theorem pair_level {t : ℝ} (ha : ∀ q : ℝ, chance t (slice N t q) ≤ 20 / Real.sqrt (sites N))
    {D : Set (X × X)} (hd : MeasurableSet D) {u : ℝ}
    (h : ∀ p ∈ D, t * together p ∈ Set.Icc u (u + 1 / 16)) :
    part Ω₂ together t D ≤ 20 / Real.sqrt (sites N) * partition Ω score t ^ 2 := by
  let w := fun x : X ↦ Real.exp (t * score x)
  let c := 20 / Real.sqrt (sites N)
  let f := fun p : X × X ↦ Real.exp (t * together p)
  let Z := partition Ω score t
  have hf : Integrable (D.indicator f) Ω₂ := (exp_int together_cont t).indicator hd
  have hw : Integrable w Ω := exp_int score_cont t
  have hz : 0 < Z := wilsonPartition4D_pos G cs t N
  have h₁ (x : X) : (∫ y, D.indicator f (x,y) ∂Ω) ≤ c * Z * w x := by
    let S := slice N t (u - t * score x)
    have hs : MeasurableSet S := slice_measurable _ _
    have hh : MeasurableSet {y | (x,y) ∈ D} :=
      hd.preimage (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun y ↦ D.indicator f (x,y)) Ω := by
      have he : (fun y ↦ D.indicator f (x,y)) =
          {y | (x,y) ∈ D}.indicator (fun y ↦ w y * w x) := by
        funext y
        by_cases hxy : (x,y) ∈ D
        · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem
            (show y ∈ {y | (x,y) ∈ D} from hxy)]
          simp only [f, together, w, mul_add, Real.exp_add, mul_comm]
        · rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem
            (show y ∉ {y | (x,y) ∈ D} from hxy)]
      rw [he]
      exact (hw.mul_const _).indicator hh
    calc
      _ ≤ ∫ y, S.indicator w y * w x ∂Ω := by
        apply integral_mono hi ((hw.indicator hs).mul_const _)
        intro y
        change D.indicator f (x,y) ≤ S.indicator w y * w x
        by_cases hxy : (x,y) ∈ D
        · have hy : y ∈ S := by
            obtain ⟨h₁, h₂⟩ := h _ hxy
            simp only [together] at h₁ h₂
            constructor <;> linarith only [h₁, h₂]
          rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hy]
          simp only [f, together, w, mul_add, Real.exp_add, mul_comm, le_refl]
        · rw [Set.indicator_of_notMem hxy]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
            (Real.exp_pos _).le
      _ ≤ _ := by
        rw [integral_mul_const, integral_indicator hs]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp (ha _)) (Real.exp_pos _).le
  unfold part
  rw [← integral_indicator hd, integral_prod _ hf]
  refine (integral_mono hf.integral_prod_left ((hw.const_mul (c * Z))) h₁).trans_eq ?_
  rw [integral_const_mul, mul_assoc, sq]
  rfl

def mass (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) (k : ℤ) (t : ℝ) :=
  term ((linkHaar4D G N).prod (linkHaar4D G N)) j together t k /
    partition (linkHaar4D G N) score t ^ 2

theorem mass_nonneg (j : ℕ) (k : ℤ) (t : ℝ) : 0 ≤ mass N j k t :=
  div_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le) (sq_nonneg _)

theorem mass_le {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (k : ℤ)
    (ha : ∀ q : ℝ, chance t (slice N t q) ≤ 20 / Real.sqrt (sites N)) :
    mass N j k t ≤ 20 / Real.sqrt (sites N) := by
  have hz : 0 < partition Ω score t := wilsonPartition4D_pos G cs t N
  apply (div_le_iff₀ (pow_pos hz 2)).mpr
  refine (weighted_bounds hj ht together_cont k).2.trans ?_
  refine pair_level ha (cell_measurable together_cont j k) (u := t * (k / scale j)) ?_
  intro p hp
  obtain ⟨h₁, h₂⟩ := cell_cost hj ht hp
  exact ⟨h₁, by linarith only [h₂]⟩

end Pair

section Convexity

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

/-- Separation of tangent lines at the two ends of the short segment. -/
theorem midpoint_loss :
    ∀ᶠ j : ℕ in atTop, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) →
      ∀ x ∈ band j, ∀ y ∈ band j, x ≤ y →
        sites N / (192 * (j : ℝ) ^ 2) * ((y - x) / 2) ^ 2 ≤
          logZ N x + logZ N y - 2 * logZ N ((x + y) / 2) := by
  obtain ⟨b, hb, h⟩ := su2_tangent_separation
  have hg : Tendsto (fun j : ℕ ↦ speed * j) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop rates.1
  filter_upwards [hg.eventually (eventually_ge_atTop b), eventually_ge_atTop 120]
    with j hbj hj
  intro N _ hn x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · rw [show (x + x) / 2 = x by ring]
    linarith only [show sites N / (192 * (j : ℝ) ^ 2) * ((x - x) / 2) ^ 2 = 0 by ring]
  let u := (y - x) / 2
  let m := (x + y) / 2
  have hu : 0 < u := by unfold u; linarith
  have hm : x + u = m := by unfold u m; ring
  have he : m + u = y := by unfold u m; ring
  have h₀ : b ≤ x := hbj.trans (band_floor hx)
  have h₁ : b ≤ m := by linarith only [h₀, hm, hu]
  have h₂ : y ≤ j := by linarith only [(band_bound hj hy).2, (band_bound hj hy).1]
  have hp (z : ℝ) (hz : b ≤ z) (hl : z + u ≤ j) :
      sites N / (192 * (j : ℝ) ^ 2) / 2 * u ^ 2 ≤ penalty N z u := by
    have hz' : 0 < z + u := by linarith only [hz, hb, hu]
    unfold penalty
    gcongr
  have ha := (h x u h₀ hu N hn).2
  have hd := (h m u h₁ hu N hn).1
  rw [hm] at ha
  rw [he] at hd
  change _ * u ^ 2 ≤ _ + _ - 2 * logZ N m
  linarith only [ha, hd, hp x h₀ (by linarith only [h₂, hu, hm, he]), hp m h₁ (he.le.trans h₂)]

def mesh (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) :=
  32 * (j : ℝ) / Real.sqrt (sites N)

def point (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j i : ℕ) :=
  reference (j + 1) + (i : ℝ) * mesh N j

def size (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (j : ℕ) :=
  ⌊width j / mesh N j⌋₊ + 1

theorem mesh_pos (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] {j : ℕ} (hj : 120 ≤ j) :
    0 < mesh N j := by
  have hv := volume_pos N
  have : 0 < j := by omega
  unfold mesh
  positivity

theorem many_points (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] {j : ℕ} (hj : 120 ≤ j) :
    width j * Real.sqrt (sites N) < size N j * (32 * (j : ℝ)) := by
  have hv := Real.sqrt_pos.mpr (volume_pos N)
  have h : width j < size N j * mesh N j := by
    apply (div_lt_iff₀ (mesh_pos N hj)).mp
    rw [size, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [mesh, ← mul_div_assoc] at h
  exact (lt_div_iff₀ hv).mp h

theorem in_band {j i : ℕ} (hj : 120 ≤ j) (hi : i ∈ Finset.range (size N j)) :
    point N j i ∈ band j := by
  have hp := mesh_pos N hj
  have h : (i : ℝ) ≤ width j / mesh N j :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (Nat.floor_le (div_pos (width_pos j) hp).le)
  have he := (le_div_iff₀ hp).mp h
  unfold width at he
  unfold point
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith only [he]⟩

theorem spread {j i l : ℕ} (hj : 120 ≤ j) (hi : i ≤ l) :
    ((l - i : ℕ) : ℝ) ≤
      sites N / (192 * (j : ℝ) ^ 2) * ((point N j l - point N j i) / 2) ^ 2 := by
  have hv := volume_pos N
  have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (point N j l - point N j i) / 2 =
      ((l - i : ℕ) : ℝ) * 16 * j / Real.sqrt (sites N) := by
    rw [Nat.cast_sub hi]
    unfold point mesh
    ring
  rw [he, div_pow, Real.sq_sqrt hv.le]
  have hc : ((l - i : ℕ) : ℝ) ≤ ((l - i : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (show l - i ≤ (l - i) ^ 2 from Nat.le_self_pow (by decide) _)
  field_simp
  nlinarith only [hc, sq_nonneg ((l - i : ℕ) : ℝ)]

end Convexity

section Grid

theorem halves (n : ℕ) : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have h := geom_sum_mul (1 / 2 : ℝ) n
  have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith only [h, hp]

theorem geometric_sum {f : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ Finset.range n, ∀ l ∈ Finset.range n, i ≤ l →
      ∀ z : ℝ, z ^ 2 ≤ f i * f l → z ≤ c * (1 / 2 : ℝ) ^ (l - i))
    (hp : ∀ i, 0 ≤ f i) : ∑ i ∈ Finset.range n, f i ≤ 4 * c := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (Finset.range n) f
    ⟨0, Finset.mem_range.mpr hn⟩
  have han := Finset.mem_range.mp ha
  have h₁ : ∑ i ∈ Finset.range a, f i ≤ c * 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range a, c * (1 / 2 : ℝ) ^ (a - 1 - i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ∈ Finset.range n :=
          Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans han)
        refine (h i hin a ha (Finset.mem_range.mp hi).le (f i) ?_).trans ?_
        · rw [sq]
          exact mul_le_mul_of_nonneg_left (hm i hin) (hp i)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hc
      _ = c * ∑ i ∈ Finset.range a, (1 / 2 : ℝ) ^ i := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun i ↦ (1 / 2 : ℝ) ^ i)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (halves a) hc
  have h₂ : ∑ i ∈ Finset.Ico a n, f i ≤ c * 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc
      _ ≤ ∑ i ∈ Finset.range (n - a), c * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : a + i ∈ Finset.range n := by
          rw [Finset.mem_range] at hi ⊢
          omega
        have hl := h a ha (a + i) hin (by omega) (f (a + i))
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (hm _ hin) (hp _))
        simpa only [Nat.add_sub_cancel_left] using hl
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (halves _) hc
  rw [← Finset.sum_range_add_sum_Ico f han.le]
  linarith only [h₁, h₂]

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

theorem mass_exponential (j : ℕ) (k : ℤ) (t : ℝ) :
    mass N j k t =
      count ((linkHaar4D G N).prod (linkHaar4D G N)) j together k *
        Real.exp (t * (k / scale j) - 2 * logZ N t) := by
  have he : Real.exp (logZ N t) = partition (linkHaar4D G N) score t :=
    Real.exp_log (wilsonPartition4D_pos G cs t N)
  rw [Real.exp_sub, two_mul, Real.exp_add, he, ← sq, ← mul_div_assoc]
  rfl

theorem mass_midpoint (j : ℕ) (k : ℤ) (x y : ℝ) :
    mass N j k x * mass N j k y =
      (mass N j k ((x + y) / 2) *
        Real.exp (-(logZ N x + logZ N y - 2 * logZ N ((x + y) / 2)))) ^ 2 := by
  simp only [mass_exponential]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add, mul_pow, ← sq, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem separated_masses {j : ℕ} (k : ℤ) {x y : ℝ} {d : ℕ}
    (hs : (d : ℝ) ≤ logZ N x + logZ N y - 2 * logZ N ((x + y) / 2))
    (hm : mass N j k ((x + y) / 2) ≤ 20 / Real.sqrt (sites N))
    {z : ℝ} (he : z ^ 2 ≤ mass N j k x * mass N j k y) :
    z ≤ 20 / Real.sqrt (sites N) * (1 / 2 : ℝ) ^ d := by
  rw [mass_midpoint] at he
  have h₁ : Real.exp (-(logZ N x + logZ N y - 2 * logZ N ((x + y) / 2))) ≤
      (1 / 2 : ℝ) ^ d := by
    refine (Real.exp_le_exp.mpr (neg_le_neg hs)).trans ?_
    rw [show -(d : ℝ) = d * (-1 : ℝ) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  exact (le_of_sq_le_sq he (mul_nonneg (mass_nonneg _ _ _) (Real.exp_pos _).le)).trans
    (mul_le_mul hm h₁ (Real.exp_pos _).le (by positivity))

end Grid

theorem mass_sum :
    ∀ᶠ j : ℕ in atTop, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (∀ i, 8192 * (6 * j) ^ 2 ≤ N i) → ∀ k : ℤ,
      ∑ i ∈ Finset.range (size N j), mass N j k (point N j i) ≤ 80 / Real.sqrt (sites N) := by
  filter_upwards [eventually_ge_atTop 120, slice_bound, midpoint_loss] with j hj ha hL
  intro N _ hn k
  have hn' (a : Fin 4) : 2 ≤ N a := by
    refine le_trans ?_ (hn a)
    nlinarith only [hj]
  have hc : 0 ≤ 20 / Real.sqrt (sites N) := by positivity
  rw [show 80 / Real.sqrt (sites N) = 4 * (20 / Real.sqrt (sites N)) by ring]
  refine geometric_sum (by unfold size; omega) hc ?_ (fun _ ↦ mass_nonneg _ _ _)
  intro i hi l hl hil z hz
  have hx := in_band hj hi
  have hy := in_band hj hl
  have hxy : point N j i ≤ point N j l := by
    unfold point
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hil)
      (mesh_pos N hj).le) _
  have hm : (point N j i + point N j l) / 2 ∈ band j :=
    ⟨by linarith only [hx.1, hxy], by linarith only [hy.2, hxy]⟩
  have hs := (spread (N := N) hj hil).trans (hL N hn' _ hx _ hy hxy)
  exact separated_masses k hs (mass_le hj hm k (ha _ hm N hn)) hz

section Comparison

variable (L : ℕ) [NeZero L]

local notation "H" => boxHalf4D L
local notation "F" => boxFull4D L
local notation "ν" => linkHaar4D G (boxHalf4D L)
local notation "ν₂" => Measure.prod (linkHaar4D G (boxHalf4D L)) (linkHaar4D G (boxHalf4D L))
local notation "ω" => linkHaar4D G (boxFull4D L)

def bins (j : ℕ) : Finset ℤ :=
  let b : ℤ := 192 * (L : ℤ) ^ 4 * (1000 * (j : ℤ))
  Finset.Icc (-b) b

omit [NeZero L] in
theorem index_mem {x : ℝ} (hx : |x| ≤ 192 * (L : ℝ) ^ 4) (j : ℕ) :
    ⌊scale j * x⌋ ∈ bins L j := by
  unfold bins
  rw [Finset.mem_Icc]
  have h : |scale j * x| ≤ 192 * (L : ℝ) ^ 4 * (1000 * j) := by
    rw [scale, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1000 * (j : ℝ)), mul_comm]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact (abs_le.mp h).1
  · apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    exact (Int.floor_le _).trans (abs_le.mp h).2

theorem index_pair (j : ℕ) (p : field H × field H) :
    ⌊scale j * together p⌋ ∈ bins L j := by
  apply index_mem
  refine (abs_add_le _ _).trans ?_
  have h := add_le_add (score_abs p.1) (score_abs p.2)
  rw [volume_half] at h
  linarith only [h]

theorem index_single (j : ℕ) (U : field F) :
    ⌊scale j * score U⌋ ∈ bins L j := by
  apply index_mem
  have h := score_abs U
  rw [volume_full] at h
  linarith only [h]

theorem size_pos (j : ℕ) : 0 < ((bins L j).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, index_single L j 1⟩)

theorem pair_terms {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    (1 - 1 / 6000) * partition ν score t ^ 2 ≤
      ∑ k ∈ bins L j, term ν₂ j together t k := by
  rw [← together_partition, partition_cells together_cont j t _ (index_pair L j),
    Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ ↦ (weighted_bounds hj ht together_cont k).1)

theorem full_terms {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    ∑ k ∈ bins L j, term ω j score t k ≤ partition ω score t := by
  rw [partition_cells score_cont j t _ (index_single L j)]
  exact Finset.sum_le_sum (fun k _ ↦ (weighted_bounds hj ht score_cont k).2)

theorem term_cap {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (k : ℤ) :
    term ν₂ j together t k ≤ partition ν score t ^ 2 := by
  refine (weighted_bounds hj ht together_cont k).2.trans ?_
  rw [← together_partition]
  exact setIntegral_le_integral (exp_int together_cont t)
    (Filter.Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le))

/-- Only counts near an upper supporting line at an admissible slope
can be charged. All quantities in this test use single Haar volumes. -/
def active (j : ℕ) (k : ℤ) : Prop :=
  ∃ b ∈ band j, ∀ l ∈ bins L j, count ν₂ j together l *
    Real.exp (b * (l / scale j) - b * (k / scale j)) ≤
      100000 * (bins L j).card * count ν₂ j together k

open Classical in
def bad (j : ℕ) :=
  (bins L j).filter (fun k ↦ 101 / 100 * count ω j score k < count ν₂ j together k ∧
    active L j k)

theorem inactive_bound {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (k : ℤ) (hk : ¬ active L j k) :
    term ν₂ j together t k ≤ partition ν score t ^ 2 / (100000 * (bins L j).card) := by
  have hp := size_pos L j
  apply (le_div_iff₀ (by positivity)).mpr
  have hn : ¬ ∀ l ∈ bins L j, count ν₂ j together l *
      Real.exp (t * (l / scale j) - t * (k / scale j)) ≤
        100000 * (bins L j).card * count ν₂ j together k :=
    fun h ↦ hk ⟨t, ht, h⟩
  push Not at hn
  obtain ⟨l, -, hl⟩ := hn
  rw [Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _)] at hl
  apply le_trans _ (term_cap L hj ht l)
  unfold term
  linarith only [hl]

theorem signed_terms {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    (1 - 1 / 6000) * partition ν score t ^ 2 ≤ 101 / 100 * partition ω score t +
      partition ν score t ^ 2 / 100000 +
      ∑ k ∈ bad L j, term ν₂ j together t k := by
  classical
  let e := partition ν score t ^ 2 / (100000 * (bins L j).card)
  have he : 0 ≤ e := by unfold e; positivity
  have h (k : ℤ) (hk : k ∈ bins L j) : term ν₂ j together t k ≤
      101 / 100 * term ω j score t k + e +
      (if k ∈ bad L j then term ν₂ j together t k else 0) := by
    have hp : 0 ≤ term ω j score t k := mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    split_ifs with hbad
    · linarith only [he, hp]
    · by_cases ha : active L j k
      · have hb : count ν₂ j together k ≤ 101 / 100 * count ω j score k :=
          le_of_not_gt (fun hg ↦ hbad (Finset.mem_filter.mpr ⟨hk, hg, ha⟩))
        rw [term, term, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
          (by linarith only [he])
      · exact (inactive_bound L hj ht k ha).trans (by change e ≤ _; linarith only [hp])
  refine (pair_terms L hj ht).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
  have hx : (bins L j).filter (fun k ↦ k ∈ bad L j) = bad L j := by
    ext k
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hk ↦ ⟨(Finset.mem_filter.mp hk).1, hk⟩⟩
  have hy : ((bins L j).card : ℝ) * e = partition ν score t ^ 2 / 100000 := by
    have hc := size_pos L j
    unfold e
    field_simp
  rw [hx, hy]
  linarith only [full_terms L hj ht]

end Comparison

section Consequence

variable (L : ℕ) [NeZero L]
local notation "H" => boxHalf4D L
local notation "F" => boxFull4D L
local notation "ν" => linkHaar4D G (boxHalf4D L)
local notation "ν₂" => Measure.prod (linkHaar4D G (boxHalf4D L)) (linkHaar4D G (boxHalf4D L))
local notation "ω" => linkHaar4D G (boxFull4D L)

theorem purity_of_small_mass {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (h : ∑ k ∈ bad L j, mass H j k t ≤ 1 / 100) :
    49 / 50 ≤ Real.exp (-A t L) := by
  have hv : 0 < partition ν score t := wilsonPartition4D_pos G cs t H
  have hv' : 0 < partition ω score t := wilsonPartition4D_pos G cs t F
  unfold mass at h
  rw [← Finset.sum_div, div_le_iff₀ (pow_pos hv 2)] at h
  have he : Real.exp (-A t L) = partition ω score t / partition ν score t ^ 2 := by
    rw [swapDefect4D_of_nonneg G _ (band_bound hj ht).1.le (NeZero.pos L)]
    change Real.exp (-(2 * Real.log (partition ν score t) -
      Real.log (partition ω score t))) = _
    rw [neg_sub, Real.exp_sub, Real.exp_log hv', two_mul, Real.exp_add, Real.exp_log hv, sq]
  rw [he, le_div_iff₀ (pow_pos hv 2)]
  linarith only [h, signed_terms L hj ht, sq_nonneg (partition ν score t)]

theorem choose_point {j : ℕ} (hj : 120 ≤ j)
    (hg : ∀ k : ℤ, ∑ i ∈ Finset.range (size H j), mass H j k (point H j i) ≤
      80 / Real.sqrt (sites H))
    (hn : 256000 * (j : ℝ) * (bad L j).card ≤ sites H * width j) :
    ∃ t ∈ band j, 49 / 50 ≤ Real.exp (-A t L) := by
  have hp := volume_pos H
  have hs := Real.sqrt_pos.mpr hp
  have hw := many_points H hj
  have hi : (bad L j).card * (80 / Real.sqrt (sites H)) < size H j * (1 / 100 : ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ hs]
    have h := mul_lt_mul_of_pos_right hw hs
    rw [mul_assoc (width j), ← sq, Real.sq_sqrt hp.le] at h
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3200 * (j : ℝ))
    linarith only [hn, h]
  have hu : ∑ i ∈ Finset.range (size H j), ∑ k ∈ bad L j, mass H j k (point H j i) <
      size H j * (1 / 100 : ℝ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun k _ ↦ hg k)).trans_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact hi
  by_contra! hh
  apply (not_le_of_gt hu)
  rw [← Finset.card_range (size H j), ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.card_range]
  refine Finset.sum_le_sum ?_
  intro i hi
  have ht := in_band hj hi
  exact le_of_not_gt (fun hl ↦ (hh _ ht).not_ge (purity_of_small_mass L hj ht hl.le))

end Consequence

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

variable (M : ℕ) [NeZero M]

local notation "L" => fun j : ℕ ↦ 2 ^ j * M
local notation "Wall" => TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D G su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

theorem density_test :
    ∀ᶠ j : ℕ in atTop, 256000 * (j : ℝ) * (bad (L j) j).card ≤
      sites (boxHalf4D (L j)) * width j →
        ∃ t ∈ band j, 49 / 50 ≤ Real.exp (-A t (L j)) ∧ lowTrace M j t ≤ 1 + 1 / 94 := by
  have he := (matrixError_summable M).tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))
  filter_upwards [eventually_ge_atTop 120, mass_sum, he] with j hj hs he
  intro h
  have hl := long_side M hj
  have hd := hl.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  obtain ⟨t, ht, hp⟩ := choose_point (L j) hj (hs _ (by
    intro i
    fin_cases i
    · exact hl
    all_goals exact hd)) h
  exact ⟨t, ht, hp, low_of_purity M hj ht (le_of_lt he)
    (le_trans (by norm_num : (95 / 96 : ℝ) ^ 2 ≤ 49 / 50) hp)⟩

theorem wall1_of_counts (h : ∀ᶠ j : ℕ in atTop, 256000 * (j : ℝ) * (bad (L j) j).card ≤
    sites (boxHalf4D (L j)) * width j) : Wall := by
  apply wall1_of_low M
  filter_upwards [h, density_test M] with j hj htest
  obtain ⟨t, ht, -, hl⟩ := htest hj
  exact ⟨t, ht, hl⟩

theorem extensive_failure (h : ¬ Wall) (K : ℕ) :
    ∃ j ≥ K, sites (boxHalf4D (L j)) * width j <
      256000 * (j : ℝ) * (bad (L j) j).card := by
  by_contra! hh
  exact h (wall1_of_counts M (eventually_atTop.2 ⟨K, hh⟩))

end Aperanton.UnweightedEnergyCountsForTheTwoLoopWilsonComparison4D
