import Aperanton.ConditionalIndependenceAcrossStaggeredWilsonSlices4D
import Aperanton.AveragedSpatialSignalForFullWilsonColumnLayers4D

/-!
# One interior observable at every resampling scale

Average the gauge-invariant Wilson scores over a full interval of n
successive times. For every divisor d of n this is the mean of d
averages of stride d. Conditional prediction can use the predictors
of these shorter averages. This gives one common test against updates
of entire columns and against arbitrary spacetime updates that leave
a possibly staggered cut in each window of the chosen width.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D (variance)
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D (average average_apply average_bounded)
open Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
open Aperanton.ConditionalIndependenceAcrossStaggeredWilsonSlices4D (Cut cut_cost)
open Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Bounded)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D (spacing)

namespace Aperanton.OneInteriorWilsonAverageAtEveryResamplingScale4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sum_rows (d k : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (d * k), g i = ∑ i ∈ range k, ∑ r ∈ range d, g (d * i + r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

variable {S : Fin 3 → ℕ}

section Averages

variable {N : ℕ}
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

theorem split_average (d k : ℕ) (F : ℕ → Y) :
    average (d * k) F = average d (fun r ↦ average k fun i ↦ F (d * i + r)) := by
  ext a
  simp only [average_apply,Nat.cast_mul]
  rw [sum_rows d k (fun i ↦ F i a), sum_comm, ← Finset.mul_sum, mul_inv_rev]
  ring

theorem average_sq {d : ℕ} (hd : 0 < d) (F V : ℕ → Y) (a : Ω) :
    (d : ℝ) * (average d F a - average d V a) ^ 2 ≤
      ∑ i ∈ range d, (F i a - V i a) ^ 2 := by
  have hu := sq_sum_le_card_mul_sum_sq (s := range d) (f := fun i ↦ F i a - V i a)
  rw [card_range] at hu
  rw [average_apply, average_apply, ← mul_sub, ← sum_sub_distrib, mul_pow]
  calc
    _ = (d : ℝ)⁻¹ * (∑ i ∈ range d, (F i a - V i a)) ^ 2 := by
      have hp : (d : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := (inv_mul_le_iff₀ (show 0 < (d : ℝ) by positivity)).mpr hu

variable [∀ i, NeZero (S i)]
variable {w : History S N → ℝ} (hw : Continuous w) (hp : ∀ a, 0 < w a)

include hw hp in
theorem average_cost {d : ℕ} (hd : 0 < d) (F V : ℕ → Y) :
    (d : ℝ) * cost πN w (average d F) (average d V) ≤
      ∑ i ∈ range d, cost πN w (F i) (V i) := by
  have hc (f g : Y) : Integrable (fun a ↦ w a * (f a - g a) ^ 2) πN :=
    cInt (hw.mul ((f.continuous.sub g.continuous).pow 2))
  have hi (i : ℕ) (_ : i ∈ range d) := hc (F i) (V i)
  unfold cost
  rw [← integral_const_mul, ← integral_finsetSum _ hi]
  refine integral_mono ((hc _ _).const_mul _) (integrable_finsetSum _ hi) ?_
  intro a
  dsimp only
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (average_sq hd F V a) (hp a).le

include hw hp in
theorem average_bound {d : ℕ} (hd : 0 < d) (F V : ℕ → Y) {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < d, c * cost πN w (F i) (V i) ≤ C) :
    c * cost πN w (average d F) (average d V) ≤ C := by
  refine le_of_mul_le_mul_left ?_ (show 0 < (d : ℝ) by positivity)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (average_cost hw hp hd F V) hc).trans ?_
  rw [Finset.mul_sum]
  have ht := sum_le_sum (s := range d) fun i hi ↦ h i (mem_range.mp hi)
  simpa only [sum_const,card_range,nsmul_eq_mul] using ht

omit [∀ i, NeZero (S i)] in
theorem mask_closed (m : Mask S) {d : ℕ} {F : ℕ → Y}
    (h : ∀ i < d, Fixed m (F i)) : Fixed m (average d F) := by
  intro a b
  rw [average_apply, average_apply]
  exact congrArg (_ * ·) (sum_congr rfl fun i hi ↦ h i (mem_range.mp hi) a b)

omit [∀ i, NeZero (S i)] in
theorem layer_closed (L : List (Link3D S)) {d : ℕ} {F : ℕ → Y}
    (h : ∀ i < d, Omits L (F i)) : Omits L (average d F) := by
  intro e he a b
  rw [average_apply, average_apply]
  exact congrArg (_ * ·) (sum_congr rfl fun i hi ↦ h i (mem_range.mp hi) e he a b)

end Averages

variable [∀ i, NeZero (S i)]

section Samples

variable {t : ℝ} {p : ℕ} {b : Modes S p}
variable (ht : 0 ≤ t) (hb : gramEig G S R t p b = gramTopEig G S R t p)
  (x : Config S) (N : ℕ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "Q" => cylinder ht hb x N
local notation "Qc" => cylinder_cont ht hb x N
local notation "Qp" => cylinder_pos ht hb x N
local notation "F" => read ht hb x N

def consecutive (n : ℕ) := sampled ht hb x N n (fun i ↦ n + i)

def times (n d r i : ℕ) := n + (d * i + r)

def phase (n d k r : ℕ) := sampled ht hb x N k (times n d r)

local notation "U" => consecutive ht hb x N
local notation "B" => phase ht hb x N

theorem combine {n d k : ℕ} (he : n = d * k) :
    U n = average d (B n d k) := by
  subst n
  exact split_average d k fun i ↦ F (d * k + i)

theorem stride (n d r i : ℕ) : times n d r (i + 1) = times n d r i + d := by
  simp only [times,Nat.mul_succ]
  omega

theorem spread (n d r : ℕ) {i j : ℕ} (hi : i < j) :
    times n d r i + d ≤ times n d r j := by
  rw [← stride]
  have : d * (i + 1) ≤ d * j := Nat.mul_le_mul_left d hi
  unfold times
  omega

theorem phase_times {n d k r : ℕ} (he : n = d * k) (hk : 0 < k)
    (hr : r < d) (hn : 3 * n ≤ N) :
    ∀ i ≤ k, times n d r i ≤ N := by
  have hd := Nat.le_mul_of_pos_right d hk
  intro i hi
  have hu := Nat.mul_le_mul_left d hi
  unfold times
  omega

def Mesh (m : Mask S) (n d : ℕ) : Prop :=
  ∀ i, n ≤ i → i < 2 * n → ∃ r, i ≤ r ∧ r < i + d ∧ Cut m r

variable (hq : ∀ a : History S N, Tube (Real.log 2)
  (pathWeight ht hb x N a) (cylinder ht hb x N a))

include hq in
theorem phase_cut {n d k : ℕ} (he : n = d * k) (hk : 0 < k)
    (hn : 3 * n ≤ N) {m : Mask S} (h : Mesh m n d) {r : ℕ} (hr : r < d) :
    (k : ℝ) ^ 2 * cost πN Q (B n d k r) (resample Qc Qp m (B n d k r)) ≤
      2 * weight πN Q := by
  refine cut_cost m ht hb x hk (phase_times N he hk hr hn) ?_ hq
  intro i hi
  have hu := Nat.mul_le_mul_left d hi
  rw [Nat.mul_succ] at hu
  rw [stride]
  exact h _ (Nat.le_add_right _ _) (by unfold times; omega)

include hq in
theorem consecutive_cut {n d : ℕ} (hn : 3 * n ≤ N) (hn' : 0 < n)
    (hd : d ∣ n) {m : Mask S} (h : Mesh m n d) :
    (n : ℝ) ^ 2 * cost πN Q (U n) (resample Qc Qp m (U n)) ≤
      2 * (d : ℝ) ^ 2 * weight πN Q := by
  obtain ⟨k,he⟩ := hd
  have hp : 0 < d ∧ 0 < k := by
    constructor
    · by_contra! hz
      have : d = 0 := by omega
      simp [this] at he
      omega
    · by_contra! hz
      have : k = 0 := by omega
      simp [this] at he
      omega
  let V := fun r ↦ resample Qc Qp m (B n d k r)
  have hv : Fixed m (average d V) :=
    mask_closed m fun _ _ ↦ resample_fixed m Qc Qp _
  have ha := average_bound Qc Qp hp.1 (B n d k) V (sq_nonneg (k : ℝ))
    (fun _ hr ↦ phase_cut ht hb x N hq he hp.2 hn h hr)
  rw [← combine ht hb x N he] at ha
  have hh := resample_step m Qc Qp (U n) (U n) _ hv
  have hz : cost πN Q (U n) (U n) = 0 := by simp [cost]
  rw [hz,zero_add] at hh
  have hb' := (mul_le_mul_of_nonneg_left hh (sq_nonneg (k : ℝ))).trans ha
  have h₀ : (n : ℝ) ^ 2 = (d : ℝ) ^ 2 * (k : ℝ) ^ 2 := by rw [he,Nat.cast_mul,mul_pow]
  rw [h₀,mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb' (sq_nonneg _)

include hq in
theorem phase_layer {n d k j : ℕ} (he : n = d * k) (hk : 0 < k)
    (hn : 3 * n ≤ N) (hd : spacing j ≤ d) (hS : ∀ i, 2 ≤ S i)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : Uniform t (1 + ε) ⌈Real.exp ((j : ℝ) / 3)⌉₊)
    {L : List (Link3D S)} (hL : L.Pairwise Separate)
    (herr : ((k : ℝ) ^ 2 + 2 * k) * L.length * (2 * ε) ≤ 1) {r : ℕ} (hr : r < d) :
    (k : ℝ) ^ 2 * cost πN Q (B n d k r) (layer ht hb x L (B n d k r)) ≤
      3 * weight πN Q := by
  have hm : ∀ i < k, times n d r i ≤ times n d r (i + 1) := by
    intro i _
    rw [stride]
    omega
  have hh {i l : ℕ} (hi : i < l) : times n d r i + spacing j ≤ times n d r l :=
    by have := spread n d r hi; omega
  have hs : ∀ i < k, ∀ l ≤ k, i ≠ l →
      times n d r i + spacing j ≤ times n d r l ∨ times n d r l + spacing j ≤ times n d r i :=
    fun _ _ _ _ h ↦ (lt_or_gt_of_ne h).imp hh hh
  refine (sampled_layer ht hb x N hq hS hε hu (d := spacing j) rfl hk
    (phase_times N he hk hr hn) hm hs hL).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [herr])
    (integral_nonneg fun _ ↦ (Qp _).le)

include hq in
theorem consecutive_layer {n d k j : ℕ} (he : n = d * k) (hk : 0 < k)
    (hn : 3 * n ≤ N) (hd : spacing j ≤ d) (hS : ∀ i, 2 ≤ S i)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : Uniform t (1 + ε) ⌈Real.exp ((j : ℝ) / 3)⌉₊)
    {L : List (Link3D S)} (hL : L.Pairwise Separate)
    (herr : ((k : ℝ) ^ 2 + 2 * k) * L.length * (2 * ε) ≤ 1) :
    (n : ℝ) ^ 2 * cost πN Q (U n) (layer ht hb x L (U n)) ≤
      3 * (d : ℝ) ^ 2 * weight πN Q := by
  have hd' := lt_of_lt_of_le
    (Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.spacing_pos j) hd
  let V := fun r ↦ layer ht hb x L (B n d k r)
  have hv : Omits L (average d V) :=
    layer_closed L fun _ _ ↦ layer_omits ht hb x hL _
  have ha := average_bound Qc Qp hd' (B n d k) V (sq_nonneg (k : ℝ))
    (fun _ hr ↦ phase_layer ht hb x N hq he hk hn hd hS hε hu hL herr hr)
  rw [← combine ht hb x N he] at ha
  have hh : cost πN Q (U n) (layer ht hb x L (U n)) ≤ cost πN Q (U n) (average d V) :=
    (le_add_of_nonneg_right
      (show 0 ≤ cost πN Q (layer ht hb x L (U n)) (average d V) from
        integral_nonneg fun _ ↦ mul_nonneg (Qp _).le (sq_nonneg _))).trans_eq
          (layer_best ht hb x hL _ _ hv)
  have hb' := (mul_le_mul_of_nonneg_left hh (sq_nonneg (k : ℝ))).trans ha
  have h₀ : (n : ℝ) ^ 2 = (d : ℝ) ^ 2 * (k : ℝ) ^ 2 := by rw [he,Nat.cast_mul,mul_pow]
  rw [h₀,mul_assoc, mul_comm 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb' (sq_nonneg _)

include hq in
theorem consecutive_floor {n : ℕ} (hn : 0 < n) (he : N = 4 * n - 1)
    (hv : gramTopEig G S R t p / 300000 ≤ variance ht hb x N N) :
    0 < weight πN Q ∧ Bounded (U n) ∧ Spatial N (U n) ∧ Interior N (U n) ∧
      ∀ s, weight πN Q / 600000 ≤ cost πN Q (U n) (fun _ ↦ s) := by
  have hτ : ∀ i ≤ n, n + i ≤ N := by intro i hi; omega
  refine ⟨(gramTopEig_pos G R ht _ _).trans_le (mass_bounds ht hb x N hq).1,
    average_bounded hn (fun _ _ ↦ read_bounded ht hb x N _),
    sampled_spatial ht hb x N (τ := fun i ↦ n + i) hτ,
    sampled_interior ht hb x N (τ := fun i ↦ n + i) ?_,
    sampled_floor ht hb x N hq hn (τ := fun i ↦ n + i) hτ hv⟩
  intro i hi
  omega

end Samples

end Aperanton.OneInteriorWilsonAverageAtEveryResamplingScale4D
