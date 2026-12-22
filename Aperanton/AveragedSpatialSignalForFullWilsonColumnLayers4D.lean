import Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D

/-!
# A spatial signal stable under resampling entire layers

A hot retained trace forces one gauge-invariant observable built from
spatial slices only. The same observable has order-one variance and
small conditional variance for every list of mutually separated
spatial columns. In particular each of the six spatial colours can
be updated as a single layer.

The number of sampled slices grows as exp(7j/20). The cost is of
order exp(-7j/10) after normalization, summable even after multiplying
by the side of the box. Both the placement and the error estimates
use the fixed two-loop intervals.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D (strip variance)
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (exceeds_sqrt)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D (spacing spacing_pos)
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Bounded uniform_comparison)
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D (average_bounded)
open Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound matrixError matrixError_summable wall1_of_low)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.AveragedSpatialSignalForFullWilsonColumnLayers4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep

def count (j : ℕ) := ⌈Real.exp ((j : ℝ) * (7 / 20))⌉₊
def rate (j : ℕ) := 3 * Real.exp ((j : ℝ) * (-7 / 10))
def times (j N i : ℕ) := (N - 1) / 4 + i * spacing j

theorem count_pos (j : ℕ) : 0 < count j := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem rate_pos (j : ℕ) : 0 < rate j := mul_pos (by norm_num) (Real.exp_pos _)

theorem count_rate (j : ℕ) : 3 ≤ (count j : ℝ) ^ 2 * rate j := by
  have he := Nat.le_ceil (Real.exp ((j : ℝ) * (7 / 20)))
  unfold count rate
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (by positivity))
  rw [sq, mul_left_comm _ 3, ← Real.exp_add, ← Real.exp_add,
    show (j : ℝ) * (7 / 20) + j * (7 / 20) + j * (-7 / 10) = 0 by ring, Real.exp_zero]
  exact le_of_eq (mul_one _).symm

theorem total_summable (M : ℕ) :
    Summable (fun j : ℕ ↦ (↑(2 ^ j * M : ℕ) : ℝ) * rate j) := by
  let a := Real.log 2 + -7 / 10
  have ha : a < 0 := by unfold a; linarith only [Real.log_two_lt_d9]
  have h := (Real.summable_exp_nat_mul_iff.mpr ha).mul_left (3 * (M : ℝ))
  refine h.congr fun j ↦ ?_
  unfold a rate
  push_cast
  rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  ring

theorem ceil_twice {x : ℝ} (h : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
  have h₁ := Real.one_le_exp h
  linarith only [Nat.ceil_lt_add_one (Real.exp_pos x).le, h₁]

theorem fits {j M : ℕ} [NeZero M] (hj : 30000 ≤ j) :
    8 * (count j * spacing j) ≤ 2 ^ j * M := by
  have hj' : (30000 : ℝ) ≤ j := by exact_mod_cast hj
  have hh : 192 ≤ Real.exp ((j : ℝ) * (Real.log 2 - (7 / 20 + 1 / 3))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hj', mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) j)]
  have h₁ : ((count j : ℕ) : ℝ) ≤ 2 * Real.exp ((j : ℝ) * (7 / 20)) := ceil_twice (by positivity)
  have h₂ : ((spacing j : ℕ) : ℝ) ≤ 12 * Real.exp ((j : ℝ) / 3) := by
    unfold spacing
    push_cast
    linarith only [ceil_twice (show 0 ≤ (j : ℝ) / 3 by positivity),
      Real.one_le_exp (show 0 ≤ (j : ℝ) / 3 by positivity)]
  have he : (8 : ℝ) * (count j * (spacing j : ℝ)) ≤ 2 ^ j := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
    calc
      _ = 192 * (Real.exp ((j : ℝ) * (7 / 20)) * Real.exp ((j : ℝ) / 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (2 : ℝ) ^ j := by
        rw [← Real.exp_add, ← Real.exp_add,
          show (j : ℝ) * (Real.log 2 - (7 / 20 + 1 / 3)) + (j * (7 / 20) + j / 3) =
            j * Real.log 2 by ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact le_trans (show 8 * (count j * spacing j) ≤ 2 ^ j by exact_mod_cast he)
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne M)))

theorem fits_times {j M : ℕ} [NeZero M] (hj : 30000 ≤ j) {i : ℕ} (hi : i ≤ count j) :
    let N := 2 ^ j * M / 2 - 1
    (N - 1) / 4 ≤ times j N i ∧ times j N i + (N - 1) / 4 ≤ N := by
  intro N
  have h₁ := fits (M := M) hj
  have h₂ := Nat.mul_le_mul_right (spacing j) hi
  have h₃ := Nat.mul_pos (count_pos j) (spacing_pos j)
  unfold times
  omega

theorem times_apart (j N : ℕ) {i l : ℕ} (hi : i < l) :
    times j N i + spacing j ≤ times j N l := by
  have hh := Nat.mul_le_mul_right (spacing j) hi
  rw [Nat.succ_mul] at hh
  unfold times
  omega

theorem small_remainder {j L : ℕ} (hj : 30000 ≤ j) (hL : 0 < L)
    (hl : count j ≤ L) (he : (L : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20)) ^ 2)
    {a : ℕ} (ha : a ≤ 48 * L ^ 3) :
    ((count j : ℝ) ^ 2 + 2 * count j) * a * (2 * Real.exp (-(4 * j))) ≤ 1 := by
  have hj' : (30000 : ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : (count j : ℝ) ^ 2 + 2 * count j ≤ 3 * (L : ℝ) ^ 2 := by
    have hu : (count j : ℝ) ≤ L := by exact_mod_cast hl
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

theorem list_bound {L : ℕ} [NeZero L] {A : List (Link3D (space L))}
    (hA : A.Pairwise Separate) : A.length ≤ 48 * L ^ 3 := by
  have hnd : A.Nodup := hA.imp fun h ↦ h.1
  have hh : A.length ≤ Fintype.card (Link3D (space L)) := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_univ _
  exact hh.trans ((Nat.le_add_left _ _).trans_eq (size_space L))

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "μD" => Measure.prod (sliceHaar3D G S) (siteHaar3D G S)
local notation "Λ" => gramTopEig G S R t k

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)
    (x : Config S) (N : ℕ)
local notation "Ω" => History S N
local notation "πN" => product μD N
local notation "Q" => cylinder ht hb x N

def LayerStable (j : ℕ) : Prop :=
  0 < weight πN Q ∧ ∃ f : C(Ω, ℝ),
    Bounded f ∧ Spatial N f ∧ Interior N f ∧
    (∀ s, weight πN Q / 600000 ≤ cost πN Q f (fun _ ↦ s)) ∧
    ∀ A : List (Link3D S), A.Pairwise Separate →
      cost πN Q f (layer ht hb x A f) ≤ rate j * weight πN Q

theorem stable_signal {j : ℕ} (hS : ∀ i, 2 ≤ S i)
    (hQ : ∀ a, Tube (Real.log 2) (pathWeight ht hb x N a) (Q a))
    (hv : Λ / 300000 ≤ variance ht hb x N N)
    (hτ : ∀ i ≤ count j, (N - 1) / 4 ≤ times j N i ∧ times j N i + (N - 1) / 4 ≤ N)
    (hu : Uniform t (1 + Real.exp (-(4 * j))) ⌈Real.exp ((j : ℝ) / 3)⌉₊)
    (hr : ∀ A : List (Link3D S), A.Pairwise Separate →
      ((count j : ℝ) ^ 2 + 2 * count j) * A.length * (2 * Real.exp (-(4 * j))) ≤ 1) :
    LayerStable ht hb x N j := by
  let f := sampled ht hb x N (count j) (times j N)
  have hn := count_pos j
  have hp : 0 < weight πN Q :=
    (gramTopEig_pos G R ht _ _).trans_le (mass_bounds ht hb x N hQ).1
  have h₁ : ∀ i ≤ count j, times j N i ≤ N :=
    fun i hi ↦ le_trans (Nat.le_add_right _ _) (hτ i hi).2
  refine ⟨hp,f,average_bounded hn (fun i _ ↦ read_bounded ht hb x N _),
    sampled_spatial ht hb x N h₁, sampled_interior ht hb x N (fun i hi ↦ hτ i hi.le),
    sampled_floor ht hb x N hQ hn h₁ hv, ?_⟩
  intro A hA
  have hm : ∀ i < count j, times j N i ≤ times j N (i + 1) :=
    fun i _ ↦ le_trans (Nat.le_add_right _ _) (times_apart j N (Nat.lt_succ_self i))
  have hs : ∀ i < count j, ∀ l ≤ count j, i ≠ l →
      times j N i + spacing j ≤ times j N l ∨ times j N l + spacing j ≤ times j N i :=
    fun _ _ _ _ h ↦ (lt_or_gt_of_ne h).imp (times_apart j N) (times_apart j N)
  have hc := sampled_layer ht hb x N hQ hS (Real.exp_pos _).le hu
    (d := spacing j) rfl hn h₁ hm hs hA
  apply le_of_mul_le_mul_left _ (show 0 < (count j : ℝ) ^ 2 by positivity)
  rw [← mul_assoc]
  refine hc.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (count_rate j)) hp.le)
  linarith only [hr A hA]

section Intervals

def Witness (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  ∃ (ht' : 0 ≤ t) (c : label l j)
    (hc : gramEig G (space l) R t (4 * j) c = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), LayerStable ht' hc u (l / 2 - 1) j

variable (M : ℕ) [NeZero M]

theorem hot_layer :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → Witness M j t := by
  have hv := (matrixError_summable M).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop (30000 : ℕ), uniform_comparison 4, exceeds_sqrt M,
    hv.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
      with j hj hu hm he t hβ h
  have hj' : 120 ≤ j := by omega
  let l := 2 ^ j * M
  let n := l / 2 - 1
  have ht' := (band_bound hj' hβ).1.le
  obtain ⟨c,hc⟩ := exists_gramEig_eq_top G (space l) R t (4 * j)
  have hl : 4 ∣ l := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ j by omega)) _
  have hL : 8 ≤ l := (by decide : 8 ≤ 18240).trans
    (Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D.large_side M hj')
  have hh : 1 + 1 / 94 <
      ∑ i, (gramEig G (space l) R t (4 * j) i / gramTopEig G (space l) R t (4 * j)) ^ l := by
    refine h.trans_le ?_
    unfold lowTrace
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      pow_nonneg (div_nonneg (gramEig_nonneg G _ R t _ i) (gramTopEig_pos G R ht' _ _).le) _
  obtain ⟨u, _, hw, _⟩ := strip ht' hc hl hL hh
  have hs : ∀ i, 2 ≤ space l i := by
    intro i
    change 2 ≤ 2 * l
    omega
  refine ⟨ht',c,hc,u,stable_signal ht' hc u n hs
    (fun a ↦ (physical_tube M hj' hβ hc u a).enlarge he.le)
    (hw n le_rfl).2.2.2.1 (fun _ hi ↦ fits_times (M := M) hj hi) (hu t hβ) ?_⟩
  have hlen : count j ≤ l :=
    (Nat.le_mul_of_pos_right _ (spacing_pos j)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (fits (M := M) hj))
  exact fun _ hA ↦ small_remainder hj (by omega : 0 < l) hlen hm (list_bound hA)

end Intervals

end Aperanton.AveragedSpatialSignalForFullWilsonColumnLayers4D
