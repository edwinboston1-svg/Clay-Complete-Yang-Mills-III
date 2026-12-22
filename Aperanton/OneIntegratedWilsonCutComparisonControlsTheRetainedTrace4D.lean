import Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D

/-!
# From a single two-slice Wilson comparison to the retained trace

Use an open slab one sixty-fourth as long as the target time direction.
Square the kernel and normalize to obtain the periodic law of its two
boundary fields. Compare its square root with half the square root of
the product of its marginals. A one-sided error of at most 1/64 in
L² suffices.

The finite transfer estimates use all modes with their multiplicities.
The lower bound on the leading eigenvalue controls the full squared
mass. The gap bounds all other contributions through the remaining
sixty-two powers. The comparison premise is on the untruncated Wilson
density.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (evolve energy)
open Aperanton.ThePeriodicWilsonMassOfRowsWithLargeColumnEnergy4D
  (layer_joint slab_tube scale scale_pos stepError poly_mass)
open Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D (budget)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound localError matrixError matrixError_summable wall1_of_low)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)

namespace Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "C₀" => su2GaugeCarrier

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Modes

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "T₀" => Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D.transfer S t k
local notation "L" => layer S t k
local notation "P" => slab μS L

theorem fold_step {f : X → ℝ} (hf : Continuous f) {d : ℝ}
    (he : ∀ x, T₀ f x = d * f x) (m : ℕ) (x : X) :
    evolve μS (P m) f x = d ^ (m + 1) * f x := by
  induction m generalizing x with
  | zero =>
    rw [pow_one]
    exact he x
  | succ m ih =>
    have hx := layer_cont S t k x
    have hp := continuous_slab μS (layer_joint S t k) m
    have hi : Integrable (Function.uncurry fun y z ↦ L x y * (P m y z * f z))
        ((μS).prod μS) :=
      cInt ((hx.comp continuous_fst).mul (hp.mul (hf.comp continuous_snd)))
    have hw : evolve μS L (evolve μS (P m) f) x = evolve μS (P (m + 1)) f x := by
      simp only [evolve,slab,joinSlabs,← integral_const_mul,← integral_mul_const]
      rw [integral_integral_swap hi]
      simp_rw [mul_assoc]
    rw [← hw]
    change (∫ y, L x y * evolve μS (P m) f y ∂μS) = _
    simp_rw [ih,mul_left_comm (L x _) (d ^ (m + 1))]
    rw [integral_const_mul]
    change d ^ (m + 1) * T₀ f x = _
    rw [he,← mul_assoc,← pow_succ]

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)

include ht hb in
theorem leading (m : ℕ) : Ceiling μS (P m) (Λ ^ (m + 1)) :=
  schur μS (continuous_slab μS (layer_joint S t k) m)
    (fun x y ↦ (slab_pos μS (layer_joint S t k) (layer_pos S t k ht) m x y).le)
    (slab_symm μS (layer_joint S t k) (layer_symm S t k) m)
    (vacuum_cont S t k b) (vacuum_pos S t k ht hb)
    (fold_step (vacuum_cont S t k b) (vacuum_eigen S t k ht hb) m)

def Test (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k m : ℕ) :=
  Shortfall (sliceHaar3D G S) (slab (sliceHaar3D G S) (layer S t k) m) (12 / 25) (1 / 64)

include ht in
theorem slab_mass_pos (m : ℕ) : 0 < mass μS (P m) :=
  mass_pos μS (continuous_slab μS (layer_joint S t k) m)
    (slab_pos μS (layer_joint S t k) (layer_pos S t k ht) m)

theorem wave_energy (i : Modes S k) : energy μS (wave S t k i) = E i := by
  simp only [energy, sq, wave_inner, ite_true]

include ht hb in
theorem excited {m : ℕ} (h : Test S t k m) {i : Modes S k} (hi : i ≠ b) :
    (E i / Λ) ^ (m + 1) ≤ 9 / 10 := by
  have h₀ := gramTopEig_pos G R ht S k
  have hn := gramEig_nonneg G S R t k i
  rw [div_pow,div_le_iff₀ (pow_pos h₀ _)]
  rcases hn.eq_or_lt with he|hp
  · rw [← he,zero_pow (by omega : m + 1 ≠ 0)]
    positivity
  have hu : ∀ x, evolve μS (P m) (wave S t k b) x = Λ ^ (m + 1) * wave S t k b x := by
    intro x
    rw [fold_step (wave_cont S t k b) (transfer_wave S t k b),hb]
  have hv : ∫ x, wave S t k b x * wave S t k i x ∂μS = 0 := by
    rw [wave_inner]
    simp [Ne.symm hi]
  exact gap_of_shortfall μS (continuous_slab μS (layer_joint S t k) m)
    (slab_mass_pos ht m) (by norm_num : (0 : ℝ) ≤ 1 / 64)
    (by norm_num : (1 : ℝ) / 64 < 12 / 25) (by norm_num : (0 : ℝ) ≤ 9 / 10)
    (by norm_num) (by norm_num) h (leading ht hb m)
    (wave_cont S t k b) (wave_cont S t k i) (by rw [wave_energy,hb]; exact h₀)
    (by rw [wave_energy]; exact hp) hv hu
    (fold_step (wave_cont S t k i) (transfer_wave S t k i) m)
    (pow_nonneg hn _) (pow_le_pow_left₀ hn (gramEig_le_top G S R t k i) _)

include ht hb in
theorem squared_mass {m : ℕ} (h : Test S t k m) :
    ∑ i, (E i / Λ) ^ (2 * (m + 1)) ≤ 5 := by
  have he := vacuum_floor μS (continuous_slab μS (layer_joint S t k) m)
    (slab_mass_pos ht m) (by norm_num : (0 : ℝ) ≤ 1 / 64) h (leading ht hb m)
  have hn : 0 ≤ radius μS (P m) := Real.sqrt_nonneg _
  have hi := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 25 - 1 / 64) hn) he 2
  rw [mul_pow,radius_sq,poly_mass ht hb,pow_succ Λ m,mul_pow] at hi
  have hx := gramTopEig_pos G R ht S k
  have hp : 0 < (Λ ^ m) ^ 2 * Λ ^ 2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hp,hi]

include ht hb in
theorem power_bound {m : ℕ} (h : Test S t k m) :
    ∑ i, (E i / Λ) ^ (64 * (m + 1)) ≤ 1 + 1 / 94 := by
  classical
  have he := gramTopEig_pos G R ht S k
  let r := fun i ↦ E i / Λ
  have hs (i : Modes S k) :
      r i ^ (64 * (m + 1)) ≤
        (if i = b then (1 : ℝ) else 0) + (9 / 10) ^ 62 * r i ^ (2 * (m + 1)) := by
    by_cases hi : i = b
    · subst i
      simp only [r,hb,div_self he.ne',one_pow,ite_true,mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have hr : 0 ≤ r i := div_nonneg (gramEig_nonneg G S R t k i) he.le
    have hu : r i ^ (m + 1) ≤ 9 / 10 := excited ht hb h hi
    simp only [hi,ite_false,zero_add]
    rw [show 64 * (m + 1) = (m + 1) * 62 + 2 * (m + 1) by omega,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hr _) hu _) (pow_nonneg hr _)
  apply (sum_le_sum (s := univ) (fun i _ ↦ hs i)).trans
  rw [sum_add_distrib,← mul_sum]
  simp only [sum_ite_eq',mem_univ,ite_true]
  have hh : ∑ i, r i ^ (2 * (m + 1)) ≤ 5 := squared_mass ht hb h
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (by norm_num))

end Modes

section Physical

variable (M : ℕ) [NeZero M] {j : ℕ} {t : ℝ}
local notation "L" => (2 ^ j * M : ℕ)
local notation "T" => space L
local notation "μT" => sliceHaar3D G T
local notation "n" => (L / 64 - 1 : ℕ)
local notation "W" => wilsonSlab C₀ t T n
local notation "A" => layer T t (4 * j)
local notation "P" => slab μT A n

/-- The comparison is on the actual Wilson kernel. The omitted
denominator on both sides is the squared periodic partition function. -/
def WilsonCut (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let s := space l
  let m := l / 64 - 1
  Shortfall (sliceHaar3D G s) (wilsonSlab C₀ t s m) (1 / 2) (1 / 64)

theorem time_length (hj : 6 ≤ j) : 64 * (n + 1) = L := by
  have hd : 64 ∣ L := dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) M
  have hp : 0 < L := Nat.mul_pos (by positivity) (NeZero.pos M)
  omega

theorem transfer_test (hj : 120 ≤ j) (hβ : t ∈ band j)
    (he : matrixError M j < Real.log (101 / 100)) (h : WilsonCut M j t) :
    Test T t (4 * j) n := by
  let z := scale T t ^ (n + 1)
  have hz : 0 < z := pow_pos (scale_pos T t) _
  have hn := time_length M (show 6 ≤ j by omega)
  have hw : (n : ℝ) + 1 ≤ ((L / 2 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ L / 2 - 1 by omega)
  have hp : 0 ≤ stepError T j := by unfold stepError localError; positivity
  have hm : ((L / 2 - 1 : ℕ) : ℝ) * stepError T j ≤ matrixError M j := budget M j
  have hu : Real.exp (((n : ℝ) + 1) * stepError T j) ≤ 101 / 100 :=
    (Real.exp_le_exp.mpr (((mul_le_mul_of_nonneg_right hw hp).trans hm).trans he.le)).trans_eq
      (Real.exp_log (by norm_num))
  have hl (x y : Config T) : 0 ≤ P x y := (slab_tube hj hβ n x y).pos.le
  have hc := wilsonLayer_continuous C₀ t T
  refine shortfall_compare μT (continuous_slab μT (layer_joint T t (4 * j)) n)
    (continuous_slab μT hc n) hz.le (show 0 < (101 / 100 : ℝ) / z by positivity) hl
    (fun x y ↦ (slab_pos μT hc (wilsonLayer_pos C₀ t T) n x y).le)
    (fun x y ↦ (slab_tube hj hβ n x y).le) ?_ (by norm_num) ?_ h
  · intro x y
    rw [div_mul_eq_mul_div,le_div_iff₀ hz,mul_comm _ z]
    exact (slab_tube hj hβ n x y).top.trans (mul_le_mul_of_nonneg_right hu (hl x y))
  · rw [mul_div_cancel₀ _ hz.ne']
    norm_num

theorem low_of_test (hj : 120 ≤ j) (hβ : t ∈ band j) (h : Test T t (4 * j) n) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  have ht := (band_bound hj hβ).1.le
  obtain ⟨b,hb⟩ := exists_gramEig_eq_top G T R t (4 * j)
  have hw := power_bound ht hb h
  rw [time_length M (show 6 ≤ j by omega)] at hw
  refine le_trans ?_ hw
  unfold lowTrace
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
    pow_nonneg (div_nonneg (gramEig_nonneg G T R t (4 * j) i)
      (gramTopEig_pos G R ht T _).le) _

theorem low_of_cut :
    ∀ᶠ j in atTop, ∀ t ∈ band j, WilsonCut M j t → lowTrace M j t ≤ 1 + 1 / 94 := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 101 / 100)
  have he := (matrixError_summable M).tendsto_atTop_zero.eventually (gt_mem_nhds hp)
  filter_upwards [eventually_ge_atTop (120 : ℕ),he] with j hj hδ t ht h
  exact low_of_test M hj ht (transfer_test M hj ht hδ h)

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

theorem wall1_of_cut (h : ∀ᶠ j in atTop, ∃ t ∈ band j, WilsonCut M j t) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_low M
  filter_upwards [h,low_of_cut M] with j hj hi
  obtain ⟨t,hβ,hc⟩ := hj
  exact ⟨t,hβ,hi t hβ hc⟩

end Physical

end Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D
