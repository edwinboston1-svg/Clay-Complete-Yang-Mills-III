import Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D

/-!
# Probability of a cold pin under the continuous Wilson law

Two independently sampled Wilson slabs have a positive probability of
an arbitrarily small normalized replica determinant at every coupling.
That probability tends to zero on each fixed box at large coupling.

A pin tests the conditional distribution over the entire opposite
boundary. Its mean under the Wilson endpoint law is the purity. Its
upper tail has a sharp implication even when that tail has arbitrarily
small positive probability. The square root of the row energy gives
one deterministic trial wave, with loss equal to a mean squared
Hellinger distance between two conditional endpoint laws.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D
open Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

namespace Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D

private lemma cInt {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
variable (t : ℝ) (m : ℕ)
local notation "X" => WilsonSlice G m
local notation "μW" => sliceHaar3D G (spatial m)
local notation "B" => wilsonSlab C t (spatial m) m
local notation "Z" => mass μW B
local notation "J" => joinSlabs μW B B
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq t (2 * (m + 1))
local notation "ν" => wilsonEndpointLaw C t m
local notation "ρ" => wilsonReplicaLaw C t m
local notation "η" => wilsonEta C t m

local instance : BorelSpace (Cuts X) := by
  have : BorelSpace (X × X) := by infer_instance
  unfold Cuts
  infer_instance

theorem slab_cont : Continuous (Function.uncurry B) := projected_cont _ _ _

theorem slab_positive (x z : X) : 0 < B x z := projected_pos _ _ _ x z

theorem normalization_pos : 0 < Z := mass_pos μW (slab_cont t m) (slab_positive t m)

theorem endpoint_support : (ν).IsOpenPosMeasure := by
  have : (μW).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  let r := fun p : X × X ↦ ENNReal.ofReal (B p.1 p.2 ^ 2 / Z)
  have hm : Measurable r := ((slab_cont t m).pow 2).div_const _ |>.measurable.ennreal_ofReal
  have hr : {p | r p ≠ 0} = Set.univ := Set.eq_univ_of_forall fun p ↦
    (ENNReal.ofReal_pos.mpr
      (div_pos (pow_pos (slab_positive t m p.1 p.2) 2) (normalization_pos t m))).ne'
  refine ⟨fun s hs hn he ↦ ?_⟩
  have hz := (withDensity_apply_eq_zero (μ := (μW).prod μW) (s := s) hm).mp he
  rw [hr, Set.univ_inter] at hz
  exact hs.measure_ne_zero _ hn hz

theorem replica_support : (ρ).IsOpenPosMeasure := by
  have := wilsonEndpointLaw_probability C t m
  have := endpoint_support t m
  unfold wilsonReplicaLaw
  infer_instance

def nearAgreement (ε : ℝ) := (ρ).real {p | |η p| < ε}

theorem eta_cont : Continuous η := eta_continuous (slab_cont t m) (slab_positive t m)

theorem nearAgreement_pos {ε : ℝ} (he : 0 < ε) : 0 < nearAgreement t m ε := by
  have := wilsonReplicaLaw_probability C t m
  have := replica_support t m
  have ho := isOpen_lt (eta_cont t m).abs (continuous_const (y := ε))
  have hz : η ((1,1),(1,1)) = 0 := by
    simp [wilsonEta, eta, direct, crossed]
  have hn : {p | |η p| < ε}.Nonempty := ⟨((1,1),(1,1)), by
    change |η ((1,1),(1,1))| < ε
    rwa [hz, abs_zero]⟩
  exact ENNReal.toReal_pos (ho.measure_ne_zero ρ hn) (measure_ne_top _ _)

/-- The normalized agreement is close to one when the determinant is small. -/
def agreement (p : Cuts X) := 1 - 2 * η p ^ 2 / (1 + η p ^ 2)

theorem agreement_cont : Continuous (agreement t m) :=
  continuous_const.sub ((continuous_const.mul ((eta_cont t m).pow 2)).div
    (continuous_const.add ((eta_cont t m).pow 2)) (fun p ↦ by positivity))

theorem agreement_pos (p : Cuts X) : 0 < agreement t m p := by
  have he : |η p| < 1 := eta_abs_lt_one (slab_positive t m) p
  unfold agreement
  rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 1 + η p ^ 2)]
  nlinarith only [abs_lt.mp he]

theorem agreement_mean (ht : 0 ≤ t) : (∫ p, agreement t m p ∂ρ) = Real.exp (-A) := by
  have := wilsonReplicaLaw_probability C t m
  have hc : Continuous (fun p ↦ 2 * η p ^ 2 / (1 + η p ^ 2)) :=
    (continuous_const.mul ((eta_cont t m).pow 2)).div
      (continuous_const.add ((eta_cont t m).pow 2)) (fun p ↦ by positivity)
  unfold agreement
  rw [integral_sub (integrable_const _) (cInt hc), integral_const, probReal_univ, one_smul,
    ← normalized_replica_identity C t m ht]
  ring

theorem nearAgreement_cost (ht : 0 ≤ t) {ε : ℝ} :
    nearAgreement t m ε * ((1 - ε ^ 2) / (1 + ε ^ 2)) ≤ Real.exp (-A) := by
  have := wilsonReplicaLaw_probability C t m
  let s := {p | |η p| < ε}
  let c := (1 - ε ^ 2) / (1 + ε ^ 2)
  have hm : MeasurableSet s := (isOpen_lt (eta_cont t m).abs continuous_const).measurableSet
  have hle (p : Cuts X) : s.indicator (fun _ ↦ c) p ≤ agreement t m p := by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp]
      change |η p| < ε at hp
      have hb : η p ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hp.le 2
      unfold c agreement
      rw [le_sub_comm, show 1 - (1 - ε ^ 2) / (1 + ε ^ 2) =
          2 * ε ^ 2 / (1 + ε ^ 2) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hb]
    · rw [Set.indicator_of_notMem hp]
      exact (agreement_pos t m p).le
  have h := integral_mono ((integrable_const c).indicator hm)
    (cInt (μ := ρ) (agreement_cont t m)) hle
  rwa [integral_indicator hm, setIntegral_const, smul_eq_mul, agreement_mean t m ht] at h

theorem nearAgreement_limit {ε : ℝ} (he : 0 < ε) (he₁ : ε < 1) :
    Tendsto (fun t ↦ nearAgreement t m ε) atTop (𝓝 0) := by
  let c := (1 - ε ^ 2) / (1 + ε ^ 2)
  have hc : 0 < c := div_pos (by nlinarith) (by positivity)
  refine Metric.tendsto_nhds.mpr fun r hr ↦ ?_
  filter_upwards [eventually_ge_atTop 0, (fixed_side_limit m).eventually
    (gt_mem_nhds (mul_pos hr hc))] with t ht h
  have hp := nearAgreement_pos t m he
  rw [Real.dist_eq, sub_zero, abs_of_pos hp]
  exact lt_of_mul_lt_mul_right
    (((nearAgreement_cost t m ht).trans (share_defect t m ht).1).trans_lt h) hc.le

local notation "Q" => wilsonPin C t m

theorem row_energy_pos (y : X) : 0 < energy μW (B y) :=
  energy_pos μW ((slab_cont t m).comp (continuous_const.prodMk continuous_id))
    (slab_positive t m y)

theorem pin_cont : Continuous Q :=
  (rows_cont μW (join_cont μW (slab_cont t m))).div
    (continuous_const.mul (rows_cont μW (slab_cont t m)))
    (fun y ↦ (mul_pos (normalization_pos t m) (row_energy_pos t m y)).ne')

theorem pin_le_one (y : X) : Q y ≤ 1 := by
  have hs := slab_symm μW (wilsonLayer_continuous C t (spatial m))
    (wilsonLayer_symm C t (spatial m)) m
  rw [wilsonPin, pinned_eq μW (w := B) hs, capture,
    div_le_one (mul_pos (normalization_pos t m) (row_energy_pos t m y))]
  exact energy_upper μW (slab_cont t m)
    ((slab_cont t m).comp (continuous_const.prodMk continuous_id))

/-- The density of one endpoint is the energy of its row divided by Z. -/
theorem first_mean {f : X → ℝ} (hf : Continuous f) :
    (∫ p, f p.1 ∂ν) = (∫ x, energy μW (B x) * f x ∂μW) / Z := by
  have hz := normalization_pos t m
  have hw := slab_cont t m
  have hd : Measurable (fun p : X × X ↦ ENNReal.ofReal (B p.1 p.2 ^ 2 / Z)) :=
    ((hw.pow 2).div_const Z).measurable.ennreal_ofReal
  have hi : Integrable (fun p : X × X ↦ B p.1 p.2 ^ 2 * f p.1) ((μW).prod μW) :=
    cInt ((hw.pow 2).mul (hf.comp continuous_fst))
  rw [wilsonEndpointLaw, endpointLaw, integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  calc
    _ = (∫ p : X × X, B p.1 p.2 ^ 2 * f p.1 ∂(μW).prod μW) / Z := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hz.le), smul_eq_mul]
      ring
    _ = _ := by
      rw [integral_prod _ hi]
      simp_rw [integral_mul_const]
      rfl

/-- Purity is the expectation of the pin score under the actual cut law. -/
theorem pin_mean (ht : 0 ≤ t) : (∫ p, Q p.1 ∂ν) = Real.exp (-A) := by
  have he (x : X) : energy μW (B x) * Q x = energy μW (J x) / Z := by
    have hu := row_energy_pos t m x
    have hz := normalization_pos t m
    unfold wilsonPin pinned
    field_simp
  rw [first_mean t m (pin_cont t m), ← wilson_purity C t m ht]
  simp_rw [he]
  rw [integral_div, rows_total μW (join_cont μW (slab_cont t m))]
  ring

/-- A strict threshold makes each successful pin the center of an open
set of successful pins. -/
def chance (c : ℝ) := (ν).real {p | c < Q p.1}

theorem chance_pos_iff (c : ℝ) : 0 < chance t m c ↔ ∃ y, c < Q y := by
  have := wilsonEndpointLaw_probability C t m
  have := endpoint_support t m
  have ho : IsOpen {p : X × X | c < Q p.1} :=
    isOpen_lt continuous_const ((pin_cont t m).comp continuous_fst)
  constructor
  · intro h
    by_contra! hn
    have he : {p : X × X | c < Q p.1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun p ↦ not_lt.mpr (hn p.1))
    simp [chance, he] at h
  · rintro ⟨y, hy⟩
    exact ENNReal.toReal_pos (ho.measure_ne_zero ν ⟨(y,y), hy⟩) (measure_ne_top _ _)

theorem chance_lower (ht : 0 ≤ t) (c : ℝ) :
    Real.exp (-A) ≤ c + chance t m c * (1 - c) := by
  have := wilsonEndpointLaw_probability C t m
  let s := {p : X × X | c < Q p.1}
  have hm : MeasurableSet s :=
    (isOpen_lt continuous_const ((pin_cont t m).comp continuous_fst)).measurableSet
  have he (p : X × X) : Q p.1 ≤ c + s.indicator (fun _ ↦ 1 - c) p := by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp]
      linarith only [pin_le_one t m p.1]
    · rw [Set.indicator_of_notMem hp, add_zero]
      exact le_of_not_gt hp
  have hi : Integrable (fun p : X × X ↦ c + s.indicator (fun _ ↦ 1 - c) p) ν :=
    (integrable_const _).add ((integrable_const _).indicator hm)
  have h := integral_mono (cInt ((pin_cont t m).comp continuous_fst)) hi he
  simp only [Function.comp_apply] at h
  rw [pin_mean t m ht, integral_add (integrable_const _)
    ((integrable_const _).indicator hm), integral_const, probReal_univ, one_smul,
    integral_indicator hm, setIntegral_const, smul_eq_mul] at h
  exact h

theorem chance_from_small_defect (ht : 0 ≤ t) (ha : A ≤ 1 / 640) :
    17 / 20 ≤ chance t m (95 / 96) := by
  linarith only [chance_lower t m ht (95 / 96), ha, Real.add_one_le_exp (-A)]

theorem hot_with_possible_agreement :
    ∀ᶠ t : ℝ in atTop,
      1 / 45 < swapDefect4D G su2GaugeCarrier.wilsonPlaq t (2 * (m + 1)) ∧
      (∀ ε : ℝ, 0 < ε → 0 < nearAgreement t m ε) ∧ chance t m (95 / 96) = 0 := by
  filter_upwards [fixed_side m] with t ht
  refine ⟨ht.1, fun _ he ↦ nearAgreement_pos t m he, ?_⟩
  have hn : ¬ 0 < chance t m (95 / 96) := by
    rw [chance_pos_iff]
    rintro ⟨y, hy⟩
    linarith only [hy, (ht.2 y).2]
  exact le_antisymm (not_lt.mp hn) measureReal_nonneg

/-- An arbitrarily small positive probability suffices on the same box,
at the chosen coupling in the interval. -/
theorem low_of_chance (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hm : 2 * (m + 1) = 2 ^ j * M)
    (he : matrixError M j ≤ 1 / 10000) (hp : 0 < chance t m (95 / 96)) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  obtain ⟨y, hy⟩ := (chance_pos_iff t m _).mp hp
  exact low_of_pin M hj ht he hm hy.le

def frequentPin (c : ℝ) : Prop :=
  ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
    ∃ t ∈ band j, ∃ m : ℕ, 2 * (m + 1) = 2 ^ j * M ∧ c ≤ chance t m (95 / 96)

def possiblePin : Prop :=
  ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
    ∃ t ∈ band j, ∃ m : ℕ, 2 * (m + 1) = 2 ^ j * M ∧ 0 < chance t m (95 / 96)

theorem low_of_possible :
    possiblePin → ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
      ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94 := by
  rintro ⟨M, hM, hh⟩
  refine low_iff_pins.mpr ⟨M, hM, ?_⟩
  filter_upwards [hh] with j hj
  obtain ⟨t, ht, m, hm, hp⟩ := hj
  obtain ⟨y, hy⟩ := (chance_pos_iff t m _).mp hp
  exact ⟨t, ht, m, hm, y, hy.le⟩

theorem frequent_of_low (h : ∃ M : ℕ, ∃ _hM : NeZero M,
    ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) :
    frequentPin (17 / 20) := by
  obtain ⟨M, hM, hh⟩ := amplified_interval (fixedBoxes_iff_low.mpr h)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hh, eventually_ge_atTop 120] with j hj hj₀
  obtain ⟨t, ht, m, hm, ha⟩ := hj
  exact ⟨t, ht, m, hm, chance_from_small_defect t m (band_bound hj₀ ht).1.le ha⟩

theorem possible_of_frequent (h : frequentPin (17 / 20)) : possiblePin := by
  obtain ⟨M, hM, hh⟩ := h
  refine ⟨M, hM, ?_⟩
  filter_upwards [hh] with j hj
  obtain ⟨t, ht, m, hm, hp⟩ := hj
  exact ⟨t, ht, m, hm, lt_of_lt_of_le (by norm_num) hp⟩

theorem low_iff_possible :
    (∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
      ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) ↔ possiblePin :=
  ⟨fun h ↦ possible_of_frequent (frequent_of_low h), low_of_possible⟩

theorem possible_iff_frequent : possiblePin ↔ frequentPin (17 / 20) :=
  ⟨fun h ↦ frequent_of_low (low_of_possible h), possible_of_frequent⟩

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

theorem wall1_of_possible (h : possiblePin) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  obtain ⟨M, hM, hh⟩ := low_of_possible h
  exact wall1_of_low M hh

/-- Square root of the unnormalized Wilson marginal on a boundary slice. -/
def marginalWave (y : X) := Real.sqrt (energy μW (B y))

local notation "F" => marginalWave t m

theorem marginalWave_pos (y : X) : 0 < F y := Real.sqrt_pos.mpr (row_energy_pos t m y)

theorem marginalWave_cont : Continuous F := (rows_cont μW (slab_cont t m)).sqrt

theorem marginalWave_sq (y : X) : F y ^ 2 = energy μW (B y) :=
  Real.sq_sqrt (row_energy_pos t m y).le

theorem marginalWave_energy : energy μW F = Z := by
  unfold energy
  simp_rw [marginalWave_sq]
  exact rows_total μW (slab_cont t m)

theorem marginalWave_gauge (g : Site3D (spatial m) → G) (y : X) : F (gauge3D g y) = F y := by
  have he : B (gauge3D g y) = B y := funext (projected_left (spatial m) t m g y)
  unfold marginalWave
  rw [he]

/-- At a given first endpoint this is the square root of the conditional
density of the opposite endpoint, relative to slice Haar probability. -/
def posterior (x z : X) := B x z / F x

theorem posterior_pos (x z : X) : 0 < posterior t m x z :=
  div_pos (slab_positive t m x z) (marginalWave_pos t m x)

theorem posterior_cont : Continuous (Function.uncurry (posterior t m)) :=
  (slab_cont t m).div ((marginalWave_cont t m).comp continuous_fst)
    fun p ↦ (marginalWave_pos t m p.1).ne'

theorem posterior_unit (x : X) : energy μW (posterior t m x) = 1 := by
  have he := row_energy_pos t m x
  unfold energy posterior
  simp_rw [div_pow, marginalWave_sq]
  rw [integral_div]
  exact div_self he.ne'

/-- Hellinger affinity of the two conditional laws. -/
def affinity (x y : X) := ∫ z, posterior t m x z * posterior t m y z ∂μW

theorem slab_flip (x y : X) : B x y = B y x :=
  slab_symm μW (wilsonLayer_continuous C t (spatial m))
    (wilsonLayer_symm C t (spatial m)) m x y

theorem affinity_formula (x y : X) : affinity t m x y = J x y / (F x * F y) := by
  unfold affinity posterior joinSlabs
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [slab_flip t m y z, div_mul_div_comm]

theorem affinity_cont : Continuous (Function.uncurry (affinity t m)) := by
  have hc := marginalWave_cont t m
  have he := (join_cont μW (slab_cont t m)).div
    ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
    (fun p ↦ (mul_pos (marginalWave_pos t m p.1) (marginalWave_pos t m p.2)).ne')
  exact he.congr fun p ↦ (affinity_formula t m p.1 p.2).symm

theorem affinity_nonneg (x y : X) : 0 ≤ affinity t m x y :=
  integral_nonneg fun z ↦ (mul_pos (posterior_pos t m x z) (posterior_pos t m y z)).le

theorem affinity_loss (x y : X) :
    1 - affinity t m x y =
      (∫ z, (posterior t m x z - posterior t m y z) ^ 2 ∂μW) / 2 := by
  let a := posterior t m x
  let b := posterior t m y
  have ha : Continuous a := (posterior_cont t m).comp (continuous_const.prodMk continuous_id)
  have hb : Continuous b := (posterior_cont t m).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun z ↦ a z ^ 2) μW := cInt (ha.pow 2)
  have hj : Integrable (fun z ↦ b z ^ 2) μW := cInt (hb.pow 2)
  have hk : Integrable (fun z ↦ a z * b z) μW := cInt (ha.mul hb)
  have he := integral_add (hi.sub (hk.const_mul 2)) hj
  simp only [Pi.sub_apply] at he
  have hf : (∫ z, a z ^ 2 ∂μW) = 1 := posterior_unit t m x
  have hg : (∫ z, b z ^ 2 ∂μW) = 1 := posterior_unit t m y
  change 1 - (∫ z, a z * b z ∂μW) = (∫ z, (a z - b z) ^ 2 ∂μW) / 2
  simp_rw [sub_sq, mul_assoc (2 : ℝ)]
  rw [he, integral_sub hi (hk.const_mul 2), integral_const_mul, hf, hg]
  ring

theorem affinity_le_one (x y : X) : affinity t m x y ≤ 1 := by
  rw [← sub_nonneg, affinity_loss]
  exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)

/-- Independent draws from the first-endpoint marginal, acting on a test function. -/
def boundaryMean (f : X → X → ℝ) :=
  (∫ p : X × X, (F p.1 * F p.2) ^ 2 * f p.1 p.2 ∂(μW).prod μW) / Z ^ 2

theorem boundaryMean_one : boundaryMean t m (fun _ _ ↦ 1) = 1 := by
  unfold boundaryMean
  simp_rw [mul_one, mul_pow]
  have he := integral_prod_mul (μ := μW) («ν» := μW) (fun x ↦ F x ^ 2) (fun x ↦ F x ^ 2)
  rw [he]
  change energy μW F * energy μW F / Z ^ 2 = _
  rw [marginalWave_energy, ← sq, div_self (pow_ne_zero _ (normalization_pos t m).ne')]

theorem boundaryMean_affinity :
    boundaryMean t m (affinity t m) = capture μW B F := by
  unfold boundaryMean capture
  rw [marginalWave_energy, energy_pair μW (slab_cont t m) (slab_flip t m)
    (marginalWave_cont t m), ← sq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [affinity_formula]
  have hx := marginalWave_pos t m p.1
  have hy := marginalWave_pos t m p.2
  field_simp

theorem boundaryMean_square (ht : 0 ≤ t) :
    boundaryMean t m (fun x y ↦ affinity t m x y ^ 2) = Real.exp (-A) := by
  rw [← wilson_purity C t m ht]
  unfold boundaryMean
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [affinity_formula]
  have hx := marginalWave_pos t m p.1
  have hy := marginalWave_pos t m p.2
  field_simp

private lemma boundaryMean_int {f : X → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Integrable (fun p : X × X ↦ (F p.1 * F p.2) ^ 2 * f p.1 p.2) ((μW).prod μW) := by
  have h := marginalWave_cont t m
  exact cInt ((((h.comp continuous_fst).mul (h.comp continuous_snd)).pow 2).mul hf)

theorem boundaryMean_loss :
    boundaryMean t m (fun x y ↦ 1 - affinity t m x y) = 1 - capture μW B F := by
  have hc := affinity_cont t m
  rw [← boundaryMean_affinity]
  conv_rhs => lhs; rw [← boundaryMean_one t m]
  unfold boundaryMean
  simp_rw [mul_sub]
  rw [integral_sub (boundaryMean_int t m (f := fun _ _ ↦ 1) continuous_const)
    (boundaryMean_int t m hc), sub_div]

theorem marginal_capture (ht : 0 ≤ t) :
    Real.exp (-A) ≤ capture μW B F ∧ capture μW B F ≤ vacuumShare t m := by
  refine ⟨?_, trial_le_share t m ht (marginalWave_cont t m) (marginalWave_pos t m)⟩
  have hc := affinity_cont t m
  rw [← boundaryMean_square t m ht, ← boundaryMean_affinity]
  refine div_le_div_of_nonneg_right (integral_mono
    (boundaryMean_int t m (f := fun x y ↦ affinity t m x y ^ 2) (hc.pow 2))
    (boundaryMean_int t m hc) fun p ↦ ?_) (sq_nonneg _)
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sq]
  exact mul_le_of_le_one_right (affinity_nonneg t m _ _) (affinity_le_one t m _ _)

/-- The trial captures at least the square of the optimum. -/
theorem share_square_le_marginal (ht : 0 ≤ t) : vacuumShare t m ^ 2 ≤ capture μW B F := by
  refine le_trans (pow_le_pow_left₀ (share_pos t m ht).le (share_defect t m ht).2 2) ?_
  rw [sq, ← Real.exp_add, add_halves]
  exact (marginal_capture t m ht).1

theorem low_of_mean_loss (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hm : 2 * (m + 1) = 2 ^ j * M)
    (he : matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) ≤ 1 / 10000)
    (h : boundaryMean t m (fun x y ↦ 1 - affinity t m x y) ≤ 1 / 96) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  rw [boundaryMean_loss] at h
  refine share_threshold M hj ht hm he (le_trans ?_ (marginal_capture t m
    (band_bound hj ht).1.le).2)
  linarith only [h]

open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed target)
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
  (reference interval_strict)

/-- On every fixed lattice the contrast holds simultaneously throughout
each late two-loop interval. -/
theorem fixed_side_intervals {ε δ : ℝ} (he : 0 < ε) (he₁ : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      0 < nearAgreement t m ε ∧ nearAgreement t m ε < δ ∧
      chance t m (95 / 96) = 0 ∧
      1 / 45 < swapDefect4D G su2GaugeCarrier.wilsonPlaq t (2 * (m + 1)) := by
  have hs : 0 < speed := mul_pos (faithfulOneLoopSlope_pos su2F)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((hot_with_possible_agreement m).and
      ((nearAgreement_limit m he he₁).eventually (gt_mem_nhds hδ)))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (b / speed))] with j hj
  intro t ht
  have h := hb t (((div_le_iff₀ hs).mp hj).trans
    (by rw [mul_comm]; exact band_floor ht))
  exact ⟨h.1.2.1 ε he, h.2, h.1.2.2, h.1.1⟩

/-- Half the interval width or the coupling tolerance from the signed
Lipschitz estimate, whichever is smaller. -/
def pinWidth (M j : ℕ) :=
  min ((target (reference j) - reference (j + 1)) / 2)
    (1 / (737280 * ((2 ^ j * M : ℕ) : ℝ) ^ 4))

theorem pinWidth_pos (M : ℕ) [NeZero M] (j : ℕ) : 0 < pinWidth M j := by
  have hp : 0 < ((2 ^ j * M : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact lt_min (half_pos (sub_pos.mpr (interval_strict j)))
    (div_pos one_pos (mul_pos (by norm_num) (pow_pos hp 4)))

private lemma inside {a b x r : ℝ} (hx : x ∈ Set.Icc a b)
    (hr : 0 < r) (hr' : r ≤ (b - a) / 2) :
    ∃ u : ℝ, ∀ v ∈ Set.Icc u (u + r), v ∈ Set.Icc a b ∧ |v - x| ≤ r := by
  obtain ⟨ha, hb⟩ := hx
  by_cases h : x + r ≤ b
  · refine ⟨x, fun v hv ↦ ?_⟩
    obtain ⟨hu, hv⟩ := hv
    exact ⟨⟨ha.trans hu, hv.trans h⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · refine ⟨x - r, fun v hv ↦ ?_⟩
    obtain ⟨hu, hv⟩ := hv
    exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A fixed enlargement converts mere possibility into probability at
least four fifths throughout a whole interval of couplings. -/
theorem robust_pins (h : possiblePin) :
    ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ m : ℕ, 2 * (m + 1) = 2 ^ j * M ∧
      ∃ u : ℝ, ∀ v ∈ Set.Icc u (u + pinWidth M j), v ∈ band j ∧
        4 / 5 ≤ chance v m (95 / 96) := by
  obtain ⟨M, hM, hh⟩ := amplified_interval (fixedBoxes_iff_low.mpr (low_of_possible h))
  refine ⟨M, hM, ?_⟩
  filter_upwards [hh, eventually_ge_atTop 120] with j hj hj₀
  obtain ⟨t, ht, m, hm, ha⟩ := hj
  obtain ⟨u, hu⟩ := inside ht (pinWidth_pos M j) (min_le_left _ _)
  refine ⟨m, hm, u, fun v hv ↦ ?_⟩
  obtain ⟨hv', he⟩ := hu v hv
  refine ⟨hv', ?_⟩
  let L := 2 * (m + 1)
  have h₀ : 0 < (L : ℝ) := by unfold L; positivity
  have hr : |v - t| ≤ 1 / (737280 * (L : ℝ) ^ 4) := by
    unfold L
    rw [hm]
    exact he.trans (min_le_right _ _)
  have h₁ := (le_div_iff₀ (by positivity : 0 < 737280 * (L : ℝ) ^ 4)).mp hr
  have hb := (abs_le.mp (Aperanton.Psychrotes.swapDefect4D_lipschitz su2FundRep t v L)).2
  change swapDefect4D G su2GaugeCarrier.wilsonPlaq v L -
    swapDefect4D G su2GaugeCarrier.wilsonPlaq t L ≤ _ at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc : swapDefect4D G su2GaugeCarrier.wilsonPlaq v L ≤ 1 / 480 := by
    linarith only [ha, hb, h₁]
  linarith only [hc, chance_lower v m (band_bound hj₀ hv').1.le (95 / 96),
    Real.add_one_le_exp (-swapDefect4D G su2GaugeCarrier.wilsonPlaq v L)]

end Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D
