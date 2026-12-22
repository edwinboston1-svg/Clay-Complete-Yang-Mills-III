import Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D
import Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D

/-!
# Total variation of the two complete cuts at the Wilson comparison aspect ratio

Use exactly the slab whose doubled partition function occurs in the
comparison. Its endpoint density is the square of the slab kernel
divided by its mass. The product of its marginals is obtained from
the squared row norms. Work with twice total variation, the integral
of the absolute difference of these two probability densities.

The overlap of their square roots controls and is controlled by the
fraction captured by the marginal wave. This yields estimates in both
directions with the exact swap defect and an equivalence on the
two-loop intervals.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (viewed_empty viewed_full first second density)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D (independent)
open Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D (difference)

namespace Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D

set_option synthInstance.maxSize 512

private lemma cInt {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Slab

local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
variable (t : ℝ) (m : ℕ)
local notation "X" => WilsonSlice G m
local notation "μW" => sliceHaar3D G (spatial m)
local notation "π₂" => Measure.prod μW μW
local notation "B" => wilsonSlab C t (spatial m) m
local notation "Z" => mass μW B
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq t (2 * (m + 1))
local notation "v" => marginalWave t m
local notation "q" => Real.sqrt Z
local notation "a" => evolve μW B v

def joint (p : X × X) := q * B p.1 p.2

def product (p : X × X) := v p.1 * v p.2

local notation "u" => joint t m
local notation "w" => product t m

def variation := (∫ p, |u p ^ 2 - w p ^ 2| ∂π₂) / Z ^ 2

def overlap := ∫ p, u p * w p ∂π₂

theorem joint_cont : Continuous u := continuous_const.mul (slab_cont t m)

theorem product_cont : Continuous w :=
  ((marginalWave_cont t m).comp continuous_fst).mul
    ((marginalWave_cont t m).comp continuous_snd)

theorem joint_sq (p : X × X) : u p ^ 2 = Z * density B p := by
  rw [joint,mul_pow,Real.sq_sqrt (normalization_pos t m).le,density]

theorem joint_mass : ∫ p, u p ^ 2 ∂π₂ = Z ^ 2 := by
  simp_rw [joint_sq]
  rw [integral_const_mul,sq]
  rfl

theorem product_mass : ∫ p, w p ^ 2 ∂π₂ = Z ^ 2 := by
  have hi : Integrable (fun p ↦ w p ^ 2) π₂ := cInt ((product_cont t m).pow 2)
  rw [integral_prod _ hi]
  simp only [product,mul_pow,integral_const_mul,integral_mul_const]
  have hv : ∫ x, v x ^ 2 ∂μW = Z := marginalWave_energy t m
  rw [hv,sq]

theorem overlap_eq : overlap t m = ∫ x, q * v x * a x ∂μW := by
  have hi : Integrable (fun p ↦ u p * w p) π₂ :=
    cInt ((joint_cont t m).mul (product_cont t m))
  rw [overlap, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (∫ y, u (x,y) * w (x,y) ∂μW) = q * v x * ∫ y, B x y * v y ∂μW
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [joint,product]
  ring

theorem row_range (x : X) : 0 ≤ a x ∧ a x ≤ q * v x := by
  have hp : 0 ≤ a x := integral_nonneg fun y ↦
    (mul_pos (slab_positive t m x y) (marginalWave_pos t m y)).le
  refine ⟨hp,(sq_le_sq₀ hp (mul_nonneg (Real.sqrt_nonneg _) (marginalWave_pos t m x).le)).mp ?_⟩
  rw [mul_pow,Real.sq_sqrt (normalization_pos t m).le,marginalWave_sq,mul_comm Z]
  have hf : Continuous (B x) := (slab_cont t m).comp (continuous_const.prodMk continuous_id)
  have hc := integral_mul_sq_le μW hf (marginalWave_cont t m)
  simp_rw [← sq] at hc
  exact hc.trans_eq (congrArg (energy μW (B x) * ·) (marginalWave_energy t m))

theorem row_overlap :
    energy μW a ≤ overlap t m ∧ 2 * overlap t m ≤ Z ^ 2 + energy μW a := by
  have hv := marginalWave_cont t m
  have ha := evolve_cont μW (slab_cont t m) hv
  have hi : Integrable (fun x ↦ q * v x * a x) μW :=
    cInt ((continuous_const.mul hv).mul ha)
  have hj : Integrable (fun x ↦ Z * v x ^ 2) μW := cInt (continuous_const.mul (hv.pow 2))
  have hk : Integrable (fun x ↦ a x ^ 2) μW := cInt (ha.pow 2)
  rw [overlap_eq]
  constructor
  · refine integral_mono hk hi fun x ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (row_range t m x).2 (row_range t m x).1
  have h : 2 * (∫ x, q * v x * a x ∂μW) ≤
      (∫ x, Z * v x ^ 2 ∂μW) + (∫ x, a x ^ 2 ∂μW) := by
    rw [← integral_const_mul, ← integral_add hj hk]
    refine integral_mono (hi.const_mul _) (hj.add hk) fun x ↦ ?_
    have hq : q ^ 2 = Z := Real.sq_sqrt (normalization_pos t m).le
    nlinarith only [sq_nonneg (q * v x - a x),congrArg (· * v x ^ 2) hq]
  rw [integral_const_mul] at h
  have hv' : ∫ x, v x ^ 2 ∂μW = Z := marginalWave_energy t m
  rwa [hv',← sq] at h

def loss := ∫ p, (u p - w p) ^ 2 ∂π₂

theorem loss_eq : loss t m = 2 * (Z ^ 2 - overlap t m) := by
  have hi := joint_cont t m
  have hj := product_cont t m
  have h₁ : Integrable (fun p ↦ u p ^ 2) π₂ := cInt (hi.pow 2)
  have h₂ : Integrable (fun p ↦ w p ^ 2) π₂ := cInt (hj.pow 2)
  have h₃ : Integrable (fun p ↦ u p * w p) π₂ := cInt (hi.mul hj)
  have he (p) : (u p - w p) ^ 2 = (u p ^ 2 + w p ^ 2) - 2 * (u p * w p) := by ring
  simp_rw [loss,he]
  have h₄ : Integrable (fun p ↦ u p ^ 2 + w p ^ 2) π₂ := h₁.add h₂
  rw [integral_sub h₄ (h₃.const_mul _),integral_add h₁ h₂,integral_const_mul,
    joint_mass,product_mass,overlap]
  ring

theorem weights (p : X × X) : 0 < u p ∧ 0 < w p :=
  ⟨mul_pos (Real.sqrt_pos.mpr (normalization_pos t m)) (slab_positive t m p.1 p.2),
    mul_pos (marginalWave_pos t m p.1) (marginalWave_pos t m p.2)⟩

theorem loss_le :
    loss t m ≤ ∫ p, |u p ^ 2 - w p ^ 2| ∂π₂ := by
  have hi := joint_cont t m
  have hj := product_cont t m
  refine integral_mono (cInt ((hi.sub hj).pow 2))
    (cInt (((hi.pow 2).sub (hj.pow 2)).abs)) fun p ↦ ?_
  obtain ⟨hx,hy⟩ := weights t m p
  rcases le_total (w p) (u p) with h|h
  · exact le_trans (by nlinarith only [mul_nonneg hy.le (sub_nonneg.mpr h)])
      (le_abs_self (u p ^ 2 - w p ^ 2))
  · exact le_trans (by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr h)])
      (neg_le_abs (u p ^ 2 - w p ^ 2))

theorem distance_sq :
    (∫ p, |u p ^ 2 - w p ^ 2| ∂π₂) ^ 2 ≤ loss t m * (4 * Z ^ 2) := by
  have hi := joint_cont t m
  have hj := product_cont t m
  have he (p) : |u p ^ 2 - w p ^ 2| = |u p - w p| * (u p + w p) := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos (weights t m p).1 (weights t m p).2),mul_comm]
  simp_rw [he]
  have hc := integral_mul_sq_le π₂ (hi.sub hj).abs (hi.add hj)
  simp only [Pi.add_apply,Pi.sub_apply,← sq,sq_abs] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun p ↦ sq_nonneg _))
  have h₁ : Integrable (fun p ↦ u p ^ 2) π₂ := cInt (hi.pow 2)
  have h₂ : Integrable (fun p ↦ w p ^ 2) π₂ := cInt (hj.pow 2)
  have he' : (∫ p, (u p + w p) ^ 2 ∂π₂) ≤ ∫ p, 2 * (u p ^ 2 + w p ^ 2) ∂π₂ := by
    refine integral_mono (cInt ((hi.add hj).pow 2)) ((h₁.add h₂).const_mul _) fun p ↦ ?_
    nlinarith only [sq_nonneg (u p - w p)]
  rw [integral_const_mul,integral_add h₁ h₂,joint_mass,product_mass] at he'
  linarith only [he']

theorem capture_loss :
    1 - capture μW B v ≤ loss t m / Z ^ 2 ∧
    loss t m / Z ^ 2 ≤ 2 * (1 - capture μW B v) := by
  have hz := normalization_pos t m
  have h : 1 - capture μW B v = (Z ^ 2 - energy μW a) / Z ^ 2 := by
    rw [capture,marginalWave_energy,← sq,sub_div,div_self (by positivity)]
  rw [h,loss_eq,← mul_div_assoc]
  obtain ⟨h₁,h₂⟩ := row_overlap t m
  constructor <;> apply div_le_div_of_nonneg_right _ (sq_nonneg _) <;> linarith only [h₁,h₂]

theorem variation_nonneg : 0 ≤ variation t m :=
  div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (sq_nonneg _)

theorem variation_to_defect (ht : 0 ≤ t) :
    1 - Real.exp (-A) ≤ 2 * variation t m := by
  have hc := wilson_capture C t m ht (marginalWave_cont t m)
  have h : 1 - capture μW B v ≤ variation t m :=
    (capture_loss t m).1.trans (div_le_div_of_nonneg_right (loss_le t m) (sq_nonneg _))
  nlinarith only [hc,h,sq_nonneg (1 - capture μW B v)]

theorem defect_to_variation (ht : 0 ≤ t) :
    variation t m ^ 2 ≤ 8 * (1 - Real.exp (-A)) := by
  have hz := normalization_pos t m
  have h : variation t m ^ 2 ≤ 4 * (loss t m / Z ^ 2) := by
    rw [variation,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right (distance_sq t m) (sq_nonneg _)).trans_eq ?_
    ring
  linarith only [h,(capture_loss t m).2,(marginal_capture t m ht).1]

theorem difference_eq :
    difference Finset.univ Finset.univ (density B) = variation t m * Z := by
  have hs : ∀ x y, B x y = B y x :=
    slab_symm μW (wilsonLayer_continuous C t (spatial m))
      (wilsonLayer_symm C t (spatial m)) m
  have hz := normalization_pos t m
  have he (p : X × X) :
      |density B p - independent (density B) ∅ ∅ Finset.univ Finset.univ p| =
        |u p ^ 2 - w p ^ 2| / Z := by
    rw [independent,first (slab_cont t m),second (slab_cont t m) hs,viewed_empty,
      joint_sq,product,mul_pow,marginalWave_sq,marginalWave_sq,
      ← abs_of_pos hz,← abs_div,abs_of_pos hz]
    congr 1
    change density B p - _ / Z = _
    field_simp
  rw [difference,viewed_full,variation]
  simp_rw [he]
  rw [integral_div]
  field_simp

end Slab

section Intervals

open Aperanton.OptimalFourDimSymBoxContraction4D Aperanton.OneColdBoxClusteringRate4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D

local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

def small (M : ℕ) (ε : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ, 2 * (m + 1) = 2 ^ j * M ∧ variation t m ≤ ε

theorem low_of_variation (M : ℕ) [NeZero M] (h : small M (1 / 100)) :
    ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [h,eventually_ge_atTop 120,(matrixError_summable M).tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with j hj hj₀ he
  obtain ⟨t,ht,m,hm,hv⟩ := hj
  refine ⟨t,ht,low_of_purity M hj₀ ht he.le ?_⟩
  rw [← hm]
  linarith only [variation_to_defect t m (band_bound hj₀ ht).1.le,hv]

/-- One coupling works for all sufficiently large sides at that scale. -/
theorem all_larger (h : fixedBoxes) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
      ∃ t ∈ band j, ∀ m, 2 ^ j * M ≤ 2 * (m + 1) → variation t m ≤ ε := by
  obtain ⟨D,hd⟩ := h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  have hk' : (1 / 2 : ℝ) ^ (2 ^ k) ≤ ε ^ 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self (n := k)).le).trans
      hk.le
  let P := 256 * (2 ^ k * (D + 1))
  let M := 2 * P
  have hP : 0 < P := by unfold P; positivity
  have hM : NeZero M := ⟨by unfold M; positivity⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [hd,eventually_ge_atTop 120] with j hj hj₀
  obtain ⟨L,hL,hs,t,hβ,ha⟩ := hj
  have h₁ : A t (16 * L) ≤ 1 / 80 :=
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G su2FundRep t L ha
  refine ⟨t,hβ,?_⟩
  intro m hm
  have hn : 32 * (2 ^ k * (16 * L)) ≤ 2 ^ j * M := by
    calc
      _ ≤ 32 * (2 ^ k * (16 * (2 ^ j * (D + 1)))) := by
        gcongr
        exact hs.trans (Nat.mul_le_mul_left _ (Nat.le_add_right D 1))
      _ = 2 ^ j * M := by unfold M P; ring
  have hd' := forty_mul_swapDefect4D_le_of_far C t (by omega) h₁ k (hn.trans hm)
  apply (sq_le_sq₀ (variation_nonneg t m) hε.le).mp
  have he := defect_to_variation t m (band_bound hj₀ hβ).1.le
  linarith only [he,hd',hk',Real.add_one_le_exp (-(A t (2 * (m + 1)))),sq_nonneg ε]

theorem all_precisions (h : fixedBoxes) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ _hM : NeZero M, small M ε := by
  obtain ⟨P,hP,hx⟩ := all_larger h hε
  have hpos : 0 < P := Nat.pos_of_ne_zero hP.out
  let M := 2 * P
  have hM : NeZero M := ⟨by unfold M; positivity⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [hx] with j hj
  obtain ⟨t,hβ,ht⟩ := hj
  let m := 2 ^ j * P - 1
  have hm : 2 * (m + 1) = 2 ^ j * M := by
    unfold m M
    rw [Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  refine ⟨t,hβ,m,hm,ht m ?_⟩
  rw [hm]
  unfold M
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))

theorem cold_of_variation {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (hv : variation t m ≤ 1 / 100) :
    A t (2 * (m + 1)) ≤ 1 / 49 := by
  have hh : 49 / 50 ≤ Real.exp (-(A t (2 * (m + 1)))) := by
    linarith only [variation_to_defect t m ht,hv]
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh,Real.add_one_le_exp (A t (2 * (m + 1)))]

theorem failure (h : ¬ TwoWallsToClayMillennium4D.Wall1ColdRoute4D
    (swapDefect4D G su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)) (M K : ℕ) :
    ∃ j ≥ K, ∀ t ∈ band j, ∀ m, 2 * (m + 1) ≤ 2 ^ j * M → 1 / 100 < variation t m := by
  obtain ⟨j,hj,hf⟩ := late_hot_intervals_of_failure h M (max 120 K)
  refine ⟨j,by omega,?_⟩
  intro t ht m hm
  have hβ := (band_bound (by omega : 120 ≤ j) ht).1.le
  exact lt_of_not_ge fun he ↦ (hf _ (by omega) hm t ht).not_ge
    ((cold_of_variation hβ m he).trans (by norm_num))

theorem low_iff_variation :
    (∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ t ∈ band j,
      lowTrace M j t ≤ 1 + 1 / 94) ↔
      ∃ M : ℕ, ∃ _hM : NeZero M, small M (1 / 100) := by
  constructor
  · exact fun h ↦ all_precisions (fixedBoxes_iff_low.mpr h) (by norm_num)
  · rintro ⟨M,hM,hh⟩
    exact ⟨M,hM,low_of_variation M hh⟩

theorem wall1_of_variation (M : ℕ) [NeZero M] (h : small M (1 / 100)) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) :=
  wall1_of_low M (low_of_variation M h)

end Intervals

end Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
