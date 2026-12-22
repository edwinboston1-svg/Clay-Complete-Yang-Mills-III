import Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D

/-!
# A quantitative event of large two-link responses

An excess in the retained trace forces a lower bound on the probability
of large local responses. The probability averages over the conditioning
sets, the chosen links and their pinned values. The same event witnesses
a large covariance at two interior interpolation parameters. No worst
case over the pins is needed.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D

namespace Aperanton.TheProbabilityOfSeparatedLocalWilsonResponsesOnTwoLoopBands4D

set_option synthInstance.maxSize 512

local notation "tiltAt" => Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Means

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {f u v : Y → ℝ}

private lemma slope {g h : ℝ → ℝ} (he : ∀ x, HasDerivAt g (h x) x) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, h c = g 1 - g 0 := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (he x).continuousAt
  obtain ⟨c,hc',hc''⟩ := exists_hasDerivAt_eq_slope g h zero_lt_one hc.continuousOn
    (fun x _ ↦ he x)
  exact ⟨c,hc',by simpa using hc''⟩

theorem first_point (hf : Continuous f) (hu : Continuous u) (hv : Continuous v) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, average μ f u v =
      mean μ (fun y ↦ tiltAt f u r y + v y) u - mean μ (tiltAt f u r) u := by
  have hc : Continuous (fun y ↦ f y + v y) := hf.add hv
  obtain ⟨r,hr,he⟩ := slope (fun r ↦ (free_deriv μ hc hu r).sub (free_deriv μ hf hu r))
  refine ⟨r,hr,?_⟩
  have hh : (fun y ↦ tiltAt f u r y + v y) = tiltAt (fun y ↦ f y + v y) u r := by
    funext y
    dsimp only [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
    ring
  rw [hh,mixed_log_rect μ hf hu hv]
  have h₀ (w : Y → ℝ) : tiltAt w u 0 = w := by
    funext y
    simp [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
  have h₁ (w : Y → ℝ) : tiltAt w u 1 = (fun y ↦ w y + u y) := by
    funext y
    simp [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
  simp only [Pi.sub_apply,h₀,h₁] at he
  linarith only [he]

theorem interior_point (hf : Continuous f) (hu : Continuous u) (hv : Continuous v) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      average μ f u v = cov μ (tiltAt (tiltAt f u r) v s) u v := by
  obtain ⟨r,hr,he⟩ := first_point μ hf hu hv
  obtain ⟨s,hs,h⟩ := slope (mean_deriv μ (tilt_cont hf hu r) hv hu)
  refine ⟨r,hr,s,hs,he.trans ?_⟩
  have h₁ (w : Y → ℝ) : tiltAt w v 1 = (fun y ↦ w y + v y) := by
    funext y
    simp [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
  have h₀ (w : Y → ℝ) : tiltAt w v 0 = w := by
    funext y
    simp [TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D.tilt]
  rw [h₁,h₀] at h
  exact h.symm

theorem mean_abs (hf : Continuous f) (hu : Continuous u) {b : ℝ}
    (h : ∀ y, |u y| ≤ b) : |mean μ f u| ≤ b := by
  have hp := normZ_pos μ hf
  have ht : Continuous (fun y ↦ Real.exp (f y)) := Real.continuous_exp.comp hf
  have hi : Integrable (fun y ↦ u y * Real.exp (f y)) μ := cInt (hu.mul ht)
  rw [mean,abs_div,abs_of_pos hp,div_le_iff₀ hp,normZ,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono hi.abs
    ((cInt ht).const_mul b) ?_)
  intro y
  dsimp only
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (h y) (Real.exp_pos _).le

theorem average_abs (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    {b : ℝ} (h : ∀ y, |u y| ≤ b) : |average μ f u v| ≤ 2 * b := by
  obtain ⟨r,_,he⟩ := first_point μ hf hu hv
  have hc := tilt_cont hf hu r
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add (mean_abs μ (hc.add hv) hu h) (mean_abs μ hc hu h))

end Means

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (weight weight_nn weight_sum)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (crossSum density density_pos density_cont)
open Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D
  (joint joint_cont joint_pos pair_test)

section Events

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (n : ℕ)

local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "Ω₂" => (Config S × Config S) × (Config S × Config S)
local notation "Y" => (Config S × Config S) ×
  ((Config S × Config S) × (Config S × Config S))
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS
local notation "π₄" => Measure.prod π₂ π₂
local notation "π₆" => Measure.prod π₂ π₄
local notation "J" => wilsonSlab C t S (n + 2)
local notation "W" => density J
local notation "D" => joint W
local notation "R" => response S t n
local notation "B" => mass μS J

theorem joint_total (a b c d : E) (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ z, D a b c d z ∂π₄ = B := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  have he := pair_test (density_cont hc) (density_pos hp) ha hb
    (continuous_const (y := (1 : ℝ))) (fun _ _ ↦ rfl)
  simp only [mul_one] at he
  exact he

theorem change_cont (a b c d : E) (z : Ω₂) :
    Continuous (leftChange S t a c z) ∧ Continuous (rightChange S t b d z) :=
  ⟨(left_cont S t c _).sub (left_cont S t c _),
    (right_cont S t d _).sub (right_cont S t d _)⟩

theorem response_abs (a b : E) (i j : Z) (z : Ω₂) :
    |R (a.erase i) (b.erase j) (insert i a) (insert j b) z| ≤ 48 * |t| := by
  obtain ⟨hu,hv⟩ :=
    change_cont S t (a.erase i) (b.erase j) (insert i a) (insert j b) z
  have he := average_abs π₆ (field_cont S t n (insert i a) (insert j b) z.1)
    hu hv (left_bound S t i a z)
  exact he.trans_eq (by ring)

def event (τ : ℝ) (a b c d : E) := {z : Ω₂ | τ < |R a b c d z|}

theorem event_measurable (τ : ℝ) (a b c d : E) :
    MeasurableSet (event S t n τ a b c d) :=
  (isOpen_lt continuous_const (response_cont S t n a b c d).abs).measurableSet

theorem witness {a b c d : E} {τ : ℝ} {z : Ω₂} (h : z ∈ event S t n τ a b c d) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      τ < |cov π₆ (tiltAt (tiltAt (field S t n c d z.1) (leftChange S t a c z) r)
        (rightChange S t b d z) s) (leftChange S t a c z) (rightChange S t b d z)| := by
  obtain ⟨hu,hv⟩ := change_cont S t a b c d z
  obtain ⟨r,hr,s,hs,he⟩ := interior_point π₆ (field_cont S t n c d z.1) hu hv
  exact ⟨r,hr,s,hs,by rw [← he]; exact h⟩

def exceptional (τ : ℝ) (a b c d : E) :=
  ∫ z in event S t n τ a b c d, D a b c d z ∂π₄

theorem exceptional_nonneg (τ : ℝ) (a b c d : E) :
    0 ≤ exceptional S t n τ a b c d := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  exact integral_nonneg fun z ↦ (joint_pos (density_cont hc) (density_pos hp) a b c d z).le

theorem exceptional_le (τ : ℝ) (a b c d : E) (ha : a ⊆ c) (hb : b ⊆ d) :
    exceptional S t n τ a b c d ≤ B := by
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  rw [← joint_total S t n a b c d ha hb]
  exact setIntegral_le_integral (cInt (joint_cont (density_cont hc) (density_pos hp) a b c d))
    (ae_of_all _ fun z ↦ (joint_pos (density_cont hc) (density_pos hp) a b c d z).le)

theorem price_bound (τ : ℝ) (a b : E) (i j : Z) :
    price S t n (a.erase i) (b.erase j) (insert i a) (insert j b) ≤
      τ ^ 2 * B + (48 * |t|) ^ 2 *
        exceptional S t n τ (a.erase i) (b.erase j) (insert i a) (insert j b) := by
  let A := a.erase i
  let A' := insert i a
  let U := b.erase j
  let U' := insert j b
  let f := D A U A' U'
  let g := R A U A' U'
  let P := event S t n τ A U A' U'
  let K := (48 * |t|) ^ 2
  have hc := continuous_slab μS (wilsonLayer_continuous C t S) (n + 2)
  have hp := slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) (n + 2)
  have hf : Continuous f := joint_cont (density_cont hc) (density_pos hp) _ _ _ _
  have hg : Continuous g := response_cont _ _ _ _ _ _ _
  have hpos (z) : 0 ≤ f z := (joint_pos (density_cont hc) (density_pos hp) _ _ _ _ z).le
  have hi : Integrable f π₄ := cInt hf
  have hm : MeasurableSet P := event_measurable _ _ _ _ _ _ _ _
  have hx : Integrable (P.indicator f) π₄ := hi.indicator hm
  have he : (∫ z, f z ∂π₄) = B := joint_total S t n _ _ _ _
    ((erase_subset _ _).trans (subset_insert _ _)) ((erase_subset _ _).trans (subset_insert _ _))
  calc
    _ ≤ ∫ z, τ ^ 2 * f z + K * P.indicator f z ∂π₄ := by
      refine integral_mono (cInt (hf.mul (hg.pow 2)))
        ((hi.const_mul _).add (hx.const_mul K)) ?_
      intro z
      change f z * g z ^ 2 ≤ τ ^ 2 * f z + K * P.indicator f z
      by_cases hz : z ∈ P
      · rw [Set.indicator_of_mem hz,mul_comm (f z)]
        have h₁ : g z ^ 2 ≤ K := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (response_abs S t n a b i j z) 2
        exact (mul_le_mul_of_nonneg_right h₁ (hpos z)).trans
          (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hpos z)))
      · rw [Set.indicator_of_notMem hz,mul_zero,add_zero,mul_comm (f z)]
        have h₁ : |g z| ≤ τ := le_of_not_gt hz
        apply mul_le_mul_of_nonneg_right _ (hpos z)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    _ = _ := by
      rw [integral_add (hi.const_mul _) (hx.const_mul _),integral_const_mul,
        integral_const_mul,he,integral_indicator hm]
      rfl

end Events


section Sums

variable {I : Type} [Fintype I] [DecidableEq I]

theorem paired_mono {u v : Finset I → Finset I → Finset I → Finset I → ℝ}
    (h : ∀ (a b : Finset I) (i j : I),
      u (a.erase i) (b.erase j) (insert i a) (insert j b) ≤
        v (a.erase i) (b.erase j) (insert i a) (insert j b)) :
    crossSum u ≤ crossSum v := by
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ ↦ sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ ↦ h a b i j) (weight_nn b)) (weight_nn a)

theorem paired_add (u v : Finset I → Finset I → Finset I → Finset I → ℝ) :
    crossSum (fun a b c d ↦ u a b c d + v a b c d) = crossSum u + crossSum v := by
  simp only [crossSum,sum_add_distrib,mul_add]

theorem paired_const (U : Type) [Fintype U] [DecidableEq U] (k : ℝ) :
    crossSum (fun _ _ _ _ : Finset U ↦ k) = (Fintype.card U : ℝ) ^ 2 * k := by
  simp only [crossSum,sum_const,card_univ,nsmul_eq_mul,← sum_mul,weight_sum,one_mul]
  ring

end Sums

section Global

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound wall1_of_low)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D (inter_link)

local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
variable (L : ℕ) [NeZero L] (t : ℝ)
local notation "S" => space L
local notation "k" => L / 64 - 3
local notation "N" => (Fintype.card (Link3D (space L)) : ℝ)
local notation "B" => mass (sliceHaar3D G (space L))
  (wilsonSlab C t (space L) (L / 64 - 3 + 2))

def chance (τ : ℝ) :=
  crossSum (exceptional S t k τ) / B / N ^ 2

theorem size_pos : 0 < N := by
  rw [card_space]
  have hp : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  positivity

theorem box_pos : 0 < B :=
  mass_pos _ (continuous_slab _ (wilsonLayer_continuous C t S) _)
    (slab_pos _ (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) _)

theorem chance_range (τ : ℝ) : 0 ≤ chance L t τ ∧ chance L t τ ≤ 1 := by
  have hb := box_pos L t
  have hn := pow_pos (size_pos L) 2
  have hl : crossSum (fun _ _ _ _ ↦ (0 : ℝ)) ≤ crossSum (exceptional S t k τ) :=
    paired_mono fun _ _ _ _ ↦ exceptional_nonneg S t k τ _ _ _ _
  have hu : crossSum (exceptional S t k τ) ≤ crossSum (fun _ _ _ _ ↦ B) :=
    paired_mono fun _ _ _ _ ↦ exceptional_le S t k τ _ _ _ _ (inter_link _ _) (inter_link _ _)
  rw [paired_const,mul_zero] at hl
  rw [paired_const] at hu
  exact ⟨div_nonneg (div_nonneg hl hb.le) hn.le,
    (div_le_iff₀ hn).mpr (by rw [one_mul]; exact (div_le_iff₀ hb).mpr hu)⟩

theorem square_tail (τ : ℝ) :
    meanSquare L t ≤ τ ^ 2 + (48 * |t|) ^ 2 * chance L t τ := by
  let u := exceptional S t k τ
  let d := (48 * |t|) ^ 2
  have he : crossSum (price S t k) ≤ crossSum (fun a b c e ↦ τ ^ 2 * B + d * u a b c e) :=
    paired_mono (price_bound S t k τ)
  rw [paired_add,paired_const,ConditionalWilsonInformationByAReplicaLogContrast4D.sum_const] at he
  have hb := box_pos L t
  have hn := pow_pos (size_pos L) 2
  change crossSum (price S t k) / B / N ^ 2 ≤ τ ^ 2 + d * (crossSum u / B / N ^ 2)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he hb.le) hn.le).trans_eq ?_
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc]
  field_simp

def level (l : ℕ) := 1 / (768 * (l : ℝ) ^ 3)
def threshold (l j : ℕ) := (1 / (4096 * (j : ℝ) * (l : ℝ) ^ 3)) ^ 2

theorem meanSquare_of_chance {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (h : chance L t (level L) ≤ threshold L j) :
    meanSquare L t ≤ (1 / (384 * (L : ℝ) ^ 3)) ^ 2 := by
  have hb := band_bound hj ht
  have hp : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hx : 48 * |t| ≤ 48 * (3 / 20 * j) := by
    rw [abs_of_pos hb.1]
    exact mul_le_mul_of_nonneg_left hb.2 (by norm_num)
  refine (square_tail L t (level L)).trans ?_
  refine (add_le_add (le_refl _) (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hx 2) h (chance_range L t _).1 (sq_nonneg _))).trans ?_
  unfold level threshold
  field_simp
  norm_num

theorem low_of_chance (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ s ∈ band j,
      chance (2 ^ j * M) s (level (2 ^ j * M)) ≤ threshold (2 ^ j * M) j →
      lowTrace M j s ≤ 1 + 1 / 94 := by
  filter_upwards [eventually_ge_atTop 120,low_of_covariance M] with j hj h s hs he
  exact h s hs (meanSquare_of_chance _ _ hj hs he)

theorem wall1_of_chance (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ s ∈ band j,
      chance (2 ^ j * M) s (level (2 ^ j * M)) ≤ threshold (2 ^ j * M) j) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_low M
  filter_upwards [h,low_of_chance M] with j hj hl
  obtain ⟨s,hs,he⟩ := hj
  exact ⟨s,hs,hl s hs he⟩

theorem persistent_covariance
    (h : ¬TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F)) (M : ℕ) [NeZero M] :
    ∃ᶠ j in atTop, ∀ s ∈ band j,
      threshold (2 ^ j * M) j < chance (2 ^ j * M) s (level (2 ^ j * M)) := by
  intro he
  apply h
  apply wall1_of_chance M
  filter_upwards [he] with j hj
  by_contra hn
  exact hj (fun s hs ↦ lt_of_not_ge fun hu ↦ hn ⟨s,hs,hu⟩)

end Global

end Aperanton.TheProbabilityOfSeparatedLocalWilsonResponsesOnTwoLoopBands4D
