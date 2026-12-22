import Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
import Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D

/-!
# Removing exceptional configurations before splitting into pins

For any positive retained subdensity, use its information against its
own marginals to control the one-sided amplitude deficit of the full
density. The loss is the difference of squared masses. There is no
pointwise lower bound required on the fraction retained at each pin.
The retained density may be asymmetric.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (energy energy_pos rows_cont rows_total)
open Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D
  (Shortfall missing missing_cont amplitude amplitude_sq radius radius_sq product_integral)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (splice splice_joint density density_cont density_pos viewed viewed_cont viewed_pos
    viewed_empty viewed_full
    first second ratio ratio_pos ratio_cont log_increment information increase score
    root_scalar crossSum)
open Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D (information_le_moment)

namespace Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem retained_scalar {x y z r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hs : z ≤ x ^ 2) (hr : z / y ^ 2 ≤ r) :
    4 * max (1 / 2 * y - x) 0 ^ 2 ≤ y ^ 2 - z + z * Real.log r := by
  have hv : Real.sqrt z ≤ x := (Real.sqrt_le_iff).mpr ⟨hx.le,hs⟩
  have he := root_scalar (Real.sqrt_pos.mpr hz) hy
  rw [Real.sq_sqrt hz.le] at he
  have hu := mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hz (pow_pos hy 2)) hr) hz.le
  refine le_trans ?_ (he.trans (add_le_add le_rfl hu))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hv _) le_rfl) 2)
    (by norm_num)

section General

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "G" => SU2Group
local notation "X" => Config S
local notation "Ω" => Config S × Config S
local notation "E" => Finset (Link3D S)
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

def total (w : Ω → ℝ) := ∫ p, w p ∂π₂

variable {w : Config S × Config S → ℝ} (hw : Continuous w) (hp : ∀ p, 0 < w p)

include hw hp in
theorem total_pos : 0 < total w := by
  rw [total,← viewed_empty w (1 : Ω)]
  exact viewed_pos hw hp _ _ _

include hw in
theorem view_mono {g : Ω → ℝ} (hg : Continuous g) (hle : ∀ p, w p ≤ g p) (a b : E) (p : Ω) :
    viewed a b w p ≤ viewed a b g p := by
  have hc : Continuous (fun q ↦ splice a b p q) :=
    (splice_joint a b).comp
      (continuous_const.prodMk continuous_id)
  exact integral_mono (cInt (hw.comp hc)) (cInt (hg.comp hc)) fun _ ↦ hle _

include hw hp in
theorem info_integral :
    (∫ p, w p * Real.log (ratio w ∅ ∅ univ univ p) ∂π₂) = information w := by
  refine (log_increment hw hp ∅ ∅ univ univ).symm.trans ?_
  unfold increase information
  ring

variable {F : Config S → Config S → ℝ} (hc : Continuous (Function.uncurry F))
  (hf : ∀ x y, 0 < F x y) (hs : ∀ x y, F x y = F y x) (hle : ∀ p, w p ≤ density F p)

local notation "v" => amplitude μS F
local notation "q" => radius μS F
local notation "B" => mass μS F

include hw hc hle in
theorem total_le : total w ≤ B :=
  integral_mono (cInt hw) (cInt (density_cont hc)) hle

include hw hp hc hs hle in
theorem ratio_le (p : Ω) :
    total w * w p / (v p.1 * v p.2) ^ 2 ≤ ratio w ∅ ∅ univ univ p := by
  have h₁ := view_mono hw (density_cont hc) hle univ ∅ p
  have h₂ := view_mono hw (density_cont hc) hle ∅ univ p
  rw [first hc,← amplitude_sq] at h₁
  rw [second hc hs,← amplitude_sq] at h₂
  rw [ratio,viewed_full,viewed_empty,mul_pow,mul_comm (total w)]
  exact div_le_div_of_nonneg_left (mul_pos (hp p) (total_pos hw hp)).le
    (mul_pos (viewed_pos hw hp _ _ _) (viewed_pos hw hp _ _ _))
    (mul_le_mul h₁ h₂ (viewed_pos hw hp _ _ _).le (sq_nonneg _))

include hw hp hc hf hs hle in
theorem full_deficit :
    4 * mass μS (missing μS F (1 / 2)) ≤
      B ^ 2 - total w ^ 2 + total w * information w := by
  let a := fun p ↦ w p * Real.log (ratio w ∅ ∅ univ univ p)
  let b := fun p : Ω ↦ energy μS (F p.1) * energy μS (F p.2)
  let c := fun p : Ω ↦ missing μS F (1 / 2) p.1 p.2 ^ 2
  have hr := ratio_cont hw hp ∅ ∅ univ univ
  have ha : Integrable a π₂ :=
    cInt (hw.mul (hr.log fun p ↦ (ratio_pos hw hp _ _ _ _ p).ne'))
  have hb : Integrable b π₂ :=
    cInt (((rows_cont μS hc).comp continuous_fst).mul ((rows_cont μS hc).comp continuous_snd))
  have hi : Integrable c π₂ := cInt ((missing_cont μS hc (1 / 2)).pow 2)
  have hn : Integrable w π₂ := cInt hw
  have ht := total_pos hw hp
  have hz := mass_pos μS hc hf
  have he : 4 * (∫ p, c p ∂π₂) ≤
      ∫ p, b p - total w * w p + total w * a p ∂π₂ := by
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul 4)
      ((hb.sub' (hn.const_mul _)).add (ha.const_mul _)) ?_
    intro p
    have hv (x : X) : 0 < v x := Real.sqrt_pos.mpr
      (energy_pos μS (hc.comp (continuous_const.prodMk continuous_id)) (hf x))
    have hu : total w * w p ≤ (q * F p.1 p.2) ^ 2 := by
      rw [mul_pow,radius_sq]
      exact mul_le_mul (total_le hw hc hle) (hle p) (hp p).le hz.le
    have hx := retained_scalar (mul_pos (Real.sqrt_pos.mpr hz) (hf p.1 p.2))
      (mul_pos (hv p.1) (hv p.2)) (mul_pos ht (hp p)) hu (ratio_le hw hp hc hs hle p)
    change 4 * c p ≤ b p - total w * w p + total w * (w p * Real.log _)
    dsimp only [b,c,missing]
    rw [← amplitude_sq μS F p.1,← amplitude_sq μS F p.2,← mul_pow,← mul_assoc (total w)]
    exact hx
  have he' : (∫ p, b p ∂π₂) = B ^ 2 := (product_integral μS (rows_cont μS hc)).trans
    (congrArg (· ^ 2) (rows_total μS hc))
  have hm : (∫ p, a p ∂π₂) = information w := info_integral hw hp
  have hk : (∫ p, w p ∂π₂) = total w := rfl
  rw [integral_add (hb.sub' (hn.const_mul _)) (ha.const_mul _),
    integral_sub hb (hn.const_mul _),integral_const_mul,integral_const_mul,he',hk,hm] at he
  change 4 * (∫ p, c p ∂π₂) ≤ _
  linarith only [he]

include hw hp hc hf hs hle in
theorem shortfall (hm : B - total w ≤ B / 4096)
    (hi : information w ≤ total w / 2048) : Shortfall μS F (1 / 2) (1 / 64) := by
  have he := full_deficit hw hp hc hf hs hle
  have hl := total_le hw hc hle
  have hp' := (mass_pos μS hc hf).le
  have ht := (total_pos hw hp).le
  have h₁ := mul_le_mul_of_nonneg_right hm (add_nonneg hp' ht)
  have h₂ := mul_le_mul_of_nonneg_left hi ht
  have h₃ := pow_le_pow_left₀ ht hl 2
  have h₄ := mul_le_mul_of_nonneg_left hl hp'
  unfold Shortfall
  linarith only [he,h₁,h₂,h₃,h₄]

def mixedSum (w : Ω → ℝ) :=
  crossSum (ConditionalWilsonInformationByAReplicaLogContrast4D.moment w) / total w

include hw hp hc hf hs hle in
theorem shortfall_of_mixed (hm : B - total w ≤ B / 4096)
    (hi : mixedSum w ≤ 1 / 512) : Shortfall μS F (1 / 2) (1 / 64) := by
  have hu := (div_le_iff₀ (total_pos hw hp)).mp hi
  apply shortfall hw hp hc hf hs hle hm
  linarith only [information_le_moment hw hp,hu]


end General

local notation "G" => SU2Group

section Torus

open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
  (pinned pinned_cont pinned_total pinned_le pinned_pos density_eq partition weight_cont)
open Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D
  (WilsonCut low_of_cut wall1_of_cut)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (lowTrace)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (m : ℕ) (t : ℝ)

local notation "C" => su2GaugeCarrier
local notation "N" => cons4 (m + m + 1 + 1) S
local notation "Q" => (Link4D (cons4 (m + m + 1 + 1) S) → SU2Group)
local notation "W" => (wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq t : Q → ℝ)
local notation "M₀" => wilsonPartition4D G su2GaugeCarrier.wilsonPlaq t N
local notation "π" => linkHaar4D G (cons4 (m + m + 1 + 1) S)
local notation "J" => wilsonSlab C t S m

/-- A retained fine-field density with its total discarded mass. -/
structure Retains (f : Q → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ U, 0 < f U
  le : ∀ U, f U ≤ W U
  discard : M₀ - (∫ U, f U ∂π) ≤ M₀ / 4096

def sumOnPins (f : Q → ℝ) := mixedSum (pinned S m f)

theorem comparison {f : Q → ℝ} (h : Retains S m t f)
    (hi : sumOnPins S m f ≤ 1 / 512) : Shortfall (sliceHaar3D G S) J (1 / 2) (1 / 64) := by
  have had (p) : pinned S m f p ≤ density J p := by
    rw [← density_eq]
    exact pinned_le S m h.cont (weight_cont S m t) h.le p
  have ha : Continuous (Function.uncurry J) :=
    continuous_slab _ (wilsonLayer_continuous C t S) m
  have hpos : ∀ x y, 0 < J x y :=
    slab_pos _ (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) m
  have hsymm : ∀ x y, J x y = J y x :=
    slab_symm _ (wilsonLayer_continuous C t S) (wilsonLayer_symm C t S) m
  apply shortfall_of_mixed (pinned_cont S m h.cont) (pinned_pos S m h.cont h.pos)
    ha hpos hsymm had _ hi
  rw [total,pinned_total S m h.cont,← partition S m t]
  exact h.discard

def regularTest (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let s := space l
  let m' := l / 64 - 1
  ∃ f, Retains s m' t f ∧ sumOnPins s m' f ≤ 1 / 512

theorem cut_regular (M j : ℕ) [NeZero M] {β : ℝ} (h : regularTest M j β) :
    WilsonCut M j β := by
  obtain ⟨f,hf',hs'⟩ := h
  exact comparison _ _ _ hf' hs'

theorem low_regular (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, regularTest M j β → lowTrace M j β ≤ 1 + 1 / 94 := by
  filter_upwards [low_of_cut M] with j hj β ht h
  exact hj β ht (cut_regular M j h)

theorem wall1_regular (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ β ∈ band j, regularTest M j β) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_cut M
  filter_upwards [h] with j hj
  obtain ⟨β,hβ,he⟩ := hj
  exact ⟨β,hβ,cut_regular M j he⟩

end Torus

end Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D
