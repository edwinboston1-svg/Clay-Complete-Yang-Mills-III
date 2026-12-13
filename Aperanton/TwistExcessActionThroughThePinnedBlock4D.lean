/-
  Aperanton.TwistExcessActionThroughThePinnedBlock4D
  The excess action of the twist read through the ladder. A mean tilted by a continuous
  positive density is a weighted mean of the tilted pinned blocks; so the difference of
  Wilson's mean and a tilted mean is the mismatch of two centres up to the oscillations of a
  pinned block and of a tilted pinned block. With the tilt the ratio of the twisted weight to
  the weight, this is the derivative of the logarithm of the twist ratio in the coupling.
-/
import Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
import Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
import Aperanton.FineFibreGaussianShift4D

/-!
# The excess action of the twist through the pinned block

## What it binds

Wilson's expectation `ymExpect4D`, the twisted expectation `twExpect` under the twisted
weight `twBoltzmann`, the ratio `twRatio` of the twisted weight to the weight, the excess
action of the twist `periodicVortexExcessAction`, the twist ratio `periodicTwistRatio` with
its derivative in the coupling (`hasDerivAt_log_periodicTwistRatio`, root 837), and the
ladder of `r` block steps over a coarsest box with its pinned block `pinnedBlock` (root 970).

## What the module proves

* `TEA1` (`pinnedBlock_pos`, `tiltedPinnedBlock`, `tiltedMean_le_of_tiltedPinnedBlock_le`,
  `le_tiltedMean_of_le_tiltedPinnedBlock`, `abs_tiltedMean_sub_le_of_tiltedPinnedBlock`,
  `abs_mean_sub_tiltedMean_sub_le_of_pinnedBlock_osc`). THE TILTED MEAN THROUGH THE PINNED
  BLOCKS. For `ρ` continuous and positive on the finest box, the tilted pinned block of `f`
  is the pinned block of `ρ f` divided by the pinned block of `ρ`. An upper bound of the
  tilted pinned block at every coarsest field is an upper bound of the tilted mean
  `ymExpect4D (ρ f) / ymExpect4D ρ`, and the same for a lower bound. So FROM a pinned block
  of `f'` within `δ` of a centre `g` and a tilted pinned block of `f` within `δ_tw` of a
  centre `g_tw`, at every coarsest field (the two ladders may differ): the difference of
  Wilson's mean of `f'` and the tilted mean of `f` is within `δ + δ_tw` of `g − g_tw`.
* `TEA2` (`twExpect_eq_tiltedMean`, `abs_periodicVortexExcessAction_sub_le_of_pinnedBlock_osc`,
  `abs_periodicVortexExcessAction_le_of_pinnedBlock_osc`,
  `abs_deriv_log_periodicTwistRatio_le_of_pinnedBlock_osc`). THE TWIST. The twisted mean is
  the mean tilted by `twRatio`. On the box reached by `r` block steps from a coarsest box:
  FROM the pinned block of the plaquette sum within `δ` of `g` and the tilted pinned block of
  the twisted plaquette sum within `δ_tw` of `g_tw` at every coarsest field, the excess
  action of the twist is within `δ + δ_tw` of the mismatch `g − g_tw`; so its absolute value,
  which is the absolute value of the derivative of the logarithm of the twist ratio in the
  coupling, is at most `|g − g_tw| + δ + δ_tw`.
* `TEA3` (`periodicTwistRatio_pos`, `periodicTwistRatio_mul_exp_le_and_le_mul_exp`). THE WALK
  IN THE COUPLING. On every box, FROM `|excess action| ≤ B` at every coupling of
  `[β₁, β₂]`: the twist ratio at `β₂` is between the twist ratio at `β₁` times
  `exp (−B (β₂ − β₁))` and times `exp (B (β₂ − β₁))`.
* `TEA4` (`tiltedPinnedBlock_one`, `tiltedPinnedBlock_const`,
  `tiltedPinnedBlock_zero_sharpness`,
  `periodicVortexExcessAction_eq_centres_mismatch_zero_sharpness`). THE BEDS. At the tilt `1`
  the tilted pinned block is the pinned block. The tilted pinned block of a constant is the
  constant, at every tilt and every ladder. With at least one rung and every sharpness `0`
  the tilted pinned block is the tilted mean at every coarsest field, the oscillations are
  `0`, and the excess action of the twist IS the mismatch of the centres.

## How it meets the other roots

It is the first act of Task X2 of the plan of the seven statements (the second line of
Phase X): root 970's reduction restated for the twist ratio. In the place of the half box
and the full box stand the plain box and the twisted box, ONE box with two weights; the
slope is the excess action of the twist, minus the derivative of the logarithm of the twist
ratio (root 837). The twisted box is read through the plain ladder with the tilt `twRatio`,
so no ladder of the twisted weight is built. The count read from root 961 stays seven.

## Its strength

`TEA1` takes `ρ` continuous and positive, the functions continuous, and the bounds of the
pinned block and of the tilted pinned block as hypotheses; `TEA2` takes the two bounds for
the plaquette sum and the twisted plaquette sum; `TEA3` takes the bound of the excess action
on the interval; no statement of the module derives one of these bounds. The sharpness
sequences of the two ladders are free. `TEA4` has no hypothesis beyond continuity and
positivity.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function, every coupling, every coarsest box with nonzero sides, every number of
block steps, every twist `z : Fin 4 → G` (the statements do not ask that it is central);
`TEA3` on every box with nonzero sides.
-/

set_option autoImplicit false

namespace Aperanton.TwistExcessActionThroughThePinnedBlock4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`TEA1`). The tilted mean through the pinned blocks -/

/-- **`TEA1` (`pinnedBlock_pos`).** The pinned block of a continuous positive function is
    positive at every coarsest field. -/
theorem pinnedBlock_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U)
    (V : Link4D Nc → G) : 0 < pinnedBlock s aSeq β Nc r ρ V := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hF : Continuous fun ω : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω * ρ (trajTopConfig V ω) :=
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V).mul
      (hρ.comp (continuous_trajTopConfig G V))
  obtain ⟨ω₀, _, hω₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hle : ∀ ω : TrajLink4D Nc r → G,
      iterTrajBoltzmann G s aSeq β Nc r V ω₀ * ρ (trajTopConfig V ω₀) ≤
        iterTrajBoltzmann G s aSeq β Nc r V ω * ρ (trajTopConfig V ω) :=
    fun ω ↦ hω₀ (Set.mem_univ ω)
  have hint : Integrable (fun ω : TrajLink4D Nc r → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V ω * ρ (trajTopConfig V ω)) (trajHaar4D G Nc r) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const _) hint hle
  simp only [integral_const, probReal_univ, one_smul] at h
  have hmin : 0 < iterTrajBoltzmann G s aSeq β Nc r V ω₀ * ρ (trajTopConfig V ω₀) :=
    mul_pos (iterTrajBoltzmann_pos G hs aSeq β Nc r V ω₀) (hρpos _)
  unfold pinnedBlock iterTrajExpect
  exact div_pos (lt_of_lt_of_le hmin h) (iterTrajExpect_pos_den G hs aSeq β Nc r V)

/-- **`TEA1` (`tiltedPinnedBlock`).** THE TILTED PINNED BLOCK of `f` under the tilt `ρ`: the
    pinned block of `ρ f` divided by the pinned block of `ρ`; the ladder's mean of `f` at a
    fixed coarsest field when the weight of the finest box is multiplied by `ρ`. -/
def tiltedPinnedBlock (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (ρ f : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (V : Link4D Nc → G) : ℝ :=
  pinnedBlock s aSeq β Nc r (fun U ↦ ρ U * f U) V / pinnedBlock s aSeq β Nc r ρ V

/-- The pinned block of `ρ f - C ρ`. -/
theorem pinnedBlock_tilt_sub_const {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ f : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ) (hf : Continuous f)
    (C : ℝ) (V : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r (fun U ↦ ρ U * f U - C * ρ U) V =
      pinnedBlock s aSeq β Nc r (fun U ↦ ρ U * f U) V -
        C * pinnedBlock s aSeq β Nc r ρ V := by
  have h := iterTrajExpect_sub_cont G hs aSeq β Nc r V
    (Ψ₁ := fun ω ↦ ρ (trajTopConfig V ω) * f (trajTopConfig V ω))
    (Ψ₂ := fun ω ↦ C * ρ (trajTopConfig V ω))
    ((hρ.comp (continuous_trajTopConfig G V)).mul (hf.comp (continuous_trajTopConfig G V)))
    (continuous_const.mul (hρ.comp (continuous_trajTopConfig G V)))
  rw [iterTrajExpect_const_mul G s aSeq β Nc r V C (fun ω ↦ ρ (trajTopConfig V ω))] at h
  exact h

/-- **`TEA1` (`tiltedMean_le_of_tiltedPinnedBlock_le`).** An upper bound of the tilted pinned
    block at every coarsest field is an upper bound of the tilted mean. -/
theorem tiltedMean_le_of_tiltedPinnedBlock_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ f : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U)
    (hf : Continuous f) {C : ℝ}
    (hle : ∀ V : Link4D Nc → G, tiltedPinnedBlock s aSeq β Nc r ρ f V ≤ C) :
    ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U) /
      ymExpect4D G s β (scaleBox4D r Nc) ρ ≤ C := by
  have hρf : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ ρ U * f U := hρ.mul hf
  have hCρ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ C * ρ U :=
    continuous_const.mul hρ
  have h0 : ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U - C * ρ U) ≤ 0 :=
    ymExpect4D_le_of_pinnedBlock_le hs aSeq β Nc r
      (φ := fun U ↦ ρ U * f U - C * ρ U) (hρf.sub hCρ) (fun V ↦ by
      rw [pinnedBlock_tilt_sub_const hs aSeq β Nc r hρ hf C V]
      have hp := pinnedBlock_pos hs aSeq β Nc r hρ hρpos V
      have h1 := hle V
      unfold tiltedPinnedBlock at h1
      rw [div_le_iff₀ hp] at h1
      linarith)
  have hD : 0 < ymExpect4D G s β (scaleBox4D r Nc) ρ :=
    Aperanton.FineFibreGaussianShift4D.ymExpect4D_pos_of_pos hs β hρ hρpos
  rw [WilsonTimeSymmetries4D.ymExpect4D_sub G hs β _ hρf hCρ,
    WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β _ C ρ] at h0
  rw [div_le_iff₀ hD]
  linarith

/-- **`TEA1` (`le_tiltedMean_of_le_tiltedPinnedBlock`).** A lower bound of the tilted pinned
    block at every coarsest field is a lower bound of the tilted mean. -/
theorem le_tiltedMean_of_le_tiltedPinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ f : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U)
    (hf : Continuous f) {C : ℝ}
    (hge : ∀ V : Link4D Nc → G, C ≤ tiltedPinnedBlock s aSeq β Nc r ρ f V) :
    C ≤ ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U) /
      ymExpect4D G s β (scaleBox4D r Nc) ρ := by
  have hρf : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ ρ U * f U := hρ.mul hf
  have hCρ : Continuous fun U : Link4D (scaleBox4D r Nc) → G ↦ C * ρ U :=
    continuous_const.mul hρ
  have h0 : 0 ≤ ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U - C * ρ U) :=
    le_ymExpect4D_of_le_pinnedBlock hs aSeq β Nc r
      (φ := fun U ↦ ρ U * f U - C * ρ U) (hρf.sub hCρ) (fun V ↦ by
      rw [pinnedBlock_tilt_sub_const hs aSeq β Nc r hρ hf C V]
      have hp := pinnedBlock_pos hs aSeq β Nc r hρ hρpos V
      have h1 := hge V
      unfold tiltedPinnedBlock at h1
      rw [le_div_iff₀ hp] at h1
      linarith)
  have hD : 0 < ymExpect4D G s β (scaleBox4D r Nc) ρ :=
    Aperanton.FineFibreGaussianShift4D.ymExpect4D_pos_of_pos hs β hρ hρpos
  rw [WilsonTimeSymmetries4D.ymExpect4D_sub G hs β _ hρf hCρ,
    WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β _ C ρ] at h0
  rw [le_div_iff₀ hD]
  linarith

/-- **`TEA1` (`abs_tiltedMean_sub_le_of_tiltedPinnedBlock`).** A tilted pinned block within
    `δ` of a centre `g` at every coarsest field: the tilted mean is within `δ` of `g`. -/
theorem abs_tiltedMean_sub_le_of_tiltedPinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ f : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U)
    (hf : Continuous f) {g δ : ℝ}
    (hosc : ∀ V : Link4D Nc → G, |tiltedPinnedBlock s aSeq β Nc r ρ f V - g| ≤ δ) :
    |ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U) /
        ymExpect4D G s β (scaleBox4D r Nc) ρ - g| ≤ δ := by
  have hup := tiltedMean_le_of_tiltedPinnedBlock_le hs aSeq β Nc r hρ hρpos hf
    (C := g + δ) (fun V ↦ by have := (abs_le.mp (hosc V)).2; linarith)
  have hlo := le_tiltedMean_of_le_tiltedPinnedBlock hs aSeq β Nc r hρ hρpos hf
    (C := g - δ) (fun V ↦ by have := (abs_le.mp (hosc V)).1; linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **`TEA1` (`abs_mean_sub_tiltedMean_sub_le_of_pinnedBlock_osc`).** THE DIFFERENCE OF A MEAN
    AND A TILTED MEAN THROUGH THE PINNED BLOCKS: FROM the pinned block of `f'` within `δ` of
    `g` (on a ladder `aSeq`) and the tilted pinned block of `f` within `δ_tw` of `g_tw` (on a
    ladder `aSeq'`), at every coarsest field: the difference of Wilson's mean of `f'` and the
    tilted mean of `f` is within `δ + δ_tw` of the mismatch `g - g_tw` of the centres. -/
theorem abs_mean_sub_tiltedMean_sub_le_of_pinnedBlock_osc {s : G → ℝ} (hs : Continuous s)
    (aSeq aSeq' : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ f f' : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ)
    (hρpos : ∀ U, 0 < ρ U) (hf : Continuous f) (hf' : Continuous f') {g g_tw δ δ_tw : ℝ}
    (hplain : ∀ V : Link4D Nc → G, |pinnedBlock s aSeq β Nc r f' V - g| ≤ δ)
    (htw : ∀ V : Link4D Nc → G,
      |tiltedPinnedBlock s aSeq' β Nc r ρ f V - g_tw| ≤ δ_tw) :
    |(ymExpect4D G s β (scaleBox4D r Nc) f' -
        ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * f U) /
          ymExpect4D G s β (scaleBox4D r Nc) ρ) - (g - g_tw)| ≤ δ + δ_tw := by
  have h1up := ymExpect4D_le_of_pinnedBlock_le hs aSeq β Nc r hf' (C := g + δ)
    (fun V ↦ by have := (abs_le.mp (hplain V)).2; linarith)
  have h1lo := le_ymExpect4D_of_le_pinnedBlock hs aSeq β Nc r hf' (C := g - δ)
    (fun V ↦ by have := (abs_le.mp (hplain V)).1; linarith)
  have h2 := abs_le.mp
    (abs_tiltedMean_sub_le_of_tiltedPinnedBlock hs aSeq' β Nc r hρ hρpos hf htw)
  exact abs_le.mpr ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩

/-! ## Section 2 (`TEA2`). The twist -/

private lemma div_div_div_same {A B Z : ℝ} (hZ : Z ≠ 0) (hB : B ≠ 0) :
    A / B = A / Z / (B / Z) := by
  field_simp

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The twisted plaquette sum is continuous. -/
theorem continuous_twPlaqSum' {s : G → ℝ} (hs : Continuous s) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) : Continuous (twPlaqSum s ζ) := by
  unfold twPlaqSum
  exact continuous_finsetSum Finset.univ fun p _ ↦
    hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

/-- **`TEA2` (`twExpect_eq_tiltedMean`).** The twisted mean is Wilson's mean tilted by the
    ratio of the twisted weight to the weight. -/
theorem twExpect_eq_tiltedMean {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) (f : (Link4D N → G) → ℝ) :
    twExpect G s β N ζ f =
      ymExpect4D G s β N (fun U ↦ twRatio s β ζ U * f U) /
        ymExpect4D G s β N (twRatio s β ζ) := by
  have hZ := wilsonPartition4D_pos G hs β N
  have hnum : (∫ U : Link4D N → G, twBoltzmann s β ζ U * f U ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (twRatio s β ζ U * f U)
        ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      change twBoltzmann s β ζ U * f U = wilsonBoltzmann4D s β U * (twRatio s β ζ U * f U)
      rw [twBoltzmann_eq_mul_twRatio, mul_assoc])
  have hden : twPartition G s β N ζ =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * twRatio s β ζ U ∂(linkHaar4D G N) := by
    unfold twPartition
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      change twBoltzmann s β ζ U = wilsonBoltzmann4D s β U * twRatio s β ζ U
      rw [twBoltzmann_eq_mul_twRatio])
  have hB : (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * twRatio s β ζ U
      ∂(linkHaar4D G N)) ≠ 0 := by
    rw [← hden]
    exact (twPartition_pos G hs β N ζ).ne'
  unfold twExpect ymExpect4D
  rw [hnum, hden]
  exact div_div_div_same hZ.ne' hB

/-- **`TEA2` (`abs_periodicVortexExcessAction_sub_le_of_pinnedBlock_osc`).** THE EXCESS ACTION
    OF THE TWIST THROUGH THE PINNED BLOCKS. On the box reached by `r` block steps from the
    coarsest box `Nc`: FROM the pinned block of the plaquette sum within `δ` of `g` and the
    tilted pinned block of the twisted plaquette sum (the tilt the ratio of the twisted weight
    to the weight) within `δ_tw` of `g_tw`, at every coarsest field: the excess action of the
    twist is within `δ + δ_tw` of the mismatch `g - g_tw` of the centres. -/
theorem abs_periodicVortexExcessAction_sub_le_of_pinnedBlock_osc {s : G → ℝ}
    (hs : Continuous s) (aSeq aSeq' : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (z : Fin 4 → G) {g g_tw δ δ_tw : ℝ}
    (hplain : ∀ V : Link4D Nc → G,
      |pinnedBlock s aSeq β Nc r (twPlaqSum s 1) V - g| ≤ δ)
    (htw : ∀ V : Link4D Nc → G,
      |tiltedPinnedBlock s aSeq' β Nc r (twRatio s β (timeTwist 0 z))
        (twPlaqSum s (timeTwist 0 z)) V - g_tw| ≤ δ_tw) :
    |periodicVortexExcessAction G s β (scaleBox4D r Nc) z - (g - g_tw)| ≤ δ + δ_tw := by
  have h := abs_mean_sub_tiltedMean_sub_le_of_pinnedBlock_osc hs aSeq aSeq' β Nc r
    (continuous_twRatio G hs β (timeTwist 0 z)) (fun U ↦ Real.exp_pos _)
    (continuous_twPlaqSum' hs (timeTwist 0 z)) (continuous_twPlaqSum' hs 1) hplain htw
  unfold periodicVortexExcessAction
  rw [twExpect_eq_tiltedMean hs β (scaleBox4D r Nc) (timeTwist 0 z)
    (twPlaqSum s (timeTwist 0 z))]
  exact h

/-- **`TEA2` (`abs_periodicVortexExcessAction_le_of_pinnedBlock_osc`).** Under the hypotheses
    of the theorem above the excess action of the twist is at most
    `|g - g_tw| + δ + δ_tw` in absolute value. -/
theorem abs_periodicVortexExcessAction_le_of_pinnedBlock_osc {s : G → ℝ}
    (hs : Continuous s) (aSeq aSeq' : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (z : Fin 4 → G) {g g_tw δ δ_tw : ℝ}
    (hplain : ∀ V : Link4D Nc → G,
      |pinnedBlock s aSeq β Nc r (twPlaqSum s 1) V - g| ≤ δ)
    (htw : ∀ V : Link4D Nc → G,
      |tiltedPinnedBlock s aSeq' β Nc r (twRatio s β (timeTwist 0 z))
        (twPlaqSum s (timeTwist 0 z)) V - g_tw| ≤ δ_tw) :
    |periodicVortexExcessAction G s β (scaleBox4D r Nc) z| ≤ |g - g_tw| + δ + δ_tw := by
  have h := abs_periodicVortexExcessAction_sub_le_of_pinnedBlock_osc hs aSeq aSeq' β Nc r z
    hplain htw
  have h2 := abs_sub_abs_le_abs_sub (periodicVortexExcessAction G s β (scaleBox4D r Nc) z)
    (g - g_tw)
  linarith

/-- **`TEA2` (`abs_deriv_log_periodicTwistRatio_le_of_pinnedBlock_osc`).** Under the same
    hypotheses the derivative of the logarithm of the twist ratio in the coupling is at most
    `|g - g_tw| + δ + δ_tw` in absolute value. -/
theorem abs_deriv_log_periodicTwistRatio_le_of_pinnedBlock_osc {s : G → ℝ}
    (hs : Continuous s) (aSeq aSeq' : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (z : Fin 4 → G) {g g_tw δ δ_tw : ℝ}
    (hplain : ∀ V : Link4D Nc → G,
      |pinnedBlock s aSeq β Nc r (twPlaqSum s 1) V - g| ≤ δ)
    (htw : ∀ V : Link4D Nc → G,
      |tiltedPinnedBlock s aSeq' β Nc r (twRatio s β (timeTwist 0 z))
        (twPlaqSum s (timeTwist 0 z)) V - g_tw| ≤ δ_tw) :
    |deriv (fun b : ℝ ↦ Real.log (periodicTwistRatio G s b (scaleBox4D r Nc) z)) β| ≤
      |g - g_tw| + δ + δ_tw := by
  rw [(hasDerivAt_log_periodicTwistRatio G hs β (scaleBox4D r Nc) z).deriv, abs_neg]
  exact abs_periodicVortexExcessAction_le_of_pinnedBlock_osc hs aSeq aSeq' β Nc r z
    hplain htw

/-! ## Section 3 (`TEA3`). The walk in the coupling -/

/-- **`TEA3` (`periodicTwistRatio_pos`).** The twist ratio is positive. -/
theorem periodicTwistRatio_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (z : Fin 4 → G) : 0 < periodicTwistRatio G s β N z := by
  unfold periodicTwistRatio
  exact div_pos (CentreFluxSwapSplit4D.Zt_pos G hs β N z) (wilsonPartition4D_pos G hs β N)

/-- **`TEA3` (`periodicTwistRatio_mul_exp_le_and_le_mul_exp`).** THE WALK IN THE COUPLING:
    FROM `|excess action| ≤ B` at every coupling of `[β₁, β₂]`, the twist ratio at `β₂` is at
    least the twist ratio at `β₁` times `exp (-(B (β₂ - β₁)))` and at most that ratio times
    `exp (B (β₂ - β₁))`. -/
theorem periodicTwistRatio_mul_exp_le_and_le_mul_exp {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) {β₁ β₂ B : ℝ} (hβ : β₁ ≤ β₂)
    (hB : ∀ b ∈ Set.Icc β₁ β₂, |periodicVortexExcessAction G s b N z| ≤ B) :
    periodicTwistRatio G s β₁ N z * Real.exp (-(B * (β₂ - β₁))) ≤
        periodicTwistRatio G s β₂ N z ∧
      periodicTwistRatio G s β₂ N z ≤
        periodicTwistRatio G s β₁ N z * Real.exp (B * (β₂ - β₁)) := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun b : ℝ ↦ Real.log (periodicTwistRatio G s b N z))
    (f' := fun b : ℝ ↦ - periodicVortexExcessAction G s b N z)
    (s := Set.Icc β₁ β₂) (x := β₁) (y := β₂) (C := B)
    (fun b _ ↦ (hasDerivAt_log_periodicTwistRatio G hs b N z).hasDerivWithinAt)
    (fun b hb ↦ by rw [Real.norm_eq_abs, abs_neg]; exact hB b hb)
    (convex_Icc β₁ β₂) (Set.left_mem_Icc.mpr hβ) (Set.right_mem_Icc.mpr hβ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hβ)] at hmv
  have h := abs_le.mp hmv
  have hp1 := periodicTwistRatio_pos hs β₁ N z
  have hp2 := periodicTwistRatio_pos hs β₂ N z
  constructor
  · have e : periodicTwistRatio G s β₁ N z * Real.exp (-(B * (β₂ - β₁))) =
        Real.exp (Real.log (periodicTwistRatio G s β₁ N z) - B * (β₂ - β₁)) := by
      rw [Real.exp_sub, Real.exp_log hp1, Real.exp_neg, div_eq_mul_inv]
    rw [e, ← Real.exp_log hp2]
    exact Real.exp_le_exp.mpr (by linarith [h.1])
  · have e : periodicTwistRatio G s β₁ N z * Real.exp (B * (β₂ - β₁)) =
        Real.exp (Real.log (periodicTwistRatio G s β₁ N z) + B * (β₂ - β₁)) := by
      rw [Real.exp_add, Real.exp_log hp1]
    rw [e]
    nth_rewrite 1 [← Real.exp_log hp2]
    exact Real.exp_le_exp.mpr (by linarith [h.2])

/-! ## Section 4 (`TEA4`). The beds -/

/-- **`TEA4` (`tiltedPinnedBlock_one`).** At the tilt `1` the tilted pinned block is the
    pinned block. -/
theorem tiltedPinnedBlock_one {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (f : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) :
    tiltedPinnedBlock s aSeq β Nc r (fun _ ↦ 1) f V = pinnedBlock s aSeq β Nc r f V := by
  have h1 : pinnedBlock s aSeq β Nc r (fun _ ↦ (1 : ℝ)) V = 1 :=
    iterTrajExpect_const G hs aSeq β Nc r V 1
  unfold tiltedPinnedBlock
  rw [h1, div_one]
  simp only [one_mul]

/-- **`TEA4` (`tiltedPinnedBlock_const`).** The tilted pinned block of a constant is the
    constant, at every tilt, every ladder and every coarsest field. -/
theorem tiltedPinnedBlock_const {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U)
    (c : ℝ) (V : Link4D Nc → G) :
    tiltedPinnedBlock s aSeq β Nc r ρ (fun _ ↦ c) V = c := by
  have hp := pinnedBlock_pos hs aSeq β Nc r hρ hρpos V
  have h := pinnedBlock_tilt_sub_const hs aSeq β Nc r hρ (f := fun _ ↦ c) continuous_const
    c V
  have hzero : pinnedBlock s aSeq β Nc r (fun U ↦ ρ U * c - c * ρ U) V = 0 := by
    have hfun : (fun U : Link4D (scaleBox4D r Nc) → G ↦ ρ U * c - c * ρ U) =
        fun _ ↦ (0 : ℝ) := by
      funext U
      ring
    rw [hfun]
    exact iterTrajExpect_const G hs aSeq β Nc r V 0
  rw [hzero] at h
  unfold tiltedPinnedBlock
  rw [div_eq_iff hp.ne']
  linarith

/-- **`TEA4` (`tiltedPinnedBlock_zero_sharpness`).** With at least one rung and every
    sharpness `0`, the tilted pinned block is the tilted mean at every coarsest field. -/
theorem tiltedPinnedBlock_zero_sharpness {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ρ f : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hρ : Continuous ρ)
    (hf : Continuous f) (V : Link4D Nc → G) :
    tiltedPinnedBlock s (fun _ ↦ 0) β Nc (r + 1) ρ f V =
      ymExpect4D G s β (scaleBox4D (r + 1) Nc) (fun U ↦ ρ U * f U) /
        ymExpect4D G s β (scaleBox4D (r + 1) Nc) ρ := by
  unfold tiltedPinnedBlock
  rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r (φ := fun U ↦ ρ U * f U)
      (hρ.mul hf) V,
    pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hρ V]

/-- **`TEA4` (`periodicVortexExcessAction_eq_centres_mismatch_zero_sharpness`).** THE BED OF
    THE SHARPNESS ZERO: with at least one rung and every sharpness `0`, the excess action of
    the twist is the pinned block of the plaquette sum at any coarsest field minus the tilted
    pinned block of the twisted plaquette sum at any coarsest field. The oscillations are
    `0` and the whole excess action sits in the mismatch of the centres. -/
theorem periodicVortexExcessAction_eq_centres_mismatch_zero_sharpness {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (z : Fin 4 → G) (V V' : Link4D Nc → G) :
    periodicVortexExcessAction G s β (scaleBox4D (r + 1) Nc) z =
      pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) (twPlaqSum s 1) V -
        tiltedPinnedBlock s (fun _ ↦ 0) β Nc (r + 1) (twRatio s β (timeTwist 0 z))
          (twPlaqSum s (timeTwist 0 z)) V' := by
  rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r (continuous_twPlaqSum' hs 1) V,
    tiltedPinnedBlock_zero_sharpness hs β Nc r (continuous_twRatio G hs β (timeTwist 0 z))
      (continuous_twPlaqSum' hs (timeTwist 0 z)) V',
    ← twExpect_eq_tiltedMean hs β (scaleBox4D (r + 1) Nc) (timeTwist 0 z)
      (twPlaqSum s (timeTwist 0 z))]
  rfl

end

end Aperanton.TwistExcessActionThroughThePinnedBlock4D
