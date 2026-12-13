/-
  Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
  The good set of root 949 by Markov's inequality: FROM one mean under the whole weight of the
  rest (the mean of a bound of the least gluing cost of the pocket's hole), the named statement
  of root 949 with the share 1/2, and part (c) of the rung theorem.
-/
import Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D

/-!
# The good remainder from the mean of the least gluing cost

## What it binds

The factor of the rest `restDensity` of root 949 (the density `stapledBlockKer *
wilsonBoltzmann4D` of one block step with the terms that touch the pocket region removed, as a
function of the values of the rest of a decidable set `S` of fine links), root 944's
`gluingCost`, root 949's named statement `PocketGoodRemainderMeanGluingCostHyp`, and the
one-rung conditional weight `stepSetCondExpect` of the connected bad pockets.

## What the module proves

* `MLC1` (`continuous_restDensity`, `restDensity_pos`). The factor of the rest is continuous
  and positive.
* `MLC2` (`goodRemainder_of_meanBound`). THE GOOD SET BY MARKOV: for a measurable `w₀` with
  values in `[0, Bw₀]` on the values of the rest and `c̄ > 0` with
  `∫ restDensity * w₀ ≤ c̄ ∫ restDensity`: the set `Gd = {w₀ ≤ 2 c̄}` carries the share `1/2`
  of the weight of the rest, `(1/2) ∫ restDensity ≤ ∫_Gd restDensity`, and
  `∫_Gd restDensity * w₀ ≤ 2 c̄ ∫_Gd restDensity`.
* `MLC3` (`PocketMeanLeastGluingCostHyp`,
  `pocketGoodRemainderMeanGluingCostHyp_of_meanLeastGluingCost`,
  `stepSetCondExpect_exists_connectedBadPocket_le_of_meanLeastGluingCost`).
  `PocketMeanLeastGluingCostHyp` says that for every `K`-connected pocket `P` that meets the
  seed there are a measurable `w₀` with values in `[0, Bw₀]` such that EVERY value `y` of the
  rest has a filling of the hole of gluing cost at most `w₀ y`, and `c̄ > 0` with
  `2 c̄ ≤ C₁ |P|` and `∫ restDensity * w₀ ≤ c̄ ∫ restDensity`. It gives root 949's named
  statement with the share `1/2`; and FROM it, with `(2 K + 1)^8 (2 q₀) ≤ 1/2`: the one-rung
  conditional weight that some `K`-connected pocket of at least `k ≥ 1` bad cells meets the
  seed is at most `2 |seed| ((2 K + 1)^8 (2 q₀))^k`,
  `q₀ = C_K^8 exp ((1 + τ) (16 β 384 + 112 a 8) ε + (1 + θ) C₁ - m) (M^(2 d²))^128`,
  `m = min (β δ_f) (a (δ_w / 2 - 128 δ_f))`.

## How it meets the other roots

Root 949 asks, for each pocket, a good set of the rest with a share of the rest's weight and
the mean of a cost bound on that set. Here the good set is made from ONE mean under the whole
weight of the rest, so part (c) of the rung theorem (the proof line's 16.36 to 16.44) has the
hypothesis: under the weight of the lattice with the pocket's blocks removed, at the given
coarse field, the mean of a bound of the least cost of filling the pocket's hole is at most
`(C₁ / 2) |P|`. The constant `q₀` is a power of `β` times `e^((1 + θ) C₁ - m)` (with `ε` of
the order `1 / β`, `M` of the order `β^(1/2)`), so a mean cost of the order of `m` for each
cell is enough: a mean of the order 1 for each cell is not asked.

## Its strength

`MLC3`'s last theorem takes `PocketMeanLeastGluingCostHyp` as a hypothesis: no statement of
the module derives it. `MLC1`, `MLC2` and the passage from `PocketMeanLeastGluingCostHyp` to
root 949's statement have no hypothesis beyond the ones they name.

## The domain of the theorems

`MLC1`, `MLC2`: every compact second countable Hausdorff group, every continuous unitary
representation, every doubled 4D torus, every region of blocks, every decidable set `S`, every
coarse field and configuration outside `S`; `w₀` measurable with values in `[0, Bw₀]`,
`c̄ > 0`. `MLC3`: every compact connected simple Lie group with its matrix carrier, `a ≥ 0`,
`β ≥ 0`, `0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `θ > 0`, `θ τ = 1`, `M ≥ 1`, `4 d² < ε M²`, every `K`,
every seed set, `k ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D

noncomputable section

/-! ## Section 1 (`MLC1`). The factor of the rest is continuous and positive -/

/-- **`MLC1` (`continuous_restDensity`).** The factor of the rest is continuous in the values of
    the rest. -/
theorem continuous_restDensity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y := by
  unfold restDensity
  exact (continuous_restFactor G R hNf a β Λ Vc).comp
    ((continuous_touchPatch hNf Λ S U).comp (continuous_const.prodMk continuous_id))

/-- **`MLC1` (`restDensity_pos`).** The factor of the rest is positive. -/
theorem restDensity_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) :
    0 < restDensity G R hNf a β Λ S Vc U y := by
  unfold restDensity
  exact restFactor_pos G R hNf a β Λ Vc _

/-! ## Section 2 (`MLC2`). The good set by Markov's inequality -/

/-- **`MLC2` (`goodRemainder_of_meanBound`).** THE GOOD SET BY MARKOV. For a measurable `w₀`
    with values in `[0, Bw₀]` on the values of the rest and `c̄ > 0` with
    `∫ restDensity * w₀ ≤ c̄ ∫ restDensity`: the set `{w₀ ≤ 2 c̄}` carries the share `1/2` of
    the weight of the rest, and the integral of `restDensity * w₀` over it is at most `2 c̄`
    times the integral of `restDensity` over it. -/
theorem goodRemainder_of_meanBound (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    {w₀ : ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) → ℝ} (hw₀_m : Measurable w₀)
    (hw₀_nn : ∀ y, 0 ≤ w₀ y) {Bw₀ : ℝ} (hw₀_b : ∀ y, w₀ y ≤ Bw₀)
    {cbar : ℝ} (hcbar : 0 < cbar)
    (hmean : ∫ y, restDensity G R hNf a β Λ S Vc U y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    (1 / 2 : ℝ) * ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      ∫ y, ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
          (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ∧
    ∫ y, ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
          (restDensity G R hNf a β Λ S Vc U) y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      2 * cbar *
        ∫ y, ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
          (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) := by
  have hρc := continuous_restDensity G R hNf a β Λ S Vc U
  obtain ⟨Bρ, hBρ⟩ := isCompact_univ.exists_bound_of_continuousOn hρc.continuousOn
  have hρ_nn : ∀ y, 0 ≤ restDensity G R hNf a β Λ S Vc U y := fun y ↦
    (restDensity_pos G R hNf a β Λ S Vc U y).le
  have hBρ0 : 0 ≤ Bρ :=
    (norm_nonneg _).trans (hBρ (fun _ ↦ (1 : G)) (Set.mem_univ _))
  have hρ_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y)
      (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
    Integrable.of_bound hρc.measurable.aestronglyMeasurable Bρ
      (Filter.Eventually.of_forall fun y ↦ hBρ y (Set.mem_univ y))
  have hGd : MeasurableSet {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
      w₀ y ≤ 2 * cbar} := measurableSet_le hw₀_m measurable_const
  have hρG_m : Measurable (({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
      w₀ y ≤ 2 * cbar}).indicator (restDensity G R hNf a β Λ S Vc U)) :=
    hρc.measurable.indicator hGd
  have hρG_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
        (restDensity G R hNf a β Λ S Vc U) y)
      (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
    hρ_int.indicator hGd
  have hw₀_norm : ∀ y, ‖w₀ y‖ ≤ |Bw₀| := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw₀_nn y)]
    exact (hw₀_b y).trans (le_abs_self _)
  have hρw_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restDensity G R hNf a β Λ S Vc U y * w₀ y)
      (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
    Integrable.of_bound (hρc.measurable.mul hw₀_m).aestronglyMeasurable (Bρ * |Bw₀|)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul (hBρ y (Set.mem_univ y)) (hw₀_norm y) (norm_nonneg _) hBρ0)
  have hρGw_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
        (restDensity G R hNf a β Λ S Vc U) y * w₀ y)
      (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
    Integrable.of_bound (hρG_m.mul hw₀_m).aestronglyMeasurable (Bρ * |Bw₀|)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        refine mul_le_mul ?_ (hw₀_norm y) (norm_nonneg _) hBρ0
        by_cases hy : w₀ y ≤ 2 * cbar
        · have hmem : y ∈ {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
              w₀ y ≤ 2 * cbar} := hy
          rw [Set.indicator_of_mem hmem]
          exact hBρ y (Set.mem_univ y)
        · have hnmem : y ∉ {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
              w₀ y ≤ 2 * cbar} := hy
          rw [Set.indicator_of_notMem hnmem, norm_zero]
          exact hBρ0)
  constructor
  · -- the share: twice `c̄` times the weight off the set is at most the mean
    have hdiff_int : Integrable (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
        restDensity G R hNf a β Λ S Vc U y -
          ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
            (restDensity G R hNf a β Λ S Vc U) y)
        (Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
      hρ_int.sub hρG_int
    have hpt : ∀ y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G,
        2 * cbar * (restDensity G R hNf a β Λ S Vc U y -
          ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
            (restDensity G R hNf a β Λ S Vc U) y) ≤
        restDensity G R hNf a β Λ S Vc U y * w₀ y := by
      intro y
      by_cases hy : w₀ y ≤ 2 * cbar
      · have hmem : y ∈ {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
            w₀ y ≤ 2 * cbar} := hy
        rw [Set.indicator_of_mem hmem, sub_self, mul_zero]
        exact mul_nonneg (hρ_nn y) (hw₀_nn y)
      · have hnmem : y ∉ {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
            w₀ y ≤ 2 * cbar} := hy
        rw [Set.indicator_of_notMem hnmem, sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_left (not_le.mp hy).le (hρ_nn y)
    have hmono := integral_mono (hdiff_int.const_mul (2 * cbar)) hρw_int hpt
    rw [integral_const_mul, integral_sub hρ_int hρG_int] at hmono
    have h3 := hmono.trans hmean
    obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y, restDensity G R hNf a β Λ S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
      ⟨_, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J : ℝ, J =
        ∫ y, ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
          (restDensity G R hNf a β Λ S Vc U) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
      ⟨_, rfl⟩
    rw [← hI, ← hJ] at h3 ⊢
    have e1 : 2 * cbar * (I - J) = 2 * (cbar * I) - 2 * (cbar * J) := by ring
    rw [e1] at h3
    have h4 : cbar * I ≤ cbar * (2 * J) := by
      have e2 : cbar * (2 * J) = 2 * (cbar * J) := by ring
      rw [e2]
      linarith
    have h5 : I ≤ 2 * J := le_of_mul_le_mul_left h4 hcbar
    linarith
  · -- the mean on the set: `w₀ ≤ 2 c̄` there
    have hpt : ∀ y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G,
        ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
          (restDensity G R hNf a β Λ S Vc U) y * w₀ y ≤
        2 * cbar *
          ({y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G | w₀ y ≤ 2 * cbar}).indicator
            (restDensity G R hNf a β Λ S Vc U) y := by
      intro y
      by_cases hy : w₀ y ≤ 2 * cbar
      · have hmem : y ∈ {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
            w₀ y ≤ 2 * cbar} := hy
        rw [Set.indicator_of_mem hmem, mul_comm (2 * cbar)]
        exact mul_le_mul_of_nonneg_left hy (hρ_nn y)
      · have hnmem : y ∉ {y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G |
            w₀ y ≤ 2 * cbar} := hy
        rw [Set.indicator_of_notMem hnmem, zero_mul, mul_zero]
    have hmono := integral_mono hρGw_int (hρG_int.const_mul (2 * cbar)) hpt
    rw [integral_const_mul] at hmono
    exact hmono

/-! ## Section 3 (`MLC3`). Part (c) from the mean of the least gluing cost -/

/-- THE NAMED STATEMENT IN MEAN FORM: for every `K`-connected pocket `P` that meets the seed
    there are a measurable `w₀` with values in `[0, Bw₀]` on the values of the rest such that
    every value `y` of the rest has a filling of the hole of `P` of gluing cost at most `w₀ y`,
    and a number `c̄ > 0` with `2 c̄ ≤ C₁ |P|`, such that the integral of the weight of the rest
    times `w₀` is at most `c̄` times the integral of the weight of the rest. -/
def PocketMeanLeastGluingCostHyp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) (C₁ : ℝ) : Prop :=
  ∀ P : Finset (Site4D Nc), IsStepConnected4D K P → (P ∩ Ω_seed).Nonempty →
    ∃ (w₀ : ({e : Subtype S // ¬ touchHole hNf P S e} → G) → ℝ) (Bw₀ cbar : ℝ),
      Measurable w₀ ∧ (∀ y, 0 ≤ w₀ y) ∧ (∀ y, w₀ y ≤ Bw₀) ∧ 0 < cbar ∧
      (∀ y, ∃ x₀ : {e : Subtype S // touchHole hNf P S e} → G,
        gluingCost L.carrier.rep hNf a β P S Vc U x₀ y ≤ w₀ y) ∧
      2 * cbar ≤ C₁ * (P.card : ℝ) ∧
      ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y * w₀ y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G) ≤
      cbar * ∫ y, restDensity G L.carrier.rep hNf a β P S Vc U y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf P S e} ↦ probHaar G)

/-- **`MLC3` (`pocketGoodRemainderMeanGluingCostHyp_of_meanLeastGluingCost`).** The mean form
    gives root 949's named statement with the share `1/2`. -/
theorem pocketGoodRemainderMeanGluingCostHyp_of_meanLeastGluingCost {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {C₁ : ℝ}
    (h : PocketMeanLeastGluingCostHyp L hNf a β S Vc U K Ω_seed C₁) :
    PocketGoodRemainderMeanGluingCostHyp L hNf a β S Vc U K Ω_seed (1 / 2) C₁ := by
  unfold PocketGoodRemainderMeanGluingCostHyp
  intro P hPc hPm
  obtain ⟨w₀, Bw₀, cbar, hw₀_m, hw₀_nn, hw₀_b, hcbar, hfill, hC, hmean⟩ := h P hPc hPm
  obtain ⟨hshare, hcost⟩ := goodRemainder_of_meanBound G L.carrier.rep hNf a β P S Vc U
    hw₀_m hw₀_nn hw₀_b hcbar hmean
  refine ⟨{y | w₀ y ≤ 2 * cbar}, w₀, Bw₀, 2 * cbar,
    measurableSet_le hw₀_m measurable_const, hw₀_m, ?_, fun y _ ↦ hfill y, hshare, hC, hcost⟩
  intro y
  rw [abs_of_nonneg (hw₀_nn y)]
  exact hw₀_b y

/-- **`MLC3` (`stepSetCondExpect_exists_connectedBadPocket_le_of_meanLeastGluingCost`).** PART
    (c) OF THE RUNG THEOREM FROM ONE MEAN: from `PocketMeanLeastGluingCostHyp` with the constant
    `C₁`, and `(2 K + 1)^8 (2 q₀) ≤ 1 / 2`, the one-rung conditional weight that some
    `K`-connected pocket of at least `k ≥ 1` bad cells meets the seed is at most
    `2 |seed| ((2 K + 1)^8 (2 q₀))^k`. -/
theorem stepSetCondExpect_exists_connectedBadPocket_le_of_meanLeastGluingCost {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (K : ℕ) (Ω_seed : Finset (Site4D Nc)) {C₁ : ℝ}
    (hML : PocketMeanLeastGluingCostHyp L hNf a β S Vc U K Ω_seed C₁)
    (hq_half : (((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
      ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
        Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128)) ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ((existsConnectedBadPocketSection
          (fun z ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
          K Ω_seed k).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      2 * (Ω_seed.card : ℝ) * ((((2 * K + 1) ^ 8 : ℕ) : ℝ) * (2 *
        ((Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a)) ^ (L.repDim * (L.repDim * 2))) ^ 8 *
          Real.exp ((1 + τ) * ((16 * β * 384 + 112 * a * 8) * ε) + (1 + θ) * C₁ -
            min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
          ((M : ℝ) ^ (L.repDim * (L.repDim * 2))) ^ 128))) ^ k := by
  have h2 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  have hGR := pocketGoodRemainderMeanGluingCostHyp_of_meanLeastGluingCost L hNf a β S Vc U K
    Ω_seed hML
  have h := stepSetCondExpect_exists_connectedBadPocket_le_of_goodRemainder L hNf ha hβ hδf
    hgap hM hMε hθ hθτ S Vc U K Ω_seed (α := 1 / 2) (by norm_num) (by norm_num) hGR
    (by rw [h2]; exact hq_half) hk
  rw [h2] at h
  exact h

end

end Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
