/-
  Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
  The one-rung conditional mean of a centre pickup over ANY set of fine links that holds the
  nested region is within root 930's bound of the reference pickup of the coarse field, plus
  `2 BΨ` times the conditional weight, over that set, that a cell of the region's 2-ring is bad.
-/
import Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

/-!
# The first rung inside a wide slice: the reference pickup and the weight of the ring

WHAT IT BINDS. The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed
coarse field, through the one-rung conditional means `stepSetCondExpect` over two nested sets
of fine links (the tower rule of root 914), root 852's bad cell event `cellBadStepEvent` at
the cells of the 2-ring `regTwoBlockBuffer4D` of a region, and the reference pickup
`oneRungRefPickup` of root 931 with the bound of root 930.

WHAT THE MODULE PROVES.

* (`WSR0`) `stepSetCondExpect_near_const_of_inner_on_event`: for decidable sets `S_a ⊆ S` of
  fine links, a measurable `F` bounded by `B`, a number `c` with `|c| ≤ B`, `ε ≥ 0` and a
  measurable set `E` of fine configurations: if `|E_{S_a}[F](U') - c| ≤ ε` at every `U'` of
  `E`, then at every fine configuration `U`

      |E_S[F](U) - c| ≤ ε + 2 B E_S[1_{Eᶜ}](U).

* (`WSR1`) `goodRingEvent`, the fine configurations with no bad cell at `(δ_f, δ_w)` in the
  2-ring of a region at a coarse field; `measurableSet_goodRingEvent`;
  `stepSetCondExpect_compl_goodRingEvent_le_sum`: the one-rung conditional weight of its
  complement is at most the sum, over the cells of the 2-ring, of the conditional weights
  that the cell is bad.
* (`WSR2`) `wideSet_stepSetCondExpect_near_of_goodRing`: `WSR0` with `E` the good ring of a
  region and the sum of `WSR1`.
* (`WSR3`) `nestedBallAnnulus_wideSlice_mean_near_refPickup`, THE FIRST RUNG INSIDE A WIDE
  SLICE: for every decidable set `S` of fine links that holds the slice of the nested region
  `Θ` of index `M' + 2`, at a coarse field with plaquettes at most `T` on the 1-collar of
  `Θ` and at EVERY fine configuration `U`,

      |E_S[Φ](Vc, U) - oneRungRefPickup Θ Φ Vc| ≤
        2 ε₁ + 4 BΨ (4 e^(δ_max) (e^(δ_max) - 1) + θ^(K + 1))
          + 2 BΨ Σ_{y in the 2-ring of Θ} E_S[1{y is bad at (δ_f', δ_w')}](Vc, U).

THE DOMAIN OF THE THEOREMS. `WSR0`: every compact second countable group with its Haar
measure, every continuous `s`, real `a`, `β`, every pair of lattices. `WSR1`, `WSR2`: every
compact connected simple Lie group with its matrix carrier, every doubled 4D torus, every
region. `WSR3`: the domain of root 930 with `δ_f' ≥ 0`, `δ_w' ≥ 0`; no hypothesis on the fine
configuration.
-/

set_option autoImplicit false

namespace Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

noncomputable section

/-! ## Section 0 (`WSR0`). The mean over a set from the mean over an inner set on an event -/

/-- **`WSR0` (`stepSetCondExpect_near_const_of_inner_on_event`).** If the one-rung conditional
    mean over an inner set of fine links is within `ε` of a number `c` at every configuration
    of a measurable set `E`, then the mean over every larger set is within
    `ε + 2 B E_S[1_{Eᶜ}]` of `c` at every configuration. -/
theorem stepSetCondExpect_near_const_of_inner_on_event (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {F : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {B : ℝ} (hF_b : ∀ U, |F U| ≤ B)
    {c ε : ℝ} (hc : |c| ≤ B) (hε : 0 ≤ ε)
    {E : Set (Link4D Nf → G)} (hE : MeasurableSet E) (Vc : Link4D Nc → G)
    (hclose : ∀ U' ∈ E,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a F Vc U' - c| ≤ ε)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U - c| ≤
      ε + 2 * B * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (Eᶜ.indicator fun _ ↦ (1 : ℝ)) Vc U := by
  have hB0 : 0 ≤ B := (abs_nonneg c).trans hc
  have h2B : (0 : ℝ) ≤ 2 * B := by linarith
  obtain ⟨g, hg⟩ : ∃ g : (Link4D Nf → G) → ℝ, g = fun U' ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a F Vc U' := ⟨_, rfl⟩
  have hg_m : Measurable g := by
    rw [hg]
    exact measurable_stepSetCondExpect G hs a β S_a hF_m Vc
  have hg_b : ∀ U' : Link4D Nf → G, |g U'| ≤ B := fun U' ↦ by
    rw [hg]
    exact abs_stepSetCondExpect_le G hs a β S_a hF_m hF_b Vc U'
  obtain ⟨ind, hind⟩ : ∃ ind : (Link4D Nf → G) → ℝ,
      ind = Eᶜ.indicator fun _ ↦ (1 : ℝ) := ⟨_, rfl⟩
  have hind_m : Measurable ind := by
    rw [hind]
    exact measurable_const.indicator hE.compl
  have hind_r : ∀ U' : Link4D Nf → G, 0 ≤ ind U' ∧ ind U' ≤ 1 := fun U' ↦ by
    rw [hind]
    exact indicator_one_mem_Icc Eᶜ U'
  have hind_b : ∀ U' : Link4D Nf → G, |ind U'| ≤ 1 := fun U' ↦ by
    rw [abs_of_nonneg (hind_r U').1]
    exact (hind_r U').2
  have hpt : ∀ U' : Link4D Nf → G, |g U' - c| ≤ ε + 2 * B * ind U' := fun U' ↦ by
    by_cases hU' : U' ∈ E
    · have h0 : ind U' = 0 := by
        rw [hind]
        exact Set.indicator_of_notMem (fun h : U' ∈ Eᶜ ↦ absurd hU' h) _
      have hcl : |g U' - c| ≤ ε := by
        rw [hg]
        exact hclose U' hU'
      rw [h0, mul_zero, add_zero]
      exact hcl
    · have h1 : ind U' = 1 := by
        rw [hind]
        exact Set.indicator_of_mem hU' _
      have h2 := (abs_sub (g U') c).trans (add_le_add (hg_b U') hc)
      rw [h1, mul_one]
      linarith
  have h2ind_m : Measurable fun U' : Link4D Nf → G ↦ 2 * B * ind U' :=
    hind_m.const_mul (2 * B)
  have h2ind_b : ∀ U' : Link4D Nf → G, |2 * B * ind U'| ≤ 2 * B := fun U' ↦ by
    rw [abs_mul, abs_of_nonneg h2B]
    exact mul_le_of_le_one_right h2B (hind_b U')
  have hn2ind_m : Measurable fun U' : Link4D Nf → G ↦ -(2 * B) * ind U' :=
    hind_m.const_mul (-(2 * B))
  have hn2ind_b : ∀ U' : Link4D Nf → G, |-(2 * B) * ind U'| ≤ 2 * B := fun U' ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg h2B]
    exact mul_le_of_le_one_right h2B (hind_b U')
  have hEind : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ 2 * B * ind U') Vc U =
      2 * B * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S ind Vc U :=
    stepSetCondExpect_const_mul G s a β S (2 * B) ind Vc U
  have hEnind : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ -(2 * B) * ind U') Vc U =
      -(2 * B) * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S ind Vc U :=
    stepSetCondExpect_const_mul G s a β S (-(2 * B)) ind Vc U
  -- the upper side
  have hup_le := stepSetCondExpect_mono G hs a β S hg_m
    (h₂ := fun U' ↦ (c + ε) + 2 * B * ind U')
    (measurable_const.add h2ind_m) hg_b (B₂ := |c + ε| + 2 * B)
    (fun U' ↦ (abs_add_le _ _).trans (add_le_add le_rfl (h2ind_b U')))
    (fun U' ↦ by linarith [le_abs_self (g U' - c), hpt U']) Vc U
  have hup_eq := stepSetCondExpect_add G hs a β S
    (h₁ := fun _ : Link4D Nf → G ↦ c + ε) (h₂ := fun U' ↦ 2 * B * ind U')
    measurable_const h2ind_m (B₁ := |c + ε|) (fun _ ↦ le_rfl) h2ind_b Vc U
  rw [stepSetCondExpect_const G hs a β S (c + ε) Vc U, hEind] at hup_eq
  -- the lower side
  have hlo_le := stepSetCondExpect_mono G hs a β S
    (h₁ := fun U' ↦ (c - ε) + -(2 * B) * ind U')
    (measurable_const.add hn2ind_m) hg_m (B₁ := |c - ε| + 2 * B)
    (fun U' ↦ (abs_add_le _ _).trans (add_le_add le_rfl (hn2ind_b U'))) hg_b
    (fun U' ↦ by linarith [neg_abs_le (g U' - c), hpt U']) Vc U
  have hlo_eq := stepSetCondExpect_add G hs a β S
    (h₁ := fun _ : Link4D Nf → G ↦ c - ε) (h₂ := fun U' ↦ -(2 * B) * ind U')
    measurable_const hn2ind_m (B₁ := |c - ε|) (fun _ ↦ le_rfl) hn2ind_b Vc U
  rw [stepSetCondExpect_const G hs a β S (c - ε) Vc U, hEnind] at hlo_eq
  -- the tower rule
  have hgE : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S g Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U := by
    rw [hg]
    exact stepSetCondExpect_tower G hs a β S_a S hsub hF_m hF_b Vc U
  rw [← hind, abs_le]
  constructor
  · linarith [hlo_le, hlo_eq, hgE]
  · linarith [hup_le, hup_eq, hgE]

/-! ## Section 1 (`WSR1`). The good ring of a region -/

/-- **`WSR1` (`goodRingEvent`).** The fine configurations with no bad cell at `(δ_f, δ_w)` in
    the 2-ring of a region, at a coarse field. -/
def goodRingEvent {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) : Set (Link4D Nf → G) :=
  {U' | ∀ y ∈ regCollarBlocks Nc 2 Λ, y ∉ Λ → (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w y}

/-- The fine configurations at which a cell is bad, at a coarse field, are a measurable set. -/
theorem measurableSet_badCellSection {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Vc : Link4D Nc → G)
    (z : Site4D Nc) :
    MeasurableSet {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z} :=
  measurableSet_preimage (measurable_const.prodMk measurable_id)
    (measurableSet_cellBadStepEvent L hNf δ_f δ_w z)

/-- **`WSR1` (`measurableSet_goodRingEvent`).** The good ring of a region is a measurable
    set. -/
theorem measurableSet_goodRingEvent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ_f δ_w : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) :
    MeasurableSet (goodRingEvent L hNf δ_f δ_w Λ Vc) := by
  have heq : goodRingEvent L hNf δ_f δ_w Λ Vc =
      ⋂ y ∈ regTwoBlockBuffer4D Nc Λ,
        {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y}ᶜ := by
    ext U'
    rw [Set.mem_iInter₂]
    constructor
    · intro h y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
      exact h y hy1 hy2
    · intro h
      change ∀ y ∈ regCollarBlocks Nc 2 Λ, y ∉ Λ →
        (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w y
      intro y hy1 hy2
      exact h y (Finset.mem_sdiff.mpr ⟨hy1, hy2⟩)
  rw [heq]
  exact Finset.measurableSet_biInter _ fun y _ ↦
    (measurableSet_badCellSection L hNf δ_f δ_w Vc y).compl

/-- **`WSR1` (`stepSetCondExpect_compl_goodRingEvent_le_sum`).** The one-rung conditional weight
    that the ring of a region is not good is at most the sum, over the cells of the 2-ring, of
    the conditional weights that the cell is bad. -/
theorem stepSetCondExpect_compl_goodRingEvent_le_sum {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (δ_f δ_w : ℝ) (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        ((goodRingEvent L hNf δ_f δ_w Λ Vc)ᶜ.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      ∑ y ∈ regTwoBlockBuffer4D Nc Λ,
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
          ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y}.indicator
            fun _ ↦ (1 : ℝ)) Vc U := by
  refine stepSetCondExpect_indicator_le_sum G L.carrier.continuous_wilsonPlaq a β S
    (regTwoBlockBuffer4D Nc Λ)
    (fun y ↦ {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y})
    (fun y ↦ measurableSet_badCellSection L hNf δ_f δ_w Vc y)
    (measurableSet_goodRingEvent L hNf δ_f δ_w Λ Vc).compl (fun U' hU' ↦ ?_) Vc U
  by_contra hcon
  apply hU'
  change ∀ y ∈ regCollarBlocks Nc 2 Λ, y ∉ Λ →
    (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w y
  intro y hy1 hy2 hbad
  exact hcon ⟨y, Finset.mem_sdiff.mpr ⟨hy1, hy2⟩, hbad⟩

/-! ## Section 2 (`WSR2`). The mean over a wide set at a good ring -/

/-- **`WSR2` (`wideSet_stepSetCondExpect_near_of_goodRing`).** If the one-rung conditional mean
    over an inner set is within `ε` of `c` at every fine configuration whose ring of a region is
    good, then the mean over every larger set is within `ε` plus `2 B` times the sum of the
    conditional weights of the bad cells of the 2-ring, at every fine configuration. -/
theorem wideSet_stepSetCondExpect_near_of_goodRing {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {F : (Link4D Nf → G) → ℝ} (hF_m : Measurable F) {B : ℝ} (hF_b : ∀ U, |F U| ≤ B)
    {c ε : ℝ} (hc : |c| ≤ B) (hε : 0 ≤ ε)
    (δ_f δ_w : ℝ) (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G)
    (hclose : ∀ U' ∈ goodRingEvent L hNf δ_f δ_w Λ Vc,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S_a F Vc U' - c| ≤
        ε)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S F Vc U - c| ≤
      ε + 2 * B * ∑ y ∈ regTwoBlockBuffer4D Nc Λ,
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
          ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w y}.indicator
            fun _ ↦ (1 : ℝ)) Vc U := by
  have hB0 : 0 ≤ B := (abs_nonneg c).trans hc
  have h1 := stepSetCondExpect_near_const_of_inner_on_event G
    L.carrier.continuous_wilsonPlaq a β S_a S hsub hF_m hF_b hc hε
    (measurableSet_goodRingEvent L hNf δ_f δ_w Λ Vc) Vc hclose U
  have h2 := stepSetCondExpect_compl_goodRingEvent_le_sum L hNf a β S δ_f δ_w Λ Vc U
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * B)
  linarith

/-! ## Section 3 (`WSR3`). The first rung inside a wide slice -/

/-- **`WSR3` (`nestedBallAnnulus_wideSlice_mean_near_refPickup`).** THE FIRST RUNG INSIDE A WIDE
    SLICE: for every decidable set `S` of fine links that holds the slice of the nested region
    `Θ` of index `M' + 2`, at a coarse field with small plaquettes on the 1-collar of `Θ` and
    at every fine configuration, the one-rung conditional mean of the centre pickup over `S` is
    within root 930's bound of the reference pickup of `Θ`, plus `2 BΨ` times the sum of the
    conditional weights, over `S`, of the bad cells of the 2-ring of `Θ`. -/
theorem nestedBallAnnulus_wideSlice_mean_near_refPickup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1))
        (K M' : ℕ) (_hKM : K ≤ M')
        {a_ker β r_sf r_plaq r_align BΨ L_G δ_f δ_w δ_max g ε θ₁ τ₁ δ_f' δ_w' T : ℝ}
        {Mg : ℕ}
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (U : Link4D Nf → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {V₁ V₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → V₁ e = V₂ e) →
          Ψ_in V₁ = Ψ_in V₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e))) →
        0 < δ_f → 0 < δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf →
        7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
        5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
        256 * δ_f ≤ δ_w →
        0 < Mg → 4 * (L.repDim : ℝ) ^ 2 < ε * (Mg : ℝ) ^ 2 →
        0 < θ₁ → θ₁ * τ₁ = 1 → 0 ≤ δ_f' → 0 ≤ δ_w' → 0 ≤ T →
        ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g →
        (∀ i, i < K →
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g) →
        (∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2) e → S e) →
        let Θ := nestedBallAnnulusBlockRegion4D z₀ n idx (M' + 2)
        let B₀ := concentricBlockAnnulus4D z₀ 0 (n + 1)
        let W_bg₀ : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D₀ := annulusShellDim4D L hNf z₀ 0 (n + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D₀ 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ n / κ
        let δ_seq : ℕ → ℝ := fun k ↦
          let r_k := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_k (n + 1)
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf)))
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        let p := roughGroupWeight L.repDim g (a_ker * β) β θ₁ τ₁ ε (284 * δ_f' + 4 * δ_w') T
          δ_f δ_w Mg
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ)))
        (∀ y y' : Fin (D₀ (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg₀ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg₀ (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (n + 1) (n + 1) y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D₀ (n + 1)), (y j - y' j) ^ 2)) →
        0 ≤ δ_max →
        (∀ k, k < K → δ_seq k ≤ δ_max) →
        (1 + 2 * Real.exp δ_max) * p ≤ 1 / 2 →
        (∀ pl ∈ regCollarPlaquettes hNf Θ,
          (L.repDim : ℝ) - charPlaq G L.carrier.rep
            (plaquetteHolonomy4D Vc (fineBlock4D hNf pl.1, pl.2)) ≤ T) →
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S Φ Vc U -
            oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Θ Φ Vc| ≤
          (2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p) ^ (K + 1))) +
          2 * BΨ * ∑ y ∈ regTwoBlockBuffer4D Nc Θ,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              ({U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f' δ_w' y}.indicator
                fun _ ↦ (1 : ℝ)) Vc U := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_100, h930⟩ :=
    nestedBallAnnulus_oneRung_twoExteriors_closedForm L
  obtain ⟨r_b, hrb_pos, _, _, hrpk⟩ := nestedBallAnnulus_oneRung_mean_near_refPickup L
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc K M' hKM
    a_ker β r_sf r_plaq r_align BΨ L_G δ_f δ_w δ_max g ε θ₁ τ₁ δ_f' δ_w' T Mg Vc Ψ_in S _ U
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
    hδf hδw hdel hrsf_b hrplaq_b hralign_b hgap hMg hMε hθ₁ hθτ₁ hδf' hδw' hT hg₀ hg hsubS
    Θ B₀ W_bg₀ D₀ κ ℓ_c lam₀ ε₁ δ_seq Φ p hΨ_lip hδ_max hδ_le hθ_half hV
  have hrm_a : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_a :=
    hrm_le.trans (min_le_left _ _)
  have hrm_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_b :=
    hrm_le.trans (min_le_right _ _)
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hε' : (0 : ℝ) ≤ 284 * δ_f' + 4 * δ_w' := by linarith
  have hcanflat : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ → fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf (canonicalFineField hNf Vc) w) ≤
          284 * δ_f' + 4 * δ_w' := fun w _ _ ↦ by
    rw [pairDeficit_canonicalCoarseBg_treeGauge_canonicalFineField L.carrier.rep hNf Vc w]
    exact hε'
  -- the bound of root 930 is nonnegative: read it at the canonical fine field twice
  have hosc_nn : 0 ≤ 2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
      ((1 + 2 * Real.exp δ_max) * p) ^ (K + 1)) := by
    have h := h930 hNf z₀ n h0 hinc K M' hKM Vc Ψ_in (canonicalFineField hNf Vc)
      (canonicalFineField hNf Vc)
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_a hr_cap hcollar_cap
      hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
      hδf hδw hdel hrsf_b hrplaq_b hralign_b hgap hMg hMε hθ₁ hθτ₁ hε' hT hg₀ hg
      hΨ_lip hδ_max hδ_le hθ_half hV hcanflat hcanflat
    rw [sub_self, abs_zero] at h
    exact h
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_b : ∀ U' : Link4D Nf → G, |Φ U'| ≤ BΨ := fun U' ↦ hΨ_bd _
  have hpick_b : |oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Θ Φ Vc| ≤ BΨ :=
    abs_oneRungRefPickup_le G hNf hs_c (a_ker * β) β Θ hΦ_c.measurable hΦ_b Vc
  have hclose : ∀ U' ∈ goodRingEvent L hNf δ_f' δ_w' Θ Vc,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2)) Φ Vc U' -
          oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Θ Φ Vc| ≤
        2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
          ((1 + 2 * Real.exp δ_max) * p) ^ (K + 1)) := fun U' hU' ↦
    hrpk hNf z₀ n h0 hinc K M' hKM Vc Ψ_in U'
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_b hr_cap hcollar_cap
      hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
      hδf hδw hdel hrsf_b hrplaq_b hralign_b hgap hMg hMε hθ₁ hθτ₁ hδf' hδw' hT hg₀ hg
      hΨ_lip hδ_max hδ_le hθ_half hV hU'
  exact wideSet_stepSetCondExpect_near_of_goodRing L hNf (a_ker * β) β
    (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2)) S hsubS hΦ_c.measurable hΦ_b
    hpick_b hosc_nn δ_f' δ_w' Θ Vc hclose U

end

end Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
