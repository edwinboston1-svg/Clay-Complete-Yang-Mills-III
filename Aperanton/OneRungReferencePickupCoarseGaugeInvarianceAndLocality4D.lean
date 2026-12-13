/-
  Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
  The one-rung conditional mean over any set of fine links is covariant under a gauge function;
  the mean over a region at the canonical fine field of the coarse field is a bounded function
  of the coarse field, invariant under a coarse gauge transformation, that reads the coarse
  links at the blocks of the 2-collar of the region; the rung's mean at a good datum is within
  root 930's bound of it.
-/
import Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D

/-!
# The reference pickup of one rung: coarse gauge invariance and locality

WHAT IT BINDS. The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed
coarse field, through the one-rung conditional mean `stepSetCondExpect` over a set of fine
links (root 894), the product Haar measure on the links of the set, the gauge action
`gaugeTransform4D` on both lattices with `coarseGaugeOf`, the canonical fine field of a coarse
field (root 924), and the nested regions and the pickup of root 930.

WHAT THE MODULE PROVES.

* (`RPK0`) `subLinkGauge`, the gauge action on the links of a set; `patchLinks_subLinkGauge`:
  patching commutes with it; `subLinkGaugeHomeomorph`, `measurePreserving_subLinkGauge`: it is a
  homeomorphism that preserves the product Haar measure of the links of the set.
* (`RPK1`) `integral_patchLinks_gaugeTransform` and `stepSetCondExpect_gaugeTransform`, THE
  COVARIANCE OF THE ONE-RUNG MEAN: for a class function `s`, every decidable set `S` of fine
  links, every `F`, every gauge function `g` of the fine lattice,

      E_S[F](coarseGaugeOf g · Vc, g · U) = E_S[F ∘ (g ·)](Vc, U).

* (`RPK2`) `blockLiftGauge`, the lift of a coarse gauge function that is constant on the
  blocks, with `coarseGaugeOf_blockLiftGauge`; `canonicalFineField_gaugeTransform`: the
  canonical fine field of the transformed coarse field is the lifted transform of the
  canonical fine field.
* (`RPK3`) `regionalStepDensity`, the kernels of the active coarse links of a region times the
  Boltzmann factors of the plaquettes based in its 1-collar;
  `blockStepDensity_eq_regional_mul_exterior`: at a fine field that agrees with `U` off the
  blocks of the region, the density of the block step is the regional density times a factor
  that reads `U` and the coarse field only; `stepSetCondExpect_regNonTree_eq_regionalDensity`:
  the one-rung mean over the non-tree links of a region is the ratio of the integrals of the
  regional density; `regionalStepDensity_congr_collar`,
  `stepSetCondExpect_regNonTree_congr_coarse`, `stepSetCondExpect_regNonTree_congr_exterior`:
  the mean reads the coarse field at the active links and the outside at the links based in
  the 2-collar.
* (`RPK4`) `oneRungRefPickup`, the mean over a region at the canonical fine field of the
  coarse field; `abs_oneRungRefPickup_le`; `oneRungRefPickup_gaugeTransform`: it is unchanged
  by a coarse gauge transformation, for `F` invariant under the lifted gauge function;
  `oneRungRefPickup_congr_coarse`: it reads the coarse field at the links based in the
  2-collar of the region, for `F` reading the fine links based there.
* (`RPK5`) `nestedBallAnnulus_oneRung_mean_near_refPickup`, THE RUNG RETURNS THE PICKUP: at a
  coarse field with plaquettes at most `T` on the 1-collar of the region `Θ` of index
  `M' + 2` and a fine configuration with no bad cell at `(δ_f', δ_w')` in the 2-ring outside
  `Θ`, the one-rung mean of the centre pickup over `Θ` is within
  `2 ε₁ + 4 BΨ (4 e^(δ_max) (e^(δ_max) - 1) + θ^(K + 1))` of `oneRungRefPickup` at the coarse
  field, with `ε' = 284 δ_f' + 4 δ_w'` in the number `p` of root 928.

THE DOMAIN OF THE THEOREMS. `RPK0`: every group, every set of links of a 4D lattice; the
measure statement for a compact second countable group with its Haar measure. `RPK1`: the
same, every class function `s`, every pair of lattices `Nf = 2 Nc`, real `a`, `β`. `RPK2`:
every group, every doubled lattice. `RPK3`, `RPK4`: every compact second countable group,
every continuous `s`, every region of blocks; the invariance for class functions. `RPK5`: the
domain of root 930, with `δ_f' ≥ 0`, `δ_w' ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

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

noncomputable section

/-! ## Section 0 (`RPK0`). The gauge action on the links of a set -/

/-- **`RPK0` (`subLinkGauge`).** The gauge transformation by `g`, on the links of a set. -/
def subLinkGauge {G : Type*} [Group G] {N : Fin 4 → ℕ} (S : Link4D N → Prop)
    (g : Site4D N → G) (u : Subtype S → G) : Subtype S → G :=
  fun e ↦ g e.1.1 * u e * (g (shiftSite4D e.1.1 e.1.2))⁻¹

/-- **`RPK0` (`patchLinks_subLinkGauge`).** Patching commutes with the gauge action: the
    transformed links of the set patched onto the transformed configuration are the transform
    of the patch. -/
theorem patchLinks_subLinkGauge {G : Type*} [Group G] {N : Fin 4 → ℕ} (S : Link4D N → Prop)
    [DecidablePred S] (g : Site4D N → G) (u : Subtype S → G) (U : Link4D N → G) :
    patchLinks S (subLinkGauge S g u) (gaugeTransform4D g U) =
      gaugeTransform4D g (patchLinks S u U) := by
  funext e
  by_cases h : S e
  · have h1 : patchLinks S (subLinkGauge S g u) (gaugeTransform4D g U) e =
        subLinkGauge S g u ⟨e, h⟩ := patchLinks_of_pos S _ _ h
    have h2 : patchLinks S u U e = u ⟨e, h⟩ := patchLinks_of_pos S u U h
    rw [h1]
    change g e.1 * u ⟨e, h⟩ * (g (shiftSite4D e.1 e.2))⁻¹ =
      g e.1 * patchLinks S u U e * (g (shiftSite4D e.1 e.2))⁻¹
    rw [h2]
  · have h1 : patchLinks S (subLinkGauge S g u) (gaugeTransform4D g U) e =
        gaugeTransform4D g U e := patchLinks_of_neg S _ _ h
    have h2 : patchLinks S u U e = U e := patchLinks_of_neg S u U h
    rw [h1]
    change g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹ =
      g e.1 * patchLinks S u U e * (g (shiftSite4D e.1 e.2))⁻¹
    rw [h2]

/-- **`RPK0` (`subLinkGaugeHomeomorph`).** The gauge action on the links of a set is a
    homeomorphism; its inverse is the action of the inverse gauge function. -/
def subLinkGaugeHomeomorph (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (S : Link4D N → Prop) (g : Site4D N → G) :
    (Subtype S → G) ≃ₜ (Subtype S → G) where
  toFun := subLinkGauge S g
  invFun := subLinkGauge S g⁻¹
  left_inv u := by
    funext e
    simp only [subLinkGauge, Pi.inv_apply]
    group
  right_inv u := by
    funext e
    simp only [subLinkGauge, Pi.inv_apply]
    group
  continuous_toFun := continuous_pi fun e ↦
    (continuous_const.mul (continuous_apply e)).mul continuous_const
  continuous_invFun := continuous_pi fun e ↦
    (continuous_const.mul (continuous_apply e)).mul continuous_const

/-- **`RPK0` (`measurePreserving_subLinkGauge`).** The gauge action on the links of a set
    preserves their product Haar measure. -/
theorem measurePreserving_subLinkGauge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Link4D N → Prop) [DecidablePred S]
    (g : Site4D N → G) :
    MeasurePreserving (subLinkGauge S g)
      (Measure.pi (fun _ : Subtype S ↦ probHaar G))
      (Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
  have hmeas : Measurable (subLinkGauge S g : (Subtype S → G) → (Subtype S → G)) :=
    (subLinkGaugeHomeomorph G S g).continuous.measurable
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (subLinkGauge S g) ⁻¹' (Set.univ.pi t) =
      Set.univ.pi (fun e : Subtype S ↦
        (fun v : G ↦ g e.1.1 * v * (g (shiftSite4D e.1.1 e.1.2))⁻¹) ⁻¹' (t e)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact Iff.rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact (measurePreserving_bilateral_mul G (g e.1.1)
    (g (shiftSite4D e.1.1 e.1.2))⁻¹).measure_preimage (ht e).nullMeasurableSet

/-! ## Section 1 (`RPK1`). The covariance of the one-rung conditional mean -/

/-- **`RPK1` (`integral_patchLinks_gaugeTransform`).** The integral over the links of a set of
    a function of the patch onto a transformed configuration is the integral of the function
    of the transformed patch. -/
theorem integral_patchLinks_gaugeTransform (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Link4D N → Prop) [DecidablePred S]
    (g : Site4D N → G) (U : Link4D N → G) (H : (Link4D N → G) → ℝ) :
    ∫ u : Subtype S → G, H (patchLinks S u (gaugeTransform4D g U))
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) =
      ∫ u : Subtype S → G, H (gaugeTransform4D g (patchLinks S u U))
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
  let me := (subLinkGaugeHomeomorph G S g).toMeasurableEquiv
  have hmp : MeasurePreserving me (Measure.pi (fun _ : Subtype S ↦ probHaar G))
      (Measure.pi (fun _ : Subtype S ↦ probHaar G)) := measurePreserving_subLinkGauge G S g
  have h1 : ∫ y : Subtype S → G, H (patchLinks S y (gaugeTransform4D g U))
        ∂(Measure.map me (Measure.pi (fun _ : Subtype S ↦ probHaar G))) =
      ∫ x : Subtype S → G, H (patchLinks S (me x) (gaugeTransform4D g U))
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
    me.measurableEmbedding.integral_map _
  rw [hmp.map_eq] at h1
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_))
  change H (patchLinks S (subLinkGauge S g u) (gaugeTransform4D g U)) =
    H (gaugeTransform4D g (patchLinks S u U))
  rw [patchLinks_subLinkGauge]

/-- **`RPK1` (`stepSetCondExpect_gaugeTransform`).** THE COVARIANCE OF THE ONE-RUNG MEAN: for a
    class function `s`, every set of fine links and every gauge function `g` of the fine
    lattice, the one-rung conditional mean of `F` at the transformed coarse field and the
    transformed fine configuration is the mean of `F ∘ (g ·)` at the two fields. -/
theorem stepSetCondExpect_gaugeTransform (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (F : (Link4D Nf → G) → ℝ)
    (g : Site4D Nf → G) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F
        (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) Vc) (gaugeTransform4D g U) =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ F (gaugeTransform4D g U')) Vc U := by
  unfold stepSetCondExpect
  congr 1
  · refine (integral_patchLinks_gaugeTransform G S g U
      (fun W ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a W
          (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) Vc) *
        wilsonBoltzmann4D s β W * F W)).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_))
    change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (gaugeTransform4D g (patchLinks S u U))
          (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) Vc) *
        wilsonBoltzmann4D s β (gaugeTransform4D g (patchLinks S u U)) *
        F (gaugeTransform4D g (patchLinks S u U)) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U) * F (gaugeTransform4D g (patchLinks S u U))
    rw [stapledBlockKer_gauge_covariant G hNf hs hs_conj a g (patchLinks S u U) Vc,
      wilsonBoltzmann4D_gauge_invariant s hs_conj β g (patchLinks S u U)]
  · refine (integral_patchLinks_gaugeTransform G S g U
      (fun W ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a W
          (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) Vc) *
        wilsonBoltzmann4D s β W)).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_))
    change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (gaugeTransform4D g (patchLinks S u U))
          (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) Vc) *
        wilsonBoltzmann4D s β (gaugeTransform4D g (patchLinks S u U)) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U)
    rw [stapledBlockKer_gauge_covariant G hNf hs hs_conj a g (patchLinks S u U) Vc,
      wilsonBoltzmann4D_gauge_invariant s hs_conj β g (patchLinks S u U)]

/-! ## Section 2 (`RPK2`). The lift of a coarse gauge function and the canonical fine field -/

/-- **`RPK2` (`blockLiftGauge`).** The lift of a coarse gauge function to the fine lattice,
    constant on each block. -/
def blockLiftGauge {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G) : Site4D Nf → G :=
  fun y ↦ g_c (fineBlock4D hNf y)

/-- **`RPK2` (`coarseGaugeOf_blockLiftGauge`).** The coarse gauge function of the lift is the
    coarse gauge function. -/
theorem coarseGaugeOf_blockLiftGauge {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G) :
    coarseGaugeOf (Nc := Nc) (blockLiftGauge hNf g_c) = g_c := by
  funext x
  change g_c (fineBlock4D hNf (dblSite4D (Nf := Nf) x)) = g_c x
  rw [← blockSite4D_zeroParity (Nf := Nf) x, fineBlock4D_blockSite4D hNf x]

private lemma shiftSite4D_blockSite4D_false_rpk {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma shift2_dblSite4D_rpk
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

private lemma shiftSite4D_blockSite4D_true_rpk {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ρ : Fin 4} (hξ : ξ ρ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ρ =
      blockSite4D (Nf := Nf) (shiftSite4D z ρ) (Function.update ξ ρ false) := by
  have h1 := shiftSite4D_blockSite4D_false_rpk (Nf := Nf) z
    (ξ := Function.update ξ ρ false) (ν := ρ) (Function.update_self ρ false ξ)
  have hupd : Function.update (Function.update ξ ρ false) ρ true = ξ := by
    funext α
    by_cases hα : α = ρ
    · subst hα; simp [hξ]
    · simp [hα]
  rw [hupd] at h1
  rw [← h1]
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add,
    shift2_dblSite4D_rpk hNf z ρ]

private lemma fineBlock4D_shift_eq_of_mem_treeLinkFinset_rpk {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {e : Link4D Nf}
    (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    fineBlock4D hNf (shiftSite4D e.1 e.2) = fineBlock4D hNf e.1 := by
  unfold treeLinkFinset at he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
  unfold intraBlockTreeLink
  dsimp only
  have hshift : shiftSite4D (blockSite4D (Nf := Nf) t.coarse (treeParentParity t.parity.1))
      (lastTrueAxis t.parity.1) = blockSite4D (Nf := Nf) t.coarse t.parity.1 := by
    funext ν
    by_cases hν : ν = lastTrueAxis t.parity.1
    · subst hν
      have hp : treeParentParity t.parity.1 (lastTrueAxis t.parity.1) = false := by
        simp [treeParentParity]
      have hη : t.parity.1 (lastTrueAxis t.parity.1) = true := by
        rcases t.parity with ⟨η, hne⟩
        dsimp only
        by_cases h3 : η 3 = true
        · simp [lastTrueAxis, h3]
        · by_cases h2 : η 2 = true
          · simp [lastTrueAxis, h3, h2]
          · by_cases h1 : η 1 = true
            · simp [lastTrueAxis, h3, h2, h1]
            · by_cases h0 : η 0 = true
              · simp [lastTrueAxis, h3, h2, h1, h0]
              · exfalso
                apply hne
                funext i
                fin_cases i
                · exact Bool.eq_false_iff.mpr h0
                · exact Bool.eq_false_iff.mpr h1
                · exact Bool.eq_false_iff.mpr h2
                · exact Bool.eq_false_iff.mpr h3
      simp [shiftSite4D, blockSite4D, fineOffset, hp, hη, boolStep]
    · have hp : treeParentParity t.parity.1 ν = t.parity.1 ν := by
        simp [treeParentParity, hν]
      simp [shiftSite4D, hν, blockSite4D, fineOffset, hp]
  rw [hshift, fineBlock4D_blockSite4D hNf, fineBlock4D_blockSite4D hNf]

private lemma fineBlock4D_shift_of_parity_false_rpk {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) {μ : Fin 4}
    (h : ((blockSiteEquiv hNf).symm y).2 μ = false) :
    fineBlock4D hNf (shiftSite4D y μ) = fineBlock4D hNf y := by
  have hy : y = blockSite4D (Nf := Nf) (fineBlock4D hNf y) ((blockSiteEquiv hNf).symm y).2 :=
    ((blockSiteEquiv hNf).apply_symm_apply y).symm
  have hs : shiftSite4D y μ = blockSite4D (Nf := Nf) (fineBlock4D hNf y)
      (Function.update ((blockSiteEquiv hNf).symm y).2 μ true) := by
    have h1 := shiftSite4D_blockSite4D_false_rpk (Nf := Nf) (fineBlock4D hNf y) h
    rw [← hy] at h1
    exact h1
  rw [hs, fineBlock4D_blockSite4D hNf]

private lemma fineBlock4D_shift_of_parity_true_rpk {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) {μ : Fin 4}
    (h : ((blockSiteEquiv hNf).symm y).2 μ = true) :
    fineBlock4D hNf (shiftSite4D y μ) = shiftSite4D (fineBlock4D hNf y) μ := by
  have hy : y = blockSite4D (Nf := Nf) (fineBlock4D hNf y) ((blockSiteEquiv hNf).symm y).2 :=
    ((blockSiteEquiv hNf).apply_symm_apply y).symm
  have hs : shiftSite4D y μ = blockSite4D (Nf := Nf) (shiftSite4D (fineBlock4D hNf y) μ)
      (Function.update ((blockSiteEquiv hNf).symm y).2 μ false) := by
    have h1 := shiftSite4D_blockSite4D_true_rpk hNf (fineBlock4D hNf y) h
    rw [← hy] at h1
    exact h1
  rw [hs, fineBlock4D_blockSite4D hNf]

/-- **`RPK2` (`canonicalFineField_gaugeTransform`).** The canonical fine field of the
    transformed coarse field is the lifted transform of the canonical fine field of the coarse
    field. -/
theorem canonicalFineField_gaugeTransform {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    canonicalFineField hNf (gaugeTransform4D g_c V) =
      gaugeTransform4D (blockLiftGauge hNf g_c) (canonicalFineField hNf V) := by
  funext e
  change canonicalFineField hNf (gaugeTransform4D g_c V) e =
    g_c (fineBlock4D hNf e.1) * canonicalFineField hNf V e *
      (g_c (fineBlock4D hNf (shiftSite4D e.1 e.2)))⁻¹
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : canonicalFineField hNf (gaugeTransform4D g_c V) e =
        canonicalCoarseBg hNf (gaugeTransform4D g_c V) ⟨e, he⟩ :=
      extendTreeOne_nonTree (canonicalCoarseBg hNf (gaugeTransform4D g_c V)) ⟨e, he⟩
    have h2 : canonicalFineField hNf V e = canonicalCoarseBg hNf V ⟨e, he⟩ :=
      extendTreeOne_nonTree (canonicalCoarseBg hNf V) ⟨e, he⟩
    have hbg : ∀ V' : Link4D Nc → G, canonicalCoarseBg hNf V' ⟨e, he⟩ =
        bif ((blockSiteEquiv hNf).symm e.1).2 e.2 then V' (fineBlock4D hNf e.1, e.2)
        else 1 := fun _ ↦ rfl
    rw [h1, h2, hbg, hbg]
    cases hξ : ((blockSiteEquiv hNf).symm e.1).2 e.2
    · simp only [Bool.cond_false]
      rw [fineBlock4D_shift_of_parity_false_rpk hNf e.1 hξ, mul_one, mul_inv_cancel]
    · simp only [Bool.cond_true]
      rw [fineBlock4D_shift_of_parity_true_rpk hNf e.1 hξ]
      rfl
  · have he' : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := Decidable.of_not_not he
    have h1 : canonicalFineField hNf (gaugeTransform4D g_c V) e = 1 :=
      extendTreeOne_tree (canonicalCoarseBg hNf (gaugeTransform4D g_c V)) he
    have h2 : canonicalFineField hNf V e = 1 :=
      extendTreeOne_tree (canonicalCoarseBg hNf V) he
    rw [h1, h2, fineBlock4D_shift_eq_of_mem_treeLinkFinset_rpk hNf he', mul_one,
      mul_inv_cancel]

/-! ## Section 3 (`RPK3`). The regional density and the locality of the one-rung mean -/

/-- **`RPK3` (`regionalStepDensity`).** The part of the density of the block step that reads
    the links based in the blocks of a region: the kernels of the active coarse links times the
    Boltzmann factors of the plaquettes based in the 1-collar. -/
def regionalStepDensity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (W : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W ℓ (Vc ℓ)) *
    Real.exp (β * ∑ p ∈ regCollarPlaquettes hNf Λ, s (plaquetteHolonomy4D W p))

/-- **`RPK3` (`blockStepDensity_eq_regional_mul_exterior`).** At a fine field `W` that agrees
    with `U` on the links based outside the blocks of a region, the density of the block step
    is the regional density at `W` times the kernels of the other coarse links and the
    Boltzmann factors of the other plaquettes at `U`. -/
theorem blockStepDensity_eq_regional_mul_exterior (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {W U : Link4D Nf → G}
    (hW : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∉ Λ → W e = U e) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a W Vc * wilsonBoltzmann4D s β W =
      regionalStepDensity G hNf s a β Λ Vc W *
        ((∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, stapledLinkKer G s a U ℓ (Vc ℓ)) *
          Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ,
            s (plaquetteHolonomy4D U p))) := by
  have hker : stapledBlockKer G (Nf := Nf) (Nc := Nc) s a W Vc =
      (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G s a W ℓ (Vc ℓ)) *
        ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, stapledLinkKer G s a U ℓ (Vc ℓ) := by
    unfold stapledBlockKer
    rw [← Finset.prod_mul_prod_compl (regActiveCoarseLinks Nc Λ)]
    congr 1
    exact Finset.prod_congr rfl fun ℓ hℓ ↦
      stapledLinkKer_congr_off_region G hNf s a Λ hW (Finset.mem_compl.mp hℓ) (Vc ℓ)
  have hsum : ∑ p : Plaquette4D Nf, s (plaquetteHolonomy4D W p) =
      ∑ p ∈ regCollarPlaquettes hNf Λ, s (plaquetteHolonomy4D W p) +
        ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ, s (plaquetteHolonomy4D U p) := by
    rw [← Finset.sum_add_sum_compl (regCollarPlaquettes hNf Λ)]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [plaquetteHolonomy4D_congr_off_region hNf Λ hW
      (fun h ↦ Finset.mem_compl.mp hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))]
  have hboltz : wilsonBoltzmann4D s β W =
      Real.exp (β * ∑ p ∈ regCollarPlaquettes hNf Λ, s (plaquetteHolonomy4D W p)) *
        Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ, s (plaquetteHolonomy4D U p)) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [hsum, mul_add, Real.exp_add]
  rw [hker, hboltz]
  unfold regionalStepDensity
  ring

/-- **`RPK3` (`stepSetCondExpect_regNonTree_eq_regionalDensity`).** The one-rung conditional
    mean over the non-tree links of a region is the ratio of the integrals of the regional
    density: the kernels of the coarse links that are not active and the Boltzmann factors of
    the plaquettes based outside the 1-collar cancel. -/
theorem stepSetCondExpect_regNonTree_eq_regionalDensity (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G)
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc U =
      (∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
          regionalStepDensity G hNf s a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) u U) *
            F (patchLinks (regNonTreeLinkSet hNf Λ) u U)
          ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G))) /
        (∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
          regionalStepDensity G hNf s a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) u U)
          ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G))) := by
  have hoff : ∀ (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∉ Λ → patchLinks (regNonTreeLinkSet hNf Λ) u U e = U e :=
    fun u e he ↦ patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u U (fun hS ↦ he hS.2)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C =
      (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, stapledLinkKer G s a U ℓ (Vc ℓ)) *
        Real.exp (β * ∑ p ∈ (regCollarPlaquettes hNf Λ)ᶜ, s (plaquetteHolonomy4D U p)) :=
    ⟨_, rfl⟩
  have hC_pos : 0 < C := by
    rw [hC]
    exact mul_pos (Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a U ℓ (Vc ℓ))
      (Real.exp_pos _)
  have hdens : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (patchLinks (regNonTreeLinkSet hNf Λ) u U) Vc *
          wilsonBoltzmann4D s β (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
        C * regionalStepDensity G hNf s a β Λ Vc
          (patchLinks (regNonTreeLinkSet hNf Λ) u U) := fun u ↦ by
    rw [blockStepDensity_eq_regional_mul_exterior G hNf s a β Λ Vc (hoff u), hC]
    ring
  have hnum : ∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (patchLinks (regNonTreeLinkSet hNf Λ) u U) Vc *
          wilsonBoltzmann4D s β (patchLinks (regNonTreeLinkSet hNf Λ) u U) *
          F (patchLinks (regNonTreeLinkSet hNf Λ) u U)
        ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G)) =
      C * ∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
        regionalStepDensity G hNf s a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) u U) *
          F (patchLinks (regNonTreeLinkSet hNf Λ) u U)
        ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hdens u, mul_assoc]
  have hden : ∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (patchLinks (regNonTreeLinkSet hNf Λ) u U) Vc *
          wilsonBoltzmann4D s β (patchLinks (regNonTreeLinkSet hNf Λ) u U)
        ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G)) =
      C * ∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
        regionalStepDensity G hNf s a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) u U)
        ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ hdens u)
  unfold stepSetCondExpect
  rw [hnum, hden, mul_div_mul_left _ _ hC_pos.ne']

/-- **`RPK3` (`regionalStepDensity_congr_collar`).** The regional density reads the fine field
    at the links based in the blocks of the 2-collar. -/
theorem regionalStepDensity_congr_collar (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {W W' : Link4D Nf → G}
    (hW : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → W e = W' e) :
    regionalStepDensity G hNf s a β Λ Vc W = regionalStepDensity G hNf s a β Λ Vc W' := by
  unfold regionalStepDensity
  have hk : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledLinkKer G s a W ℓ (Vc ℓ) = stapledLinkKer G s a W' ℓ (Vc ℓ) := fun ℓ hℓ ↦ by
    obtain ⟨h1, h2⟩ := regActive_endpoints_mem_collar Λ hℓ
    refine (stapledLinkKer_congr_pair G hNf s a ℓ (fun e he ↦ hW e ?_) (Vc ℓ)).2.2
    rcases he with h | h
    · rw [h]
      exact regCollarBlocks_mono Λ (by omega) h1
    · rw [h]
      exact regCollarBlocks_mono Λ (by omega) h2
  have hp : ∀ p ∈ regCollarPlaquettes hNf Λ,
      s (plaquetteHolonomy4D W p) = s (plaquetteHolonomy4D W' p) := fun p hp ↦ by
    have hb : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ := (Finset.mem_filter.mp hp).2
    have h0 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 2 Λ :=
      regCollarBlocks_mono Λ (by omega) hb
    have hsh : ∀ α : Fin 4,
        fineBlock4D hNf (shiftSite4D p.1 α) ∈ regCollarBlocks Nc 2 Λ := fun α ↦
      fineBlock4D_shift_mem_regCollarBlocks hNf Λ (by omega) hb α
    rw [plaquetteHolonomy4D_congr_links p (hW (p.1, p.2.1.1) h0)
      (hW (shiftSite4D p.1 p.2.1.1, p.2.1.2) (hsh _))
      (hW (shiftSite4D p.1 p.2.1.2, p.2.1.1) (hsh _)) (hW (p.1, p.2.1.2) h0)]
  rw [Finset.prod_congr rfl hk, Finset.sum_congr rfl hp]

/-- **`RPK3` (`stepSetCondExpect_regNonTree_congr_coarse`).** The one-rung conditional mean over
    the non-tree links of a region reads the coarse field at the active coarse links of the
    region only. -/
theorem stepSetCondExpect_regNonTree_congr_coarse (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (F : (Link4D Nf → G) → ℝ) {Vc Vc' : Link4D Nc → G}
    (hV : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ, Vc ℓ = Vc' ℓ) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc' U := by
  have hreg : ∀ W : Link4D Nf → G,
      regionalStepDensity G hNf s a β Λ Vc W = regionalStepDensity G hNf s a β Λ Vc' W :=
    fun W ↦ by
      unfold regionalStepDensity
      congr 1
      exact Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [hV ℓ hℓ]
  rw [stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc U,
    stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc' U]
  simp only [hreg]

/-- **`RPK3` (`stepSetCondExpect_regNonTree_congr_exterior`).** The one-rung conditional mean
    over the non-tree links of a region reads the fine configuration outside at the links based
    in the blocks of the 2-collar only, for a function `F` whose values at the patches agree. -/
theorem stepSetCondExpect_regNonTree_congr_exterior (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G)
    {U U' : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → U e = U' e)
    (hF : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      F (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
        F (patchLinks (regNonTreeLinkSet hNf Λ) u U')) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc U' := by
  have hP : ∀ (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      patchLinks (regNonTreeLinkSet hNf Λ) u U e =
        patchLinks (regNonTreeLinkSet hNf Λ) u U' e := fun u e he ↦ by
    by_cases hS : regNonTreeLinkSet hNf Λ e
    · rw [patchLinks_of_pos (regNonTreeLinkSet hNf Λ) u U hS,
        patchLinks_of_pos (regNonTreeLinkSet hNf Λ) u U' hS]
    · rw [patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u U hS,
        patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u U' hS]
      exact hU e he
  have hreg : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      regionalStepDensity G hNf s a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
        regionalStepDensity G hNf s a β Λ Vc (patchLinks (regNonTreeLinkSet hNf Λ) u U') :=
    fun u ↦ regionalStepDensity_congr_collar G hNf s a β Λ Vc (hP u)
  rw [stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc U,
    stepSetCondExpect_regNonTree_eq_regionalDensity G hNf hs a β Λ F Vc U']
  simp only [hreg, hF]

/-! ## Section 4 (`RPK4`). The reference pickup of a region -/

/-- **`RPK4` (`oneRungRefPickup`).** The reference pickup of a region: the one-rung conditional
    mean of `F` over the non-tree links of the region at the canonical fine field of the coarse
    field. -/
def oneRungRefPickup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) : ℝ :=
  stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc
    (canonicalFineField hNf Vc)

/-- **`RPK4` (`abs_oneRungRefPickup_le`).** The reference pickup of a measurable function
    bounded by `B` is bounded by `B`. -/
theorem abs_oneRungRefPickup_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {B : ℝ}
    (hb : ∀ U, |F U| ≤ B) (Vc : Link4D Nc → G) :
    |oneRungRefPickup G hNf s a β Λ F Vc| ≤ B :=
  abs_stepSetCondExpect_le G hs a β (regNonTreeLinkSet hNf Λ) hF hb Vc
    (canonicalFineField hNf Vc)

/-- **`RPK4` (`oneRungRefPickup_gaugeTransform`).** THE REFERENCE PICKUP IS UNCHANGED BY A
    COARSE GAUGE TRANSFORMATION, for a class function `s` and a function `F` that is invariant
    under the lifted gauge function. -/
theorem oneRungRefPickup_gaugeTransform (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) {F : (Link4D Nf → G) → ℝ} (g_c : Site4D Nc → G)
    (hF : ∀ U : Link4D Nf → G, F (gaugeTransform4D (blockLiftGauge hNf g_c) U) = F U)
    (Vc : Link4D Nc → G) :
    oneRungRefPickup G hNf s a β Λ F (gaugeTransform4D g_c Vc) =
      oneRungRefPickup G hNf s a β Λ F Vc := by
  unfold oneRungRefPickup
  have h := stepSetCondExpect_gaugeTransform G hNf hs hs_conj a β (regNonTreeLinkSet hNf Λ) F
    (blockLiftGauge hNf g_c) Vc (canonicalFineField hNf Vc)
  rw [coarseGaugeOf_blockLiftGauge hNf g_c, ← canonicalFineField_gaugeTransform hNf g_c Vc]
    at h
  rw [h]
  have hFe : (fun U' : Link4D Nf → G ↦ F (gaugeTransform4D (blockLiftGauge hNf g_c) U')) =
      F := funext hF
  rw [hFe]

/-- **`RPK4` (`oneRungRefPickup_congr_coarse`).** THE REFERENCE PICKUP READS THE COARSE FIELD AT
    THE LINKS BASED IN THE 2-COLLAR OF THE REGION, for a function `F` that reads the fine links
    based in the blocks of the 2-collar. -/
theorem oneRungRefPickup_congr_coarse (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) {F : (Link4D Nf → G) → ℝ}
    (hF_loc : ∀ W W' : Link4D Nf → G,
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → W e = W' e) →
      F W = F W')
    {Vc Vc' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 2 Λ → Vc ℓ = Vc' ℓ) :
    oneRungRefPickup G hNf s a β Λ F Vc = oneRungRefPickup G hNf s a β Λ F Vc' := by
  unfold oneRungRefPickup
  have hcan : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      canonicalFineField hNf Vc e = canonicalFineField hNf Vc' e := fun e he ↦ by
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have h1 : canonicalFineField hNf Vc e = canonicalCoarseBg hNf Vc ⟨e, hnt⟩ :=
        extendTreeOne_nonTree (canonicalCoarseBg hNf Vc) ⟨e, hnt⟩
      have h2 : canonicalFineField hNf Vc' e = canonicalCoarseBg hNf Vc' ⟨e, hnt⟩ :=
        extendTreeOne_nonTree (canonicalCoarseBg hNf Vc') ⟨e, hnt⟩
      have hbg : ∀ V' : Link4D Nc → G, canonicalCoarseBg hNf V' ⟨e, hnt⟩ =
          bif ((blockSiteEquiv hNf).symm e.1).2 e.2 then V' (fineBlock4D hNf e.1, e.2)
          else 1 := fun _ ↦ rfl
      rw [h1, h2, hbg, hbg, hV (fineBlock4D hNf e.1, e.2) he]
    · have h1 : canonicalFineField hNf Vc e = 1 :=
        extendTreeOne_tree (canonicalCoarseBg hNf Vc) hnt
      have h2 : canonicalFineField hNf Vc' e = 1 :=
        extendTreeOne_tree (canonicalCoarseBg hNf Vc') hnt
      rw [h1, h2]
  have hP : ∀ (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (e : Link4D Nf),
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ →
      patchLinks (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc) e =
        patchLinks (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc') e :=
    fun u e he ↦ by
      by_cases hS : regNonTreeLinkSet hNf Λ e
      · rw [patchLinks_of_pos (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc) hS,
          patchLinks_of_pos (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc') hS]
      · rw [patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc) hS,
          patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u (canonicalFineField hNf Vc') hS]
        exact hcan e he
  have hstep1 := stepSetCondExpect_regNonTree_congr_coarse G hNf hs a β Λ F
    (Vc := Vc) (Vc' := Vc')
    (fun ℓ hℓ ↦ hV ℓ (regCollarBlocks_mono Λ (by omega)
      (regActive_endpoints_mem_collar Λ hℓ).1)) (canonicalFineField hNf Vc)
  have hstep2 := stepSetCondExpect_regNonTree_congr_exterior G hNf hs a β Λ F Vc'
    (U := canonicalFineField hNf Vc) (U' := canonicalFineField hNf Vc') hcan
    (fun u ↦ hF_loc _ _ (hP u))
  exact hstep1.trans hstep2

/-! ## Section 5 (`RPK5`). The rung returns the pickup -/

/-- **`RPK5` (`nestedBallAnnulus_oneRung_mean_near_refPickup`).** THE RUNG RETURNS THE PICKUP:
    at a coarse field with small plaquettes on the 1-collar of the region `Θ` of index
    `M' + 2` and a fine configuration with no bad cell at `(δ_f', δ_w')` in the 2-ring outside
    `Θ`, the one-rung conditional mean of the centre pickup over `Θ` is within
    `2 ε₁ + 4 BΨ (4 e^(δ_max) (e^(δ_max) - 1) + θ^(K + 1))` of the reference pickup of `Θ` at
    the coarse field. -/
theorem nestedBallAnnulus_oneRung_mean_near_refPickup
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
        (∀ y ∈ regCollarBlocks Nc 2 Θ, y ∉ Θ →
          (Vc, U) ∉ cellBadStepEvent L hNf δ_f' δ_w' y) →
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2)) Φ Vc U -
            oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Θ Φ Vc| ≤
          2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p) ^ (K + 1)) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_100, h930⟩ :=
    nestedBallAnnulus_oneRung_twoExteriors_closedForm L
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hinc K M' hKM
    a_ker β r_sf r_plaq r_align BΨ L_G δ_f δ_w δ_max g ε θ₁ τ₁ δ_f' δ_w' T Mg Vc Ψ_in U
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
    hδf hδw hdel hrsf_b hrplaq_b hralign_b hgap hMg hMε hθ₁ hθτ₁ hδf' hδw' hT hg₀ hg
    Θ B₀ W_bg₀ D₀ κ ℓ_c lam₀ ε₁ δ_seq Φ p hΨ_lip hδ_max hδ_le hθ_half hV hgood
  have hε' : (0 : ℝ) ≤ 284 * δ_f' + 4 * δ_w' := by linarith
  have hflat₁ : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ → fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ 284 * δ_f' + 4 * δ_w' :=
    fun w hc hΘ ↦ flatCollar_of_goodCells L hNf hδf' hδw' Θ Vc U hgood w hc hΘ
  have hflat₂ : ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ → fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf (canonicalFineField hNf Vc) w) ≤
          284 * δ_f' + 4 * δ_w' := fun w _ _ ↦ by
    rw [pairDeficit_canonicalCoarseBg_treeGauge_canonicalFineField L.carrier.rep hNf Vc w]
    exact hε'
  have hmain := h930 hNf z₀ n h0 hinc K M' hKM Vc Ψ_in U (canonicalFineField hNf Vc)
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv
    hδf hδw hdel hrsf_b hrplaq_b hralign_b hgap hMg hMε hθ₁ hθτ₁ hε' hT hg₀ hg
    hΨ_lip hδ_max hδ_le hθ_half hV hflat₁ hflat₂
  have hpick : oneRungRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β Θ Φ Vc =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2)) Φ Vc
        (canonicalFineField hNf Vc) :=
    stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β
      (regNonTreeLinkSet hNf Θ) (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (M' + 2))
      (fun _ ↦ Iff.rfl) Φ Vc (canonicalFineField hNf Vc)
  rw [hpick]
  exact hmain

end

end Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
