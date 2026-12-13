/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
import Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

/-!
# Fat-Centre Inner-Shell Coalescing with Zero Loss in Convexity or Cross-Coupling,
# Lattice Fat-Ball Response and Exponential Moments, and Closed-Form Rough-Tail Contraction

## What this file proves

* **Section 1 (FCCR1): Coalescing the Innermost r_core + 1 Flat Layers with Zero Loss in
  Modulus or Cross-Coupling**
  (`coreBlockDim`, `coalesceFatDim`, `coalesceFatEquiv`, `coreTopProj`, `coreBottomProj`,
  `coreInternalSum`, `coalesceFatInnerPot`, `coalesceFatCoupling`,
  `coalesceFat_density_and_convex_preserve`,
  `flatLayered_fatCore_twoOuter_lipschitz_mean_sub_le`,
  `fatCore_outerShellCondMean_lipschitz_and_sq_mgf`).
  Merges the innermost r_core + 1 layers of a flat layered box of N + 2 + r_core shells into a
  single fat head of dimension `coreBlockDim` while leaving the N + 1 outer cushion shells
  untouched, proves exact pullback of the layered density and box means under `coalesceFatEquiv`
  with zero loss in the joint midpoint-convexity modulus kappa or cross-Lipschitz constant ell,
  and lifts Root 909's two-exterior response and Root 916's outer-shell conditional-mean slope
  and exponential moments to arbitrary fat-core pickups.
* **Section 2 (FCCR2): Lattice Fat-Centre Response, Outer-Shell Exponential Moments, and
  Centred One-Rung Mean**
  (`embedFatCoreVec`, `concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le`,
  `concentricFatBall_outerShellCondMean_mgf_and_betaFree_slope`,
  `concentricFatBall_stepSetCondExpect_centred_le`).
  Embeds fat-core chart coordinates on the concentric core ball of radius r_core into the fat
  concentric ball of radius n + 1 + r_core, lifts Root 916's two-coarse-field / two-exterior
  response and outer-shell exponential moments to arbitrary core radius r_core with a beta-free
  slope ceiling, and lifts Root 910's centred one-rung conditional mean bound to continuous
  intra-block-gauge-invariant pickups localized on the entire core ball of radius r_core.
* **Section 3 (FCCR3): Disjoint-Slice Backward Product and Closed-Form Elimination of Rough
  Tails**
  (`stepSetCondExpect_pull_out_off_set`, `disjointSlices_stepSetCondExpect_prod_le`,
  `roughRangeProd`, `closedForm_roughTail_on_class`,
  `closedForm_nonnegRough_contraction_on_class`,
  `closedForm_signed_centred_contraction_on_class`).
  Proves that functions constant on a fine-link slice pull out of its one-rung conditional mean,
  derives the p_rough ^ m backward product bound across pairwise-disjoint slices, and solves the
  backward triangular rough-tail recursion in closed form on any class conditional-expectation
  tower under (1 + 2 * exp(delta_max)) * p_rough <= 1 / 2 with zero auxiliary tail or
  half-weight premises.

## Domain of the theorems

Section 1 holds for all continuous layered densities on boxes [a, b]^D (a < b, kappa > 0).
Section 2 holds for every compact connected simple Lie group (G, L) on doubled 4D tori
Nf = 2 * Nc at arbitrary core radius r_core : Nat and cushion shell count n : Nat. Section 3's
slice factorization holds for every compact topological group G, and its closed-form tower
contraction holds on every class conditional-expectation tower.
GRADE AT ENTRY (2026-12-08, the desk; root 922).

WHAT IT BINDS. Box densities of a chain of layers (flatLayeredDensity, boxProbExpect,
chainSlopeConst); on the lattice the chart density of a ball of blocks with the annulus
potentials of root 886 and root 897's collar conditions; the one-rung objects
stepSetIntegral and stepSetCondExpect at a fixed coarse field (roots 894, 902, 914); root
912's class tower of conditional means.

WHAT IT PROVES.
(1) FCCR1 (coreBlockDim, coalesceFatDim, coalesceFatEquiv, coreTopProj, coreBottomProj,
    coreInternalSum, coalesceFatInnerPot, coalesceFatCoupling,
    coalesceFat_density_and_convex_preserve,
    flatLayered_fatCore_twoOuter_lipschitz_mean_sub_le,
    fatCore_outerShellCondMean_lipschitz_and_sq_mgf). The innermost r_core + 1 layers of a
    flat layered box of N + 2 + r_core layers are merged into one head layer; the layered
    density and the box means are carried through the reindexing, with the same modulus of
    joint midpoint convexity kappa and the same cross-Lipschitz constant l; root 909's
    response at two exteriors and root 916's outer-shell conditional mean (slope and the two
    exponential moments) hold for a pickup of the merged head.
(2) FCCR2 (embedFatCoreVec, concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le,
    concentricFatBall_outerShellCondMean_mgf_and_betaFree_slope,
    concentricFatBall_stepSetCondExpect_centred_le). On the lattice ball of radius
    n + 1 + r_core: for a continuous pickup, invariant under the gauge turns inside the
    blocks, that reads the links based in the CORE BALL of radius r_core and is
    L_G-Lipschitz in the core's chart coordinates: root 916's response at two coarse fields
    and two exteriors, its outer-shell moments with the slope free of beta, and ROOT 910 FOR
    A WIDE CENTRE: the four-function bilinear inequality of the one-rung integrals and
    |E_S((Phi - mu) chi)| <= eps = L_G chainSlopeConst kappa l_c lam n / kappa at every
    fine configuration, n the number of cushion shells outside the core.
(3) FCCR3 (stepSetCondExpect_pull_out_off_set, disjointSlices_stepSetCondExpect_prod_le,
    roughRangeProd, closedForm_roughTail_on_class,
    closedForm_nonnegRough_contraction_on_class,
    closedForm_signed_centred_contraction_on_class). A factor that does not read the links
    of a set comes out of the one-rung mean over that set. For m pairwise disjoint slices
    inside S and [0, 1]-valued measurable functions rho_i, each reading its own slice only
    and each with slice mean at most p at EVERY configuration, the one-rung mean over S of
    the product is at most p^m. THE CLOSED FORM ON A CLASS TOWER: with
    theta = (1 + 2 e^(delta_max)) p <= 1/2, the two-sided ratios of the groups, and the
    weights of the products of rough indicators over every range [a, b) at most p^(b - a)
    at the reference and at the configuration, every group has weight at least 1/2 at the
    reference, the centred weight of the rough event of the group k is at most
    eta + theta^(K - k), eta = 4 e^(delta_max) (e^(delta_max) - 1), and a pickup with the
    clean-group bound eps1 has |E_M Phi - E_top Phi| <= 2 eps1 + 4 B (eta + theta^(K + 1)).

HOW IT MEETS THE OTHER ROOTS. (2) is item (4) of the proof line's 16.30, the wide centre:
below the finest level the pickup reads a ball of blocks, and the clean group's innermost
layer is that ball. (3) removes two hypotheses of root 921's nested step (the lower bound
1/2 of each group's weight and the numbers r_tail): what the nested step now asks of the
lattice is the two-sided ratios (roots 913, 921) and the weights of the products of rough
indicators at the two configurations.

ITS STRENGTH. The closed forms of (3) take the weights of the products of rough indicators
as hypotheses, at the reference and at the one configuration where the mean is read. The
product rule over disjoint slices is one way to those weights; its hypothesis is the bound
p of the slice mean of each rough indicator at EVERY configuration outside the slice, the
configurations that are rough next to the slice included (ARGUED at the desk, 2026-12-08,
not compiled: a plaquette on the seam that is rough in the fixed data has a rough
neighbour among the faces of its cube, so for such data the slice mean of a group's rough
indicator is near 1; the weights at a configuration whose roughness is far from the
groups are the ones the lattice can give, and they are the statement (CW) of 16.30).
In (2) the slope eps carries n, the number of cushion shells, and not r_core; the
dimension of the merged head enters only through the Lipschitz hypothesis of the pickup.

THE DOMAIN OF ITS THEOREMS. (1): continuous layered densities on boxes [a, b]^D, a < b,
kappa > 0. (2): every compact connected simple Lie group on its matrix carrier, every
doubled 4D torus Nf = 2 Nc, every core radius r_core and every number n of cushion shells,
a_ker in (0, 1 / (10^17 d^2)], beta >= 0, the radius conditions of root 897. (3): the pull
out and the product rule for every compact group with its Haar measure; the closed forms
on every class tower of conditional means.

THE CONTROL WORKS: the forged file claims that the merged head of three inner layers of
dimensions 3, 4, 5 has the dimension 0; it is 12, and the claim is rejected (decide proves
the proposition false), LEAN_RC=1.

Every one of the twenty-one names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

noncomputable section

private lemma dite_pos_fccr {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) : dite P a b = a h := by
  simp only [h, ↓reduceDIte]

private lemma dite_neg_fccr {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : dite P a b = b h := by
  simp only [h, ↓reduceDIte]

private lemma ite_pos_fccr {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a b : α) : ite P a b = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg_fccr {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a b : α) : ite P a b = b := by
  simp only [h, ↓reduceIte]

/-!
## Section 1 (FCCR1): Coalescing the Innermost Flat Layers with Zero Loss
-/

/-- **`FCCR1` (`coreBlockDim`).**
    Total coordinate dimension `D (M + r_core) + ... + D M` of the `r_core + 1` innermost layers
    `M .. M + r_core`, ordered from `M + r_core` first down to `M` last. -/
def coreBlockDim (D : ℕ → ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => D M
  | r + 1 => D (M + r + 1) + coreBlockDim D M r

/-- **`FCCR1` (`coalesceFatDim`).**
    Layer dimension sequence of the `(N + 2)`-layer coalesced chain (`0 .. N + 1`): outer layers
    `k ≠ N + 1` keep dimension `D k`, while the head `N + 1` holds `coreBlockDim D (N + 1) r_core`.
-/
def coalesceFatDim (D : ℕ → ℕ) (N r_core k : ℕ) : ℕ :=
  if k = N + 1 then coreBlockDim D (N + 1) r_core else D k

private lemma coalesceFatDim_ne_head (D : ℕ → ℕ) (N r_core : ℕ) {k : ℕ} (hk : k ≠ N + 1) :
    coalesceFatDim D N r_core k = D k :=
  ite_neg_fccr hk _ _

private lemma coalesceFatDim_head (D : ℕ → ℕ) (N r_core : ℕ) :
    coalesceFatDim D N r_core (N + 1) = coreBlockDim D (N + 1) r_core :=
  ite_pos_fccr rfl _ _

private lemma flatDim_coalesceFatDim_le (D : ℕ → ℕ) (N r_core : ℕ) :
    ∀ {j : ℕ}, j ≤ N → flatDim (coalesceFatDim D N r_core) j = flatDim D j
  | 0, hj => coalesceFatDim_ne_head D N r_core (by omega)
  | j + 1, hj => by
      change coalesceFatDim D N r_core (j + 1) + flatDim (coalesceFatDim D N r_core) j =
        D (j + 1) + flatDim D j
      rw [coalesceFatDim_ne_head D N r_core (by omega),
        flatDim_coalesceFatDim_le D N r_core (by omega)]

private lemma coreBlockDim_add_flatDim_eq (D : ℕ → ℕ) (N : ℕ) :
    ∀ r : ℕ, coreBlockDim D (N + 1) r + flatDim D N = flatDim D (N + 1 + r)
  | 0 => rfl
  | r + 1 => by
      change (D (N + 1 + r + 1) + coreBlockDim D (N + 1) r) + flatDim D N =
        D (N + 1 + r + 1) + flatDim D (N + 1 + r)
      rw [Nat.add_assoc, coreBlockDim_add_flatDim_eq D N r]

private lemma flatDim_coalesceFat_eq (D : ℕ → ℕ) (N r_core : ℕ) :
    flatDim (coalesceFatDim D N r_core) (N + 1) = flatDim D (N + 1 + r_core) := by
  change coalesceFatDim D N r_core (N + 1) + flatDim (coalesceFatDim D N r_core) N = _
  rw [coalesceFatDim_head, flatDim_coalesceFatDim_le D N r_core le_rfl,
    coreBlockDim_add_flatDim_eq]

/-- **`FCCR1` (`coalesceFatEquiv`).**
    Index-value-preserving coordinate bijection between the `(N + 2)`-layer coalesced flat box
    and the original `(N + 2 + r_core)`-layer flat box. -/
def coalesceFatEquiv (D : ℕ → ℕ) (N r_core : ℕ) :
    Fin (flatDim (coalesceFatDim D N r_core) (N + 1)) ≃ Fin (flatDim D (N + 1 + r_core)) :=
  finCongr (flatDim_coalesceFat_eq D N r_core)

/-- **`FCCR1` (`coreTopProj`).**
    Projects the innermost single shell `M + r_core` out of a fat-core coordinate vector. -/
def coreTopProj (D : ℕ → ℕ) (M : ℕ) :
    (r : ℕ) → (Fin (coreBlockDim D M r) → ℝ) → (Fin (D (M + r)) → ℝ)
  | 0 => fun y ↦ y
  | r + 1 => fun y i ↦ y (Fin.castAdd (coreBlockDim D M r) i)

/-- **`FCCR1` (`coreBottomProj`).**
    Projects the outermost shell `M` of the fat core out of a fat-core coordinate vector. -/
def coreBottomProj (D : ℕ → ℕ) (M : ℕ) :
    (r : ℕ) → (Fin (coreBlockDim D M r) → ℝ) → (Fin (D M) → ℝ)
  | 0 => fun y ↦ y
  | r + 1 => fun y ↦ coreBottomProj D M r (fun j ↦ y (Fin.natAdd (D (M + r + 1)) j))

/-- **`FCCR1` (`coreInternalSum`).**
    Sum of the `r_core` internal layer couplings `A (M + r)` inside the fat core `M .. M + r_core`.
-/
def coreInternalSum (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ) (M : ℕ) :
    (r : ℕ) → (Fin (coreBlockDim D M r) → ℝ) → ℝ
  | 0 => fun _ ↦ 0
  | r + 1 => fun y ↦
      A (M + r) (fun i ↦ y (Fin.castAdd (coreBlockDim D M r) i))
        (coreTopProj D M r (fun j ↦ y (Fin.natAdd (D (M + r + 1)) j))) +
      coreInternalSum D A M r (fun j ↦ y (Fin.natAdd (D (M + r + 1)) j))

/-- **`FCCR1` (`coalesceFatInnerPot`).**
    Coalesced inner potential `J (coreTopProj y) + coreInternalSum y` on the fat core. -/
def coalesceFatInnerPot (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (N r_core : ℕ) (J : (Fin (D (N + 1 + r_core)) → ℝ) → ℝ)
    (y : Fin (coreBlockDim D (N + 1) r_core) → ℝ) : ℝ :=
  J (coreTopProj D (N + 1) r_core y) + coreInternalSum D A (N + 1) r_core y

/-- **`FCCR1` (`coalesceFatCoupling`).**
    Layer couplings of the coalesced chain: `A k` for `k < N`, and
    `(y_core, x_N) ↦ A N (coreBottomProj y_core) x_N` at the fat-core boundary `k = N`. -/
def coalesceFatCoupling (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (N r_core k : ℕ) :
    (Fin (coalesceFatDim D N r_core (k + 1)) → ℝ) →
      (Fin (coalesceFatDim D N r_core k) → ℝ) → ℝ :=
  if hk : k < N then
    let h1 : coalesceFatDim D N r_core (k + 1) = D (k + 1) :=
      coalesceFatDim_ne_head D N r_core (by omega)
    let h0 : coalesceFatDim D N r_core k = D k :=
      coalesceFatDim_ne_head D N r_core (by omega)
    fun y x ↦ A k (fun i ↦ y (Fin.cast h1.symm i)) (fun j ↦ x (Fin.cast h0.symm j))
  else if heq : k = N then
    let h1 : coalesceFatDim D N r_core (k + 1) = coreBlockDim D (N + 1) r_core := by
      rw [heq]; exact coalesceFatDim_head D N r_core
    let h0 : coalesceFatDim D N r_core k = D N := by
      rw [heq]; exact coalesceFatDim_ne_head D N r_core (by omega)
    fun y x ↦
      A N (coreBottomProj D (N + 1) r_core (fun i ↦ y (Fin.cast h1.symm i)))
        (fun j ↦ x (Fin.cast h0.symm j))
  else
    fun _ _ ↦ 0

private lemma continuous_coreTopProj (D : ℕ → ℕ) (M : ℕ) :
    ∀ r : ℕ, Continuous (coreTopProj D M r)
  | 0 => continuous_id
  | r + 1 => continuous_pi fun i ↦ continuous_apply (Fin.castAdd (coreBlockDim D M r) i)

private lemma continuous_coreBottomProj (D : ℕ → ℕ) (M : ℕ) :
    ∀ r : ℕ, Continuous (coreBottomProj D M r)
  | 0 => continuous_id
  | r + 1 =>
      (continuous_coreBottomProj D M r).comp
        (continuous_pi fun j ↦ continuous_apply (Fin.natAdd (D (M + r + 1)) j))

private lemma coreBottomProj_mem_box {D : ℕ → ℕ} {M : ℕ} {a b : ℝ} :
    ∀ (r : ℕ) {y : Fin (coreBlockDim D M r) → ℝ},
      (∀ idx, y idx ∈ Set.Icc a b) → ∀ i, coreBottomProj D M r y i ∈ Set.Icc a b
  | 0, _, hy, i => hy i
  | r + 1, _, hy, i =>
      coreBottomProj_mem_box r (fun j ↦ hy (Fin.natAdd (D (M + r + 1)) j)) i

private lemma coreBottomProj_sum_sq_le {D : ℕ → ℕ} {M : ℕ} :
    ∀ (r : ℕ) (y y' : Fin (coreBlockDim D M r) → ℝ),
      (∑ i : Fin (D M), (coreBottomProj D M r y i - coreBottomProj D M r y' i) ^ 2) ≤
        ∑ idx : Fin (coreBlockDim D M r), (y idx - y' idx) ^ 2
  | 0, _, _ => le_rfl
  | r + 1, y, y' => by
      have ih := coreBottomProj_sum_sq_le r
        (fun j ↦ y (Fin.natAdd (D (M + r + 1)) j))
        (fun j ↦ y' (Fin.natAdd (D (M + r + 1)) j))
      change (∑ i : Fin (D M),
          (coreBottomProj D M r (fun j ↦ y (Fin.natAdd (D (M + r + 1)) j)) i -
            coreBottomProj D M r (fun j ↦ y' (Fin.natAdd (D (M + r + 1)) j)) i) ^ 2) ≤
        ∑ idx : Fin (D (M + r + 1) + coreBlockDim D M r), (y idx - y' idx) ^ 2
      rw [Fin.sum_univ_add]
      have hnn : 0 ≤ ∑ i : Fin (D (M + r + 1)),
          (y (Fin.castAdd (coreBlockDim D M r) i) -
            y' (Fin.castAdd (coreBlockDim D M r) i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith

private lemma continuous_coreInternalSum {D : ℕ → ℕ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (M : ℕ) :
    ∀ (r : ℕ),
      (∀ k < M + r, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2) →
      Continuous (coreInternalSum D A M r)
  | 0, _ => continuous_const
  | r + 1, hAc => by
      have htop : Continuous (fun y : Fin (coreBlockDim D M (r + 1)) → ℝ ↦
          fun i : Fin (D (M + r + 1)) ↦ y (Fin.castAdd (coreBlockDim D M r) i)) :=
        continuous_pi fun i ↦ continuous_apply (Fin.castAdd (coreBlockDim D M r) i)
      have hrest : Continuous (fun y : Fin (coreBlockDim D M (r + 1)) → ℝ ↦
          fun j : Fin (coreBlockDim D M r) ↦ y (Fin.natAdd (D (M + r + 1)) j)) :=
        continuous_pi fun j ↦ continuous_apply (Fin.natAdd (D (M + r + 1)) j)
      have hMr := hAc (M + r) (Nat.lt_succ_self (M + r))
      have hih := continuous_coreInternalSum M r (fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk))
      exact (hMr.comp (htop.prodMk ((continuous_coreTopProj D M r).comp hrest))).add
        (hih.comp hrest)

private lemma flatLayered_coalesce_le_eq (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (N r_core : ℕ)
    (B : ℝ → (Fin (coalesceFatDim D N r_core 0) → ℝ) → ℝ)
    (B' : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ)
    (hB : ∀ (u₀ : Fin (coalesceFatDim D N r_core 0) → ℝ) (v₀ : Fin (D 0) → ℝ),
      (∀ i : Fin (coalesceFatDim D N r_core 0),
        u₀ i = v₀ ⟨i.val, by
          have heq := coalesceFatDim_ne_head D N r_core (k := 0) (by omega)
          omega⟩) →
      B t u₀ = B' t v₀) :
    ∀ {j : ℕ} (hj : j ≤ N)
      (u_c : Fin (flatDim (coalesceFatDim D N r_core) j) → ℝ)
      (u : Fin (flatDim D j) → ℝ)
      (_hu : ∀ idx : Fin (flatDim (coalesceFatDim D N r_core) j),
        u_c idx = u ⟨idx.val, by
          have heq := flatDim_coalesceFatDim_le D N r_core hj
          omega⟩),
      (∀ i : Fin (coalesceFatDim D N r_core j),
        flatHead (coalesceFatDim D N r_core) j u_c i =
          flatHead D j u ⟨i.val, by
            have heq := coalesceFatDim_ne_head D N r_core (k := j) (by omega)
            omega⟩) ∧
      flatLayeredDensity (coalesceFatDim D N r_core) (coalesceFatCoupling D A N r_core)
          B j t u_c =
        flatLayeredDensity D A B' j t u
  | 0, _, u_c, u, hu => ⟨fun i ↦ hu i, hB u_c u hu⟩
  | j + 1, hj, u_c, u, hu => by
      have hhead : ∀ i : Fin (coalesceFatDim D N r_core (j + 1)),
          flatHead (coalesceFatDim D N r_core) (j + 1) u_c i =
            flatHead D (j + 1) u ⟨i.val, by
              have heq := coalesceFatDim_ne_head D N r_core (k := j + 1) (by omega)
              omega⟩ := fun i ↦ hu (Fin.castAdd _ i)
      have hj_le : j ≤ N := by omega
      have hDj1 : coalesceFatDim D N r_core (j + 1) = D (j + 1) :=
        coalesceFatDim_ne_head D N r_core (by omega)
      have htail_eq : ∀ idx : Fin (flatDim (coalesceFatDim D N r_core) j),
          flatTail (coalesceFatDim D N r_core) j u_c idx =
            flatTail D j u ⟨idx.val, by
              have heq := flatDim_coalesceFatDim_le D N r_core hj_le
              omega⟩ := fun idx ↦ by
        have h1 := hu (Fin.natAdd (coalesceFatDim D N r_core (j + 1)) idx)
        exact h1.trans (congrArg u (by apply Fin.ext; dsimp [Fin.natAdd]; omega))
      obtain ⟨hhead_t, hlay_t⟩ := flatLayered_coalesce_le_eq D A N r_core B B' t hB hj_le
        (flatTail (coalesceFatDim D N r_core) j u_c) (flatTail D j u) htail_eq
      refine ⟨hhead, ?_⟩
      change coalesceFatCoupling D A N r_core j _ _ + _ = A j _ _ + _
      rw [hlay_t]
      congr 1
      have hlt : j < N := by omega
      unfold coalesceFatCoupling
      rw [dite_pos_fccr hlt]
      congr 1
      · funext i; exact hhead _
      · funext i; exact hhead_t _

private lemma flatLayered_tail_split_core (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (N : ℕ) :
    ∀ (r : ℕ) (J : (Fin (D (N + 1 + r)) → ℝ) → ℝ)
      (z : Fin (flatDim D (N + 1 + r)) → ℝ),
      let hdim := coreBlockDim_add_flatDim_eq D N r
      let y_core : Fin (coreBlockDim D (N + 1) r) → ℝ :=
        fun i ↦ z ⟨i.val, by have := i.isLt; omega⟩
      let w_N : Fin (flatDim D N) → ℝ :=
        fun j ↦ z ⟨coreBlockDim D (N + 1) r + j.val, by have := j.isLt; omega⟩
      J (flatHead D (N + 1 + r) z) + flatLayeredDensity D A B (N + 1 + r) t z =
        (J (coreTopProj D (N + 1) r y_core) + coreInternalSum D A (N + 1) r y_core) +
          A N (coreBottomProj D (N + 1) r y_core) (flatHead D N w_N) +
          flatLayeredDensity D A B N t w_N
  | 0, J, z => by
      have hdim := coreBlockDim_add_flatDim_eq D N 0
      have h1 : J (flatHead D (N + 1 + 0) z) =
          J (coreTopProj D (N + 1) 0 (fun i ↦ z ⟨i.val, by have := i.isLt; omega⟩)) := rfl
      have h2 : flatLayeredDensity D A B (N + 1 + 0) t z =
          A N (coreBottomProj D (N + 1) 0 (fun i ↦ z ⟨i.val, by have := i.isLt; omega⟩))
            (flatHead D N (fun j ↦ z ⟨coreBlockDim D (N + 1) 0 + j.val,
              by have := j.isLt; omega⟩)) +
          flatLayeredDensity D A B N t (fun j ↦ z ⟨coreBlockDim D (N + 1) 0 + j.val,
            by have := j.isLt; omega⟩) := rfl
      have h3 : coreInternalSum D A (N + 1) 0
          (fun i ↦ z ⟨i.val, by have := i.isLt; omega⟩) = 0 := rfl
      dsimp only
      rw [h1, h2, h3]
      ring
  | r + 1, J, z => by
      have hdim_r1 := coreBlockDim_add_flatDim_eq D N (r + 1)
      have hdim_r := coreBlockDim_add_flatDim_eq D N r
      let y_core : Fin (coreBlockDim D (N + 1) (r + 1)) → ℝ :=
        fun i ↦ z ⟨i.val, by have := i.isLt; omega⟩
      let w_N : Fin (flatDim D N) → ℝ :=
        fun j ↦ z ⟨coreBlockDim D (N + 1) (r + 1) + j.val, by have := j.isLt; omega⟩
      let z' : Fin (flatDim D (N + 1 + r)) → ℝ := flatTail D (N + 1 + r) z
      have ih := flatLayered_tail_split_core D A B t N r (fun _ ↦ 0) z'
      dsimp only at ih
      let y_rest : Fin (coreBlockDim D (N + 1) r) → ℝ :=
        fun j ↦ y_core (Fin.natAdd (D (N + 1 + r + 1)) j)
      have hy_rest_eq : (fun i : Fin (coreBlockDim D (N + 1) r) ↦
          z' ⟨i.val, by have := i.isLt; omega⟩) = y_rest := by
        funext i; rfl
      have hw_eq : (fun j : Fin (flatDim D N) ↦
          z' ⟨coreBlockDim D (N + 1) r + j.val, by have := j.isLt; omega⟩) = w_N := by
        funext j
        change z ⟨D (N + 1 + r + 1) + (coreBlockDim D (N + 1) r + j.val), _⟩ =
          z ⟨(D (N + 1 + r + 1) + coreBlockDim D (N + 1) r) + j.val, _⟩
        congr 1; apply Fin.ext; dsimp only; omega
      rw [hy_rest_eq, hw_eq, zero_add, zero_add] at ih
      have htop_z : flatHead D (N + 1 + (r + 1)) z =
          (fun i ↦ y_core (Fin.castAdd (coreBlockDim D (N + 1) r) i)) := rfl
      have hnext_z : flatHead D (N + 1 + r) z' = coreTopProj D (N + 1) r y_rest := by
        cases r <;> rfl
      change J (flatHead D (N + 1 + (r + 1)) z) +
          (A (N + 1 + r) (flatHead D (N + 1 + (r + 1)) z) (flatHead D (N + 1 + r) z') +
            flatLayeredDensity D A B (N + 1 + r) t z') =
        (J (coreTopProj D (N + 1) (r + 1) y_core) +
            coreInternalSum D A (N + 1) (r + 1) y_core) +
          A N (coreBottomProj D (N + 1) (r + 1) y_core) (flatHead D N w_N) +
          flatLayeredDensity D A B N t w_N
      rw [ih, htop_z, hnext_z]
      dsimp only [coreTopProj, coreInternalSum, coreBottomProj, y_rest]
      simp only [add_assoc]
      rfl

/-- **`FCCR1` (`coalesceFat_density_and_convex_preserve`).**
    Coalescing the innermost `r_core + 1` shells of `N + 2 + r_core` layers preserves:
    (1) the full layered negative log-density identically through `coalesceFatEquiv`,
    (2) continuity of `coalesceFatInnerPot` and all `N + 1` coalesced couplings,
    (3) `FlatChainConvex` with zero loss in modulus `κ`,
    (4) cross-Lipschitzness with zero loss in `ℓ`, and
    (5) `boxProbExpect` for every continuous pickup `G_core` of the fat core. -/
theorem coalesceFat_density_and_convex_preserve {D : ℕ → ℕ} {a b κ ℓ : ℝ}
    (hab : a ≤ b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (N r_core : ℕ)
    {J : (Fin (D (N + 1 + r_core)) → ℝ) → ℝ} :
    let D_fat := coalesceFatDim D N r_core
    let eqv := coalesceFatEquiv D N r_core
    let J_fat : (Fin (D_fat (N + 1)) → ℝ) → ℝ :=
      fun y ↦ coalesceFatInnerPot D A N r_core J
        (fun i ↦ y (Fin.cast (coalesceFatDim_head D N r_core).symm i))
    let A_fat := coalesceFatCoupling D A N r_core
    (∀ z_c : Fin (flatDim D_fat (N + 1)) → ℝ,
      J_fat (flatHead D_fat (N + 1) z_c) +
          flatLayeredDensity D_fat A_fat B (N + 1) t z_c =
        J (flatHead D (N + 1 + r_core) (fun j ↦ z_c (eqv.symm j))) +
          flatLayeredDensity D A B (N + 1 + r_core) t (fun j ↦ z_c (eqv.symm j))) ∧
    ((Continuous J ∧
        ∀ k < N + 1 + r_core,
          Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2) →
      Continuous J_fat ∧
      ∀ k < N + 1,
        Continuous fun p : (Fin (D_fat (k + 1)) → ℝ) × (Fin (D_fat k) → ℝ) ↦
          A_fat k p.1 p.2) ∧
    (FlatChainConvex D a b κ A B t (N + 1 + r_core) J →
      FlatChainConvex D_fat a b κ A_fat B t (N + 1) J_fat) ∧
    ((∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
        (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
        ∀ x x' : Fin (D k) → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
          ℓ * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
      0 ≤ ℓ →
      ∀ k < N + 1, ∀ y y' : Fin (D_fat (k + 1)) → ℝ,
        (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
        ∀ x x' : Fin (D_fat k) → ℝ,
        (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |(A_fat k y' x - A_fat k y x) - (A_fat k y' x' - A_fat k y x')| ≤
          ℓ * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2)) ∧
    (∀ {G_core : (Fin (D_fat (N + 1)) → ℝ) → ℝ},
      Continuous (B t) → Continuous J → Continuous G_core →
      (∀ k < N + 1 + r_core,
        Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2) →
      boxProbExpect (flatDim D_fat (N + 1)) a b
          (fun z_c ↦ J_fat (flatHead D_fat (N + 1) z_c) +
            flatLayeredDensity D_fat A_fat B (N + 1) t z_c)
          (fun z_c ↦ G_core (flatHead D_fat (N + 1) z_c)) =
        boxProbExpect (flatDim D (N + 1 + r_core)) a b
          (fun z ↦ J (flatHead D (N + 1 + r_core) z) +
            flatLayeredDensity D A B (N + 1 + r_core) t z)
          (fun z ↦ G_core (flatHead D_fat (N + 1) (fun idx ↦ z (eqv idx))))) := by
  intro D_fat eqv J_fat A_fat
  have hdens_eq : ∀ z_c : Fin (flatDim D_fat (N + 1)) → ℝ,
      J_fat (flatHead D_fat (N + 1) z_c) +
          flatLayeredDensity D_fat A_fat B (N + 1) t z_c =
        J (flatHead D (N + 1 + r_core) (fun j ↦ z_c (eqv.symm j))) +
          flatLayeredDensity D A B (N + 1 + r_core) t (fun j ↦ z_c (eqv.symm j)) := fun z_c ↦ by
    let z : Fin (flatDim D (N + 1 + r_core)) → ℝ := fun j ↦ z_c (eqv.symm j)
    have hsplit := flatLayered_tail_split_core D A B t N r_core J z
    dsimp only at hsplit
    rw [hsplit]
    let w_c : Fin (flatDim D_fat N) → ℝ := flatTail D_fat N z_c
    let w_N : Fin (flatDim D N) → ℝ :=
      fun j ↦ z ⟨coreBlockDim D (N + 1) r_core + j.val,
        by have := coreBlockDim_add_flatDim_eq D N r_core; have := j.isLt; omega⟩
    have hw_match : ∀ idx : Fin (flatDim D_fat N),
        w_c idx = w_N ⟨idx.val, by
          have heq : flatDim D_fat N = flatDim D N :=
            flatDim_coalesceFatDim_le D N r_core le_rfl
          have := idx.isLt
          omega⟩ := fun idx ↦ by
      dsimp only [w_c, w_N, flatTail, z, eqv, coalesceFatEquiv]
      congr 1; apply Fin.ext
      dsimp only [Fin.natAdd, finCongr_symm_apply, Fin.val_cast]
      have hh : D_fat (N + 1) = coreBlockDim D (N + 1) r_core :=
        coalesceFatDim_head D N r_core
      change D_fat (N + 1) + idx.val = coreBlockDim D (N + 1) r_core + idx.val
      omega
    obtain ⟨hhead_w, hlay_w⟩ := flatLayered_coalesce_le_eq D A N r_core B B t
      (fun u₀ v₀ huv ↦ congrArg (B t) (funext fun i ↦ huv i))
      le_rfl w_c w_N hw_match
    change J_fat (flatHead D_fat (N + 1) z_c) +
        (A_fat N (flatHead D_fat (N + 1) z_c) (flatHead D_fat N w_c) +
          flatLayeredDensity D_fat A_fat B N t w_c) = _
    rw [hlay_w]
    have hJ_match : J_fat (flatHead D_fat (N + 1) z_c) =
        J (coreTopProj D (N + 1) r_core
            (fun i ↦ z ⟨i.val, by
              have := coreBlockDim_add_flatDim_eq D N r_core; have := i.isLt; omega⟩)) +
          coreInternalSum D A (N + 1) r_core
            (fun i ↦ z ⟨i.val, by
              have := coreBlockDim_add_flatDim_eq D N r_core; have := i.isLt; omega⟩) := by
      dsimp only [J_fat, coalesceFatInnerPot]
      rfl
    have hA_match : A_fat N (flatHead D_fat (N + 1) z_c) (flatHead D_fat N w_c) =
        A N (coreBottomProj D (N + 1) r_core
          (fun i ↦ z ⟨i.val, by
            have := coreBlockDim_add_flatDim_eq D N r_core; have := i.isLt; omega⟩))
          (flatHead D N w_N) := by
      dsimp only [A_fat]; unfold coalesceFatCoupling
      rw [dite_neg_fccr (Nat.lt_irrefl N), dite_pos_fccr rfl]
      congr 1
      funext j
      exact hhead_w _
    rw [hJ_match, hA_match]
    dsimp only [w_N]
    simp only [add_assoc]
  refine ⟨hdens_eq, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hJc, hAc⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · dsimp only [J_fat]; unfold coalesceFatInnerPot
      have hcast_c : Continuous (fun y : Fin (D_fat (N + 1)) → ℝ ↦
          fun i : Fin (coreBlockDim D (N + 1) r_core) ↦
            y (Fin.cast (coalesceFatDim_head D N r_core).symm i)) :=
        continuous_pi fun i ↦ continuous_apply _
      have hAc_top : ∀ k < N + 1 + r_core,
          Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2 := hAc
      exact (hJc.comp ((continuous_coreTopProj D (N + 1) r_core).comp hcast_c)).add
        ((continuous_coreInternalSum (N + 1) r_core hAc_top).comp hcast_c)
    · dsimp only [A_fat]; unfold coalesceFatCoupling
      by_cases hlt : k < N
      · rw [dite_pos_fccr hlt]
        have h1 : D_fat (k + 1) = D (k + 1) := coalesceFatDim_ne_head D N r_core (by omega)
        have h0 : D_fat k = D k := coalesceFatDim_ne_head D N r_core (by omega)
        have hc1 : Continuous (fun p : (Fin (D_fat (k + 1)) → ℝ) × (Fin (D_fat k) → ℝ) ↦
            fun i : Fin (D (k + 1)) ↦ p.1 (Fin.cast h1.symm i)) :=
          continuous_pi fun i ↦ (continuous_apply (Fin.cast h1.symm i)).comp continuous_fst
        have hc0 : Continuous (fun p : (Fin (D_fat (k + 1)) → ℝ) × (Fin (D_fat k) → ℝ) ↦
            fun j : Fin (D k) ↦ p.2 (Fin.cast h0.symm j)) :=
          continuous_pi fun j ↦ (continuous_apply (Fin.cast h0.symm j)).comp continuous_snd
        exact (hAc k (by omega)).comp (hc1.prodMk hc0)
      · have heq : k = N := by omega
        rw [dite_neg_fccr hlt, dite_pos_fccr heq]
        have h1 : D_fat (k + 1) = coreBlockDim D (N + 1) r_core := by
          rw [heq]; exact coalesceFatDim_head D N r_core
        have h0 : D_fat k = D N := by
          rw [heq]; exact coalesceFatDim_ne_head D N r_core (by omega)
        have hc1 : Continuous (fun p : (Fin (D_fat (k + 1)) → ℝ) × (Fin (D_fat k) → ℝ) ↦
            fun i : Fin (coreBlockDim D (N + 1) r_core) ↦ p.1 (Fin.cast h1.symm i)) :=
          continuous_pi fun i ↦ (continuous_apply (Fin.cast h1.symm i)).comp continuous_fst
        have hc0 : Continuous (fun p : (Fin (D_fat (k + 1)) → ℝ) × (Fin (D_fat k) → ℝ) ↦
            fun j : Fin (D N) ↦ p.2 (Fin.cast h0.symm j)) :=
          continuous_pi fun j ↦ (continuous_apply (Fin.cast h0.symm j)).comp continuous_snd
        exact (hAc N (by omega)).comp
          (((continuous_coreBottomProj D (N + 1) r_core).comp hc1).prodMk hc0)
  · intro hfull z₁ z₂ hz₁ hz₂
    have h1 := hfull (fun j ↦ z₁ (eqv.symm j)) (fun j ↦ z₂ (eqv.symm j))
      (fun j ↦ hz₁ (eqv.symm j)) (fun j ↦ hz₂ (eqv.symm j))
    dsimp only at h1 ⊢
    rw [hdens_eq (fun i ↦ (z₁ i + z₂ i) / 2), hdens_eq z₁, hdens_eq z₂]
    have hnorm : (∑ j : Fin (flatDim D (N + 1 + r_core)),
          (z₁ (eqv.symm j) - z₂ (eqv.symm j)) ^ 2) =
        ∑ i : Fin (flatDim D_fat (N + 1)), (z₁ i - z₂ i) ^ 2 :=
      Equiv.sum_comp eqv.symm (fun i ↦ (z₁ i - z₂ i) ^ 2)
    rw [hnorm] at h1
    exact h1
  · intro hX hℓ k hk y y' hy hy' x x' hx hx'
    dsimp only [A_fat]; unfold coalesceFatCoupling
    by_cases hlt : k < N
    · rw [dite_pos_fccr hlt]
      have h1 : D_fat (k + 1) = D (k + 1) := coalesceFatDim_ne_head D N r_core (by omega)
      have h0 : D_fat k = D k := coalesceFatDim_ne_head D N r_core (by omega)
      have hb := hX k (by omega)
        (fun i ↦ y (Fin.cast h1.symm i)) (fun i ↦ y' (Fin.cast h1.symm i))
        (fun i ↦ hy _) (fun i ↦ hy' _)
        (fun j ↦ x (Fin.cast h0.symm j)) (fun j ↦ x' (Fin.cast h0.symm j))
        (fun j ↦ hx _) (fun j ↦ hx' _)
      have hs1 : (∑ i : Fin (D (k + 1)),
            (y' (Fin.cast h1.symm i) - y (Fin.cast h1.symm i)) ^ 2) =
          ∑ j : Fin (D_fat (k + 1)), (y' j - y j) ^ 2 :=
        Equiv.sum_comp (finCongr h1.symm) (fun j ↦ (y' j - y j) ^ 2)
      have hs0 : (∑ j : Fin (D k),
            (x (Fin.cast h0.symm j) - x' (Fin.cast h0.symm j)) ^ 2) =
          ∑ i : Fin (D_fat k), (x i - x' i) ^ 2 :=
        Equiv.sum_comp (finCongr h0.symm) (fun i ↦ (x i - x' i) ^ 2)
      rwa [hs1, hs0] at hb
    · have heq : k = N := by omega
      rw [dite_neg_fccr hlt, dite_pos_fccr heq]
      have h1 : D_fat (k + 1) = coreBlockDim D (N + 1) r_core := by
        rw [heq]; exact coalesceFatDim_head D N r_core
      have h0 : D_fat k = D N := by
        rw [heq]; exact coalesceFatDim_ne_head D N r_core (by omega)
      let yc : Fin (coreBlockDim D (N + 1) r_core) → ℝ := fun i ↦ y (Fin.cast h1.symm i)
      let yc' : Fin (coreBlockDim D (N + 1) r_core) → ℝ := fun i ↦ y' (Fin.cast h1.symm i)
      have hb := hX N (Nat.lt_succ_self N)
        (coreBottomProj D (N + 1) r_core yc) (coreBottomProj D (N + 1) r_core yc')
        (coreBottomProj_mem_box r_core fun i ↦ hy _)
        (coreBottomProj_mem_box r_core fun i ↦ hy' _)
        (fun j ↦ x (Fin.cast h0.symm j)) (fun j ↦ x' (Fin.cast h0.symm j))
        (fun j ↦ hx _) (fun j ↦ hx' _)
      have hs0 : (∑ j : Fin (D N),
            (x (Fin.cast h0.symm j) - x' (Fin.cast h0.symm j)) ^ 2) =
          ∑ i : Fin (D_fat k), (x i - x' i) ^ 2 :=
        Equiv.sum_comp (finCongr h0.symm) (fun i ↦ (x i - x' i) ^ 2)
      have hle_y : Real.sqrt (∑ i : Fin (D (N + 1)),
            (coreBottomProj D (N + 1) r_core yc' i -
              coreBottomProj D (N + 1) r_core yc i) ^ 2) ≤
          Real.sqrt (∑ j : Fin (D_fat (k + 1)), (y' j - y j) ^ 2) := by
        refine Real.sqrt_le_sqrt ((coreBottomProj_sum_sq_le r_core yc' yc).trans_eq ?_)
        exact Equiv.sum_comp (finCongr h1.symm) (fun j ↦ (y' j - y j) ^ 2)
      rw [hs0] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_y hℓ) (Real.sqrt_nonneg _))
  · intro G_core hBc hJc hGc hAc
    have hW_orig_c : Continuous (fun z : Fin (flatDim D (N + 1 + r_core)) → ℝ ↦
        J (flatHead D (N + 1 + r_core) z) +
          flatLayeredDensity D A B (N + 1 + r_core) t z) :=
      (hJc.comp (continuous_flatHead D (N + 1 + r_core))).add
        (continuous_flatLayeredDensity hBc (N + 1 + r_core) hAc)
    have hφ_orig_c : Continuous (fun z : Fin (flatDim D (N + 1 + r_core)) → ℝ ↦
        G_core (flatHead D_fat (N + 1) (fun idx ↦ z (eqv idx)))) :=
      hGc.comp ((continuous_flatHead D_fat (N + 1)).comp
        (continuous_pi fun idx ↦ continuous_apply (eqv idx)))
    have hre := boxProbExpect_reindex hab eqv hW_orig_c hφ_orig_c
    have h1 : (fun z_c : Fin (flatDim D_fat (N + 1)) → ℝ ↦
        J (flatHead D (N + 1 + r_core) (fun j ↦ z_c (eqv.symm j))) +
          flatLayeredDensity D A B (N + 1 + r_core) t (fun j ↦ z_c (eqv.symm j))) =
        fun z_c ↦ J_fat (flatHead D_fat (N + 1) z_c) +
          flatLayeredDensity D_fat A_fat B (N + 1) t z_c :=
      funext fun z_c ↦ (hdens_eq z_c).symm
    have h2 : (fun z_c : Fin (flatDim D_fat (N + 1)) → ℝ ↦
        G_core (flatHead D_fat (N + 1) (fun idx ↦ z_c (eqv.symm (eqv idx))))) =
        fun z_c ↦ G_core (flatHead D_fat (N + 1) z_c) := by
      funext z_c; simp only [Equiv.symm_apply_apply]
    rw [h1, h2] at hre
    exact hre

/-- **`FCCR1` (`flatLayered_fatCore_twoOuter_lipschitz_mean_sub_le`).**
    Root 909 (`LPM0`) lifted to any fat core of `r_core + 1` inner shells behind `N + 1` outer
    cushion shells: for any `L_G`-Lipschitz pickup `G_core` of the fat core, the two box means at
    exteriors `B₁` and `B₀` differ by at most `L_G * chainSlopeConst κ ℓ lam N / κ`. -/
theorem flatLayered_fatCore_twoOuter_lipschitz_mean_sub_le {D : ℕ → ℕ}
    {a b κ ℓ lam L_G : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hLG : 0 ≤ L_G)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N r_core : ℕ)
    (hAc : ∀ k < N + 1 + r_core,
      Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    {J : (Fin (D (N + 1 + r_core)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 (N + 1 + r_core) J)
    (hfull1 : FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 (N + 1 + r_core) J)
    (hJ : Continuous J)
    {G_core : (Fin (coalesceFatDim D N r_core (N + 1)) → ℝ) → ℝ} (hG : Continuous G_core)
    (hG_lip : ∀ x y : Fin (coalesceFatDim D N r_core (N + 1)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G_core x - G_core y| ≤ L_G * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    let D_fat := coalesceFatDim D N r_core
    let eqv := coalesceFatEquiv D N r_core
    |boxProbExpect (flatDim D (N + 1 + r_core)) a b
          (fun z ↦ J (flatHead D (N + 1 + r_core) z) +
            flatLayeredDensity D A (fun _ ↦ B₁) (N + 1 + r_core) 0 z)
          (fun z ↦ G_core (flatHead D_fat (N + 1) (fun idx ↦ z (eqv idx)))) -
        boxProbExpect (flatDim D (N + 1 + r_core)) a b
          (fun z ↦ J (flatHead D (N + 1 + r_core) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1 + r_core) 0 z)
          (fun z ↦ G_core (flatHead D_fat (N + 1) (fun idx ↦ z (eqv idx))))| ≤
      L_G * chainSlopeConst κ ℓ lam N / κ := by
  intro D_fat eqv
  let J_fat : (Fin (D_fat (N + 1)) → ℝ) → ℝ :=
    fun y ↦ coalesceFatInnerPot D A N r_core J
      (fun i ↦ y (Fin.cast (coalesceFatDim_head D N r_core).symm i))
  let A_fat := coalesceFatCoupling D A N r_core
  obtain ⟨_, hcont1, hconv1, hX_fat, hexp1⟩ :=
    coalesceFat_density_and_convex_preserve (κ := κ) (ℓ := ℓ) hlt.le
      (A := A) (B := fun _ ↦ B₁) (t := 0) N r_core (J := J)
  obtain ⟨_, _, hconv0, _, hexp0⟩ :=
    coalesceFat_density_and_convex_preserve (κ := κ) (ℓ := ℓ) hlt.le
      (A := A) (B := fun _ ↦ B₀) (t := 0) N r_core (J := J)
  obtain ⟨hJf_c, hAf_c⟩ := hcont1 ⟨hJ, hAc⟩
  have he1 := (hexp1 hB₁c hJ hG hAc).symm
  have he0 := (hexp0 hB₀c hJ hG hAc).symm
  have hsub := congrArg abs (congrArg₂ Sub.sub he1 he0)
  have hres := boxProbExpect_flatLayered_lipschitz_pickup_two_exteriors_of_full_flat
    (D := D_fat) (A := A_fat) (B₀ := B₀) (B₁ := B₁) (J := J_fat) (G := G_core)
    hlt hκ hℓ hlam hLG N hAf_c (hX_fat hX hℓ) hB₀c hB₁c hdiff
    (hconv0 hfull0) (hconv1 hfull1) hJf_c hG hG_lip
  exact hsub.trans_le hres

/-- **`FCCR1` (`fatCore_outerShellCondMean_lipschitz_and_sq_mgf`).**
    Root 916 (`OSCM1`) lifted to any fat core of `r_core + 1` inner shells behind `n + 2` shells
    `0 .. n + 1`: `outerShellCondMean` on the coalesced chain has expectation equal to the full
    `(n + 3 + r_core)`-shell box mean, Lipschitz slope
    `L_eff = L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ` (zero `√(D 0)`, zero box-radius factor, zero
    loss in `κ` or `ℓ`), and satisfies Maurey sub-Gaussian and Root-889 (`LSQ4`) centred-square
    exponential moments under `outerShellMarginalNegLog`. -/
theorem fatCore_outerShellCondMean_lipschitz_and_sq_mgf
    {D : ℕ → ℕ} {a b κ ℓ L_G : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hLG : 0 ≤ L_G)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (n r_core : ℕ)
    (hBc : Continuous (B t))
    (hAc : ∀ k < n + 2 + r_core,
      Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦ A k p.1 p.2)
    (hX : ∀ k < n + 2, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {J : (Fin (D (n + 2 + r_core)) → ℝ) → ℝ} (hJ : Continuous J)
    (hfull : FlatChainConvex D a b κ A B t (n + 2 + r_core) J)
    {G_core : (Fin (coalesceFatDim D (n + 1) r_core (n + 2)) → ℝ) → ℝ} (hG : Continuous G_core)
    (hG_lip : ∀ x y : Fin (coalesceFatDim D (n + 1) r_core (n + 2)) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |G_core x - G_core y| ≤ L_G * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    let D_fat := coalesceFatDim D (n + 1) r_core
    let eqv := coalesceFatEquiv D (n + 1) r_core
    let J_fat : (Fin (D_fat (n + 2)) → ℝ) → ℝ :=
      fun y ↦ coalesceFatInnerPot D A (n + 1) r_core J
        (fun i ↦ y (Fin.cast (coalesceFatDim_head D (n + 1) r_core).symm i))
    let A_fat := coalesceFatCoupling D A (n + 1) r_core
    let W_out := outerShellMarginalNegLog D_fat a b A_fat B t (n + 1) J_fat
    let μ_in := outerShellCondMean D_fat a b A_fat (n + 1) J_fat G_core
    let L_eff := L_G * ℓ * chainSlopeConst κ ℓ 1 n / κ
    boxProbExpect (D 0) a b W_out μ_in =
      boxProbExpect (flatDim D (n + 2 + r_core)) a b
        (fun z ↦ J (flatHead D (n + 2 + r_core) z) +
          flatLayeredDensity D A B (n + 2 + r_core) t z)
        (fun z ↦ G_core (flatHead D_fat (n + 2) (fun idx ↦ z (eqv idx)))) ∧
    Continuous μ_in ∧
    (∀ x₀ x₀' : Fin (D 0) → ℝ, (∀ i, x₀ i ∈ Set.Icc a b) → (∀ i, x₀' i ∈ Set.Icc a b) →
      |μ_in x₀ - μ_in x₀'| ≤ L_eff * Real.sqrt (∑ i : Fin (D 0), (x₀ i - x₀' i) ^ 2)) ∧
    (∀ s : ℝ,
      boxProbExpect (D 0) a b W_out
          (fun x₀ ↦ Real.exp (s * (μ_in x₀ - boxProbExpect (D 0) a b W_out μ_in))) ≤
        Real.exp (L_eff ^ 2 * s ^ 2 / κ)) ∧
    (∀ {u : ℝ}, 0 ≤ u → 8 * L_eff ^ 2 * u ≤ κ →
      boxProbExpect (D 0) a b W_out
          (fun x₀ ↦ Real.exp (u * (μ_in x₀ - boxProbExpect (D 0) a b W_out μ_in) ^ 2)) ≤
        Real.exp (2 * u * (L_eff ^ 2 / κ))) := by
  intro D_fat eqv J_fat A_fat W_out μ_in L_eff
  obtain ⟨_, hcont, hconv, hX_fat, hexp⟩ :=
    coalesceFat_density_and_convex_preserve (κ := κ) (ℓ := ℓ) hlt.le
      (A := A) (B := B) (t := t) (n + 1) r_core (J := J)
  obtain ⟨hJf_c, hAf_c⟩ := hcont ⟨hJ, hAc⟩
  have hfull_fat : FlatChainConvex D_fat a b κ A_fat B t (n + 2) J_fat := hconv hfull
  obtain ⟨_, _, _, htower⟩ := outerShellCondMean_midConvex_and_expect_eq
    (D := D_fat) (A := A_fat) (B := B) (t := t) hlt hκ (n + 1) hBc hAf_c hJf_c hG hfull_fat
  obtain ⟨hμ_c, hμ_lip, hmgf1, hmgf2⟩ := outerShellCondMean_lipschitz_and_subgaussian_sq_mgf
    (D := D_fat) (A := A_fat) (B := B) (t := t) hlt hκ hℓ hLG n hBc hAf_c
    (hX_fat hX hℓ) hJf_c hG hfull_fat hG_lip
  exact ⟨htower.trans (hexp hBc hJ hG hAc), hμ_c, hμ_lip, hmgf1, hmgf2⟩

/-!
## Section 2 (FCCR2): Lattice Fat-Centre Response, Outer-Shell Exponential Moments, and
   Centred One-Rung Mean
-/

private lemma annulusComponents_continuous_fccr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ r_in M) → G)
    (V : Link4D Nc → G)
    (hW_c : Continuous (regStapledChartNegLogDensity L hNf
      (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V)) :
    let D := annulusShellDim4D L hNf z₀ r_in M
    Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) ∧
    (∀ k < M, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V k p.1 p.2)) := by
  intro D
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hs_c : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hcond_c : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous fun U : Link4D Nf → H ↦ condStepHol U y ν b := fun y ν b ↦ by
    cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hfwd_c : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → H ↦ fwdTransPath U z η σ := fun z η σ ↦ by
    unfold fwdTransPath
    exact (((hcond_c _ _ _).mul (hcond_c _ _ _)).mul (hcond_c _ _ _)).mul (hcond_c _ _ _)
  have hstap_c : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous fun U : Link4D Nf → H ↦ stapledPathHolonomy U ℓ η σ := fun ℓ η σ ↦ by
    unfold stapledPathHolonomy longTwoStep
    exact ((hfwd_c _ η σ).mul ((continuous_apply (blockSite4D ℓ.1 η, ℓ.2)).mul
      (continuous_apply (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)))).mul (hfwd_c _ η σ).inv
  have hgrp_vec_c : ∀ (V_bg : Link4D Nf → H),
      Continuous (blockFibreGroupField L Nc Nf V_bg) := fun V_bg ↦ by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp_rw [dite_pos_fccr he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_apply _)))
    · simp_rw [dite_neg_fccr he]; exact continuous_const
  have hker_link_c : ∀ (ℓ : Link4D Nc) (v₀ : H),
      Continuous (fun U : Link4D Nf → H ↦
        Real.log (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)) := fun ℓ v₀ ↦ by
    have hact_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_c.comp ((hstap_c ℓ η σ).inv.mul continuous_const))
    have hnorm_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkNorm H (matrixPlaq L) a U ℓ) :=
      continuous_stapledLinkNorm H Nf Nc hs_c a ℓ
    have hker_c : Continuous (fun U : Link4D Nf → H ↦
        stapledLinkKer H (matrixPlaq L) a U ℓ v₀) := by
      unfold stapledLinkKer
      exact (Real.continuous_exp.comp hact_c).div hnorm_c fun U ↦
        (stapledLinkNorm_pos H hs_c a U ℓ).ne'
    exact hker_c.log fun U ↦ (stapledLinkKer_pos H hs_c a U ℓ v₀).ne'
  have hBout_c : Continuous (annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    unfold annulusOuterPot embedSingleShellVec
    set V_bg := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ W_out)
    have hU_c := (hgrp_vec_c V_bg).comp
      (embedRegChartVec_laws L hNf (annulusBlockShell4D z₀ r_in M 0)).1
    exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs_c.comp ((continuous_plaquetteHolonomy4D H p).comp hU_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU_c)
  let A_fn := annulusLayerCoupling L hNf z₀ r_in M a β W_bg_Λ V
  have hAdiff_c : ∀ k : ℕ,
      Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2 - A_fn k 0 p.2) := fun k ↦ by
    set V_bg₁ := nonTreeBgToGroupField L
      (patchNonTree hNf (concentricBlockAnnulus4D z₀ r_in M) W_bg_Λ (fun _ ↦ 1))
    have hcancel : (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A_fn k p.1 p.2 - A_fn k 0 p.2) =
        fun p ↦
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k p.1 p.2)) ℓ
                (carrierOnto L (V ℓ))))) -
          ((-β * ∑ q ∈ Finset.univ.filter (fun q : Plaquette4D Nf ↦
                plaquetteMaxShellDist hNf z₀ q = r_in + (M - k)),
              matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg₁
                (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) q)) -
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
                coarseLinkMaxShellDist z₀ ℓ = r_in + (M - k)),
              Real.log (stapledLinkKer H (matrixPlaq L) a
                (blockFibreGroupField L Nc Nf V_bg₁
                  (embedTwoShellVec L hNf z₀ r_in M k 0 p.2)) ℓ
                (carrierOnto L (V ℓ))))) := by
      funext p; dsimp only [A_fn, V_bg₁]; unfold annulusLayerCoupling; ring
    rw [hcancel]
    have hemb2_c : Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        embedTwoShellVec L hNf z₀ r_in M k p.1 p.2) := by
      unfold embedTwoShellVec embedSingleShellVec
      exact ((embedRegChartVec_laws L hNf _).1.comp continuous_fst).add
        ((embedRegChartVec_laws L hNf _).1.comp continuous_snd)
    have hU1_c := (hgrp_vec_c V_bg₁).comp hemb2_c
    have h0_c : Continuous fun _ : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        (0 : Fin (D (k + 1)) → ℝ) := continuous_const
    have hU0_c := (hgrp_vec_c V_bg₁).comp (hemb2_c.comp (h0_c.prodMk continuous_snd))
    exact ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU1_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU1_c)).sub
      ((continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        hs_c.comp ((continuous_plaquetteHolonomy4D H q).comp hU0_c))).sub
      (continuous_finsetSum _ fun ℓ _ ↦ (hker_link_c ℓ _).comp hU0_c))
  have hAy0_c : ∀ (k : ℕ) (x₀ : Fin (D k) → ℝ),
      Continuous (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) := fun k x₀ ↦ by
    have h : (fun y : Fin (D (k + 1)) → ℝ ↦ A_fn k y x₀) =
        fun y ↦ (A_fn k y x₀ - A_fn k 0 x₀) + A_fn k 0 x₀ := by funext y; ring
    rw [h]
    exact ((hAdiff_c k).comp (continuous_id.prodMk continuous_const)).add continuous_const
  let e := annulusChartEquivFlatDim L hNf z₀ r_in M
  have hFtot_c : Continuous (fun z : Fin (flatDim D M) → ℝ ↦
      regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M) a β W_bg_Λ W_out V
        (fun i ↦ z (e i))) :=
    hW_c.comp (continuous_pi fun i ↦ continuous_apply (e i))
  have hJin_c : Continuous (annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V) := by
    cases M with
    | zero =>
        have h : annulusInnerPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V =
            fun y : Fin (D 0) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in 0)
                  a β W_bg_Λ W_out V (fun i ↦ y (e i)) -
                annulusExtConst L hNf z₀ r_in 0 a β W_bg_Λ W_out V -
                annulusOuterPot L hNf z₀ r_in 0 a β W_bg_Λ W_out V y := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in 0 a β W_bg_Λ W_out V y
          dsimp only [flatHead, flatLayeredDensity] at hlay
          linarith
        rw [h]; exact (hFtot_c.sub continuous_const).sub hBout_c
    | succ m =>
        have h : annulusInnerPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V =
            fun y : Fin (D (m + 1)) → ℝ ↦
              regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in (m + 1))
                  a β W_bg_Λ W_out V
                  (fun i ↦ Fin.append y (0 : Fin (flatDim D m) → ℝ) (e i)) -
                annulusExtConst L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V -
                A_fn m y (flatHead D m 0) -
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V) m 0 0 := by
          funext y
          have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
            L hNf z₀ r_in (m + 1) a β W_bg_Λ W_out V
            (Fin.append y (0 : Fin (flatDim D m) → ℝ))
          dsimp only at hlay
          rw [flatHead_succ_append, flatLayeredDensity_succ_append] at hlay
          dsimp only [A_fn]; linarith
        rw [h]
        have happ_c : Continuous (fun y : Fin (D (m + 1)) → ℝ ↦
            Fin.append y (0 : Fin (flatDim D m) → ℝ)) :=
          (continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const)
        exact (((hFtot_c.comp happ_c).sub continuous_const).sub
          (hAy0_c m (flatHead D m 0))).sub continuous_const
  have hFlat_M_c : Continuous (flatLayeredDensity D A_fn
      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0) := by
    have h : flatLayeredDensity D A_fn
          (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) M 0 =
        fun z : Fin (flatDim D M) → ℝ ↦
          regStapledChartNegLogDensity L hNf (concentricBlockAnnulus4D z₀ r_in M)
              a β W_bg_Λ W_out V (fun i ↦ z (e i)) -
            annulusExtConst L hNf z₀ r_in M a β W_bg_Λ W_out V -
            annulusInnerPot L hNf z₀ r_in M a β W_bg_Λ W_out V (flatHead D M z) := by
      funext z
      have hlay := regStapledChartNegLogDensity_annulus_eq_flatLayered
        L hNf z₀ r_in M a β W_bg_Λ W_out V z
      dsimp only [A_fn] at hlay ⊢; linarith
    rw [h]
    exact (hFtot_c.sub continuous_const).sub (hJin_c.comp (continuous_flatHead D M))
  have hind : ∀ j : ℕ,
      Continuous (flatLayeredDensity D A_fn
        (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) →
      ∀ k < j, Continuous (fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A_fn k p.1 p.2) := by
    intro j
    induction j with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ j ih =>
        intro hFj1
        have hslice_w : Continuous (fun w : Fin (flatDim D j) → ℝ ↦
            A_fn j 0 (flatHead D j w) +
              flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) := by
          have heq : (fun w : Fin (flatDim D j) → ℝ ↦
                A_fn j 0 (flatHead D j w) +
                  flatLayeredDensity D A_fn
                    (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) =
              fun w ↦ flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) (j + 1) 0
                (Fin.append (0 : Fin (D (j + 1)) → ℝ) w) := by
            funext w; exact (flatLayeredDensity_succ_append D A_fn _ j 0 0 w).symm
          rw [heq]
          exact hFj1.comp ((continuous_append_pair _ _).comp
            (continuous_const.prodMk continuous_id))
        have hAj0_c : Continuous (fun x : Fin (D j) → ℝ ↦ A_fn j 0 x) := by
          cases j with
          | zero =>
              have heq : (fun x : Fin (D 0) → ℝ ↦ A_fn 0 0 x) =
                  fun x ↦ (A_fn 0 0 (flatHead D 0 x) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) 0 0 x) -
                    annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V x := by
                funext x; dsimp only [flatHead, flatLayeredDensity]; ring
              rw [heq]; exact hslice_w.sub hBout_c
          | succ j' =>
              let emb : (Fin (D (j' + 1)) → ℝ) → (Fin (flatDim D (j' + 1)) → ℝ) :=
                fun x ↦ Fin.append x (0 : Fin (flatDim D j') → ℝ)
              have hemb_c : Continuous emb :=
                (continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const)
              have heq : (fun x : Fin (D (j' + 1)) → ℝ ↦ A_fn (j' + 1) 0 x) =
                  fun x ↦ (A_fn (j' + 1) 0 (flatHead D (j' + 1) (emb x)) +
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V)
                      (j' + 1) 0 (emb x)) -
                    A_fn j' x (flatHead D j' 0) -
                    flatLayeredDensity D A_fn
                      (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j' 0 0 := by
                funext x; dsimp only [emb]
                rw [flatHead_succ_append, flatLayeredDensity_succ_append]; ring
              rw [heq]
              exact ((hslice_w.comp hemb_c).sub (hAy0_c j' (flatHead D j' 0))).sub
                continuous_const
        have hAj_c : Continuous (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦
            A_fn j p.1 p.2) := by
          have heq : (fun p : (Fin (D (j + 1)) → ℝ) × (Fin (D j) → ℝ) ↦ A_fn j p.1 p.2) =
              fun p ↦ (A_fn j p.1 p.2 - A_fn j 0 p.2) + A_fn j 0 p.2 := by funext p; ring
          rw [heq]; exact (hAdiff_c j).add (hAj0_c.comp continuous_snd)
        have hFj_c : Continuous (flatLayeredDensity D A_fn
            (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0) := by
          have heq : flatLayeredDensity D A_fn
                (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 =
              fun w ↦ (A_fn j 0 (flatHead D j w) +
                flatLayeredDensity D A_fn
                  (fun _ ↦ annulusOuterPot L hNf z₀ r_in M a β W_bg_Λ W_out V) j 0 w) -
                A_fn j 0 (flatHead D j w) := by funext w; ring
          rw [heq]; exact hslice_w.sub (hAj0_c.comp (continuous_flatHead D j))
        intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact hAj_c
        · exact ih hFj_c k hlt
  exact ⟨hBout_c, hJin_c, hind M hFlat_M_c⟩

private lemma annulusOuterShells4D_zero_fccr {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in m : ℕ) :
    annulusOuterShells4D z₀ r_in m 0 = annulusBlockShell4D z₀ r_in m 0 := by
  simp [annulusOuterShells4D]

private lemma annulusOuterShells4D_succ_fccr {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in m j : ℕ) :
    annulusOuterShells4D z₀ r_in m (j + 1) =
      annulusBlockShell4D z₀ r_in m (j + 1) ∪ annulusOuterShells4D z₀ r_in m j ∧
    Disjoint (annulusBlockShell4D z₀ r_in m (j + 1)) (annulusOuterShells4D z₀ r_in m j) := by
  have hpw := (concentricBlockAnnulus_biUnion_disjoint z₀ r_in m).1
  refine ⟨?_, ?_⟩
  · unfold annulusOuterShells4D
    rw [Finset.range_add_one, Finset.biUnion_insert]
  · unfold annulusOuterShells4D
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz₂
    have hne : j + 1 ≠ k := by have := Finset.mem_range.mp hk; omega
    exact Finset.disjoint_left.mp (hpw hne) hz₁ hzk

private def fatUnionSplitEquiv_fccr
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ Λ : Finset (Site4D Nc)} (hun : Λ = Λ₁ ∪ Λ₂)
    (hdisj : Disjoint Λ₁ Λ₂) :
    NonTreeIn4D Nc Nf hNf Λ ≃
      (NonTreeIn4D Nc Nf hNf Λ₁ ⊕ NonTreeIn4D Nc Nf hNf Λ₂) where
  toFun u :=
    if h1 : fineBlock4D hNf u.1.1.1 ∈ Λ₁ then
      Sum.inl ⟨u.1, h1⟩
    else
      Sum.inr ⟨u.1, by
        have hm : fineBlock4D hNf u.1.1.1 ∈ Λ₁ ∪ Λ₂ := hun ▸ u.2
        exact (Finset.mem_union.mp hm).resolve_left h1⟩
  invFun
    | Sum.inl u₁ => ⟨u₁.1, hun.symm ▸ Finset.mem_union_left Λ₂ u₁.2⟩
    | Sum.inr u₂ => ⟨u₂.1, hun.symm ▸ Finset.mem_union_right Λ₁ u₂.2⟩
  left_inv u := by dsimp only; split_ifs with h1 <;> rfl
  right_inv s := by
    cases s with
    | inl u₁ => dsimp only; rw [dite_pos_fccr u₁.2]
    | inr u₂ =>
        have hnot1 : fineBlock4D hNf u₂.1.1.1 ∉ Λ₁ :=
          Finset.disjoint_right.mp hdisj u₂.2
        dsimp only; rw [dite_neg_fccr hnot1]

private def fatOuterPairToFlatEquiv_fccr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in m : ℕ) :
    ∀ j : ℕ,
      (NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ r_in m j) × Fin (blockFibreLieDim L)) ≃
        Fin (flatDim (annulusShellDim4D L hNf z₀ r_in m) j)
  | 0 =>
      let h0 := annulusOuterShells4D_zero_fccr z₀ r_in m
      let eSub : NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ r_in m 0) ≃
          NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ r_in m 0) :=
        { toFun := fun u ↦ ⟨u.1, h0 ▸ u.2⟩
          invFun := fun u ↦ ⟨u.1, h0.symm ▸ u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      (eSub.prodCongr (Equiv.refl _)).trans
        (annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ r_in m 0))
  | j + 1 =>
      let hs := annulusOuterShells4D_succ_fccr z₀ r_in m j
      let eSplit := fatUnionSplitEquiv_fccr hNf hs.1 hs.2
      ((eSplit.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
        (((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ r_in m (j + 1))).sumCongr
          (fatOuterPairToFlatEquiv_fccr L hNf z₀ r_in m j)).trans finSumFinEquiv)

private lemma fatOuterPair_val_lt_coreBlockDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (m M : ℕ) :
    ∀ (r : ℕ)
      (u : NonTreeIn4D Nc Nf hNf (annulusOuterShells4D z₀ 0 m (M + r)))
      (s : Fin (blockFibreLieDim L)),
      M + r ≤ m →
      siteInfDist z₀ (fineBlock4D hNf u.1.1.1) + M ≤ m →
      (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m (M + r) (u, s)).val <
        coreBlockDim (annulusShellDim4D L hNf z₀ 0 m) M r
  | 0, u, s, hMm, hdist => by
      have hm_eq : siteInfDist z₀ (fineBlock4D hNf u.1.1.1) = m - M := by
        obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp u.2
        have hk_le : k ≤ M := by have := Finset.mem_range.mp hk; omega
        unfold annulusBlockShell4D at huk
        rw [ite_pos_fccr (hk_le.trans hMm)] at huk
        have hd := (Finset.mem_filter.mp huk).2
        omega
      cases M with
      | zero =>
          exact (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m 0 (u, s)).isLt
      | succ M' =>
          have hsh : fineBlock4D hNf u.1.1.1 ∈ annulusBlockShell4D z₀ 0 m (M' + 1) := by
            unfold annulusBlockShell4D
            rw [ite_pos_fccr hMm]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          change (finSumFinEquiv
            (((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 m (M' + 1))).sumCongr
              (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m M'))
              (Equiv.sumProdDistrib _ _ _
                (fatUnionSplitEquiv_fccr hNf
                  (annulusOuterShells4D_succ_fccr z₀ 0 m M').1
                  (annulusOuterShells4D_succ_fccr z₀ 0 m M').2 u, s)))).val < _
          unfold fatUnionSplitEquiv_fccr
          dsimp only [Equiv.coe_fn_mk]
          rw [dite_pos_fccr hsh]
          exact (annulusCoordPairEquiv4D L hNf
            (annulusBlockShell4D z₀ 0 m (M' + 1)) (⟨u.1, hsh⟩, s)).isLt
  | r + 1, u, s, hMm, hdist => by
      have hMm' : M + r + 1 ≤ m := by omega
      have hsh_iff : fineBlock4D hNf u.1.1.1 ∈ annulusBlockShell4D z₀ 0 m (M + r + 1) ↔
          siteInfDist z₀ (fineBlock4D hNf u.1.1.1) = m - (M + r + 1) := by
        unfold annulusBlockShell4D
        rw [ite_pos_fccr hMm']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add]
      change (finSumFinEquiv
        (((annulusCoordPairEquiv4D L hNf (annulusBlockShell4D z₀ 0 m (M + r + 1))).sumCongr
          (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m (M + r)))
          (Equiv.sumProdDistrib _ _ _
            (fatUnionSplitEquiv_fccr hNf
              (annulusOuterShells4D_succ_fccr z₀ 0 m (M + r)).1
              (annulusOuterShells4D_succ_fccr z₀ 0 m (M + r)).2 u, s)))).val <
        annulusShellDim4D L hNf z₀ 0 m (M + r + 1) +
          coreBlockDim (annulusShellDim4D L hNf z₀ 0 m) M r
      unfold fatUnionSplitEquiv_fccr
      dsimp only [Equiv.coe_fn_mk]
      by_cases htop : fineBlock4D hNf u.1.1.1 ∈ annulusBlockShell4D z₀ 0 m (M + r + 1)
      · rw [dite_pos_fccr htop]
        have hlt := (annulusCoordPairEquiv4D L hNf
          (annulusBlockShell4D z₀ 0 m (M + r + 1)) (⟨u.1, htop⟩, s)).isLt
        change (annulusCoordPairEquiv4D L hNf
          (annulusBlockShell4D z₀ 0 m (M + r + 1)) (⟨u.1, htop⟩, s)).val < _
        change _ < annulusShellDim4D L hNf z₀ 0 m (M + r + 1) at hlt
        omega
      · rw [dite_neg_fccr htop]
        have hu_rest : fineBlock4D hNf u.1.1.1 ∈ annulusOuterShells4D z₀ 0 m (M + r) := by
          have hm : fineBlock4D hNf u.1.1.1 ∈
              annulusBlockShell4D z₀ 0 m (M + r + 1) ∪ annulusOuterShells4D z₀ 0 m (M + r) :=
            (annulusOuterShells4D_succ_fccr z₀ 0 m (M + r)).1 ▸ u.2
          exact (Finset.mem_union.mp hm).resolve_left htop
        have hih := fatOuterPair_val_lt_coreBlockDim L hNf z₀ m M r ⟨u.1, hu_rest⟩ s
          (by omega) hdist
        change annulusShellDim4D L hNf z₀ 0 m (M + r + 1) +
          (fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 m (M + r) (⟨u.1, hu_rest⟩, s)).val < _
        omega

set_option smartUnfolding false in
private lemma annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (M_tot : ℕ)
    (ef : Link4D Nf) (hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hef_ann : fineBlock4D hNf ef.1 ∈ concentricBlockAnnulus4D z₀ 0 M_tot)
    (hu_out : fineBlock4D hNf ef.1 ∈ annulusOuterShells4D z₀ 0 M_tot M_tot)
    (r : Fin (blockFibreLieDim L)) :
    annulusChartEquivFlatDim L hNf z₀ 0 M_tot
        (annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 M_tot)
          (⟨⟨ef, hnt⟩, hef_ann⟩, r)) =
      fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 M_tot M_tot (⟨⟨ef, hnt⟩, hu_out⟩, r) := by
  unfold annulusChartEquivFlatDim
  dsimp only [Equiv.trans_apply]
  rw [(annulusCoordPairEquiv4D L hNf (concentricBlockAnnulus4D z₀ 0 M_tot)).symm_apply_apply]
  rfl

/-- **`FCCR2` (`embedFatCoreVec`).**
    Zero-extends a fat-core chart vector `y_core` on the core ball
    `B_core = concentricBlockAnnulus4D z₀ 0 r_core` (`r_core + 1` innermost shells of
    `B_fat = concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)`) to `Fin (blockFibreDim L Nc Nf) → ℝ`.
-/
def embedFatCoreVec
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n r_core : ℕ)
    (y_core : Fin (coalesceFatDim
      (annulusShellDim4D L hNf z₀ 0 (n + 1 + r_core)) n r_core (n + 1)) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  let M_tot := n + 1 + r_core
  let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
  let D := annulusShellDim4D L hNf z₀ 0 M_tot
  let D_fat := coalesceFatDim D n r_core
  let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
  let eqv := coalesceFatEquiv D n r_core
  embedRegChartVec L hNf Λ_ann
    (fun i ↦ Fin.append y_core (0 : Fin (flatDim D_fat n) → ℝ) (eqv.symm (e i)))

private lemma annulusInnerPot_congr_V_gen_fccr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (M_tot : ℕ) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M_tot) → G)
    (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M_tot) → G)
    (V₁ V₀ : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ M_tot → V₁ ℓ = V₀ ℓ) :
    annulusInnerPot L hNf z₀ 0 M_tot a β W_bg_Λ W_out₁ V₁ =
      annulusInnerPot L hNf z₀ 0 M_tot a β W_bg_Λ W_out₀ V₀ := by
  funext y
  rw [annulusInnerPot_indep_of_W_out_at_zero L hNf z₀ M_tot a β W_bg_Λ W_out₁ W_out₀ V₁ y]
  unfold annulusInnerPot
  dsimp only
  have hsum : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 M_tot) W_bg_Λ W_out₀))
            (embedSingleShellVec L hNf z₀ 0 M_tot M_tot y)) ℓ (carrierOnto L (V₁ ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = 0),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 M_tot) W_bg_Λ W_out₀))
            (embedSingleShellVec L hNf z₀ 0 M_tot M_tot y)) ℓ (carrierOnto L (V₀ ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hmx := (Finset.mem_filter.mp hℓ).2
      rw [hV ℓ (by omega)]
  rw [hsum]

private lemma annulusLayerCoupling_congr_V_gen_fccr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (M_tot : ℕ) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M_tot) → G)
    (V₁ V₀ : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ M_tot → V₁ ℓ = V₀ ℓ) :
    ∀ {k : ℕ}, k < M_tot →
      annulusLayerCoupling L hNf z₀ 0 M_tot a β W_bg_Λ V₁ k =
        annulusLayerCoupling L hNf z₀ 0 M_tot a β W_bg_Λ V₀ k := fun {k} hk ↦ by
  funext y x
  unfold annulusLayerCoupling
  dsimp only
  have hsum : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
          coarseLinkMaxShellDist z₀ ℓ = 0 + (M_tot - k)),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 M_tot) W_bg_Λ (fun _ ↦ 1)))
            (embedTwoShellVec L hNf z₀ 0 M_tot k y x)) ℓ (carrierOnto L (V₁ ℓ)))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦
          coarseLinkMaxShellDist z₀ ℓ = 0 + (M_tot - k)),
        Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a
          (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf (concentricBlockAnnulus4D z₀ 0 M_tot) W_bg_Λ (fun _ ↦ 1)))
            (embedTwoShellVec L hNf z₀ 0 M_tot k y x)) ℓ (carrierOnto L (V₀ ℓ))) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hmx := (Finset.mem_filter.mp hℓ).2
      rw [hV ℓ (by omega)]
  rw [hsum]

private lemma flatLayeredDensity_congr_A_fccr {D : ℕ → ℕ}
    {A₁ A₂ : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) :
    ∀ (j : ℕ), (∀ k < j, A₁ k = A₂ k) → ∀ z : Fin (flatDim D j) → ℝ,
      flatLayeredDensity D A₁ B j t z = flatLayeredDensity D A₂ B j t z
  | 0, _, _ => rfl
  | j + 1, hA, z => by
      change A₁ j _ _ + flatLayeredDensity D A₁ B j t (flatTail D j z) =
        A₂ j _ _ + flatLayeredDensity D A₂ B j t (flatTail D j z)
      rw [hA j (Nat.lt_succ_self j),
        flatLayeredDensity_congr_A_fccr B t j (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))]

/-- **`FCCR2` (`concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le`).**
    Fat-centre two-coarse-field and two-exterior lattice ball response on
    `B_fat = concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)`: for any core radius `r_core : ℕ`,
    cushion shell count `n : ℕ`, and `L_G`-Lipschitz fat-core pickup `G_core`, the two regional
    chart `boxProbExpect` means at `(W_out₁, V₁)` and `(W_out₀, V₀)` (agreeing on
    `coarseLinkMaxShellDist z₀ ℓ ≤ n + 1 + r_core`) differ by at most
    `L_G * chainSlopeConst κ ℓ_c lam n / κ` with zero loss in `κ`, `ℓ_c`, or `lam`. -/
theorem concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) → G)
        (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) → G)
        (V₁ V₀ : Link4D Nc → G),
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≤ n + 1 + r_core → V₁ ℓ = V₀ ℓ) →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ W_out₁)) ℓ η σ)⁻¹ *
              carrierOnto L (V₁ ℓ)).1.1) - 1) ≤ 2 * r_align ∧
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ W_out₀)) ℓ η σ)⁻¹ *
              carrierOnto L (V₀ ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let M_tot := n + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D_fat := coalesceFatDim D n r_core
        let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
        let eqv := coalesceFatEquiv D n r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        ∀ {G_core : (Fin (D_fat (n + 1)) → ℝ) → ℝ} {L_G : ℝ},
          0 ≤ L_G →
          Continuous G_core →
          (∀ y y' : Fin (D_fat (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
            (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            |G_core y - G_core y'| ≤
              L_G * Real.sqrt (∑ j : Fin (D_fat (n + 1)), (y j - y' j) ^ 2)) →
          |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ V₁)
              (fun x_Λ ↦ G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))) -
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ V₀)
              (fun x_Λ ↦ G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))))| ≤
            L_G * chainSlopeConst κ ℓ_c lam n / κ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n r_core a_ker β r_sf r_plaq r_align W_bg_Λ W_out₁ W_out₀ V₁ V₀ hV
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    M_tot Λ_ann D D_fat e eqv κ ℓ_c lam G_core L_G hLG hG_c hG_lip
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW1_c, hW1_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₁ V₁
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₁ (Set.mem_insert _ _))
    (fun ℓ hℓ η hη σ ↦ (halign_act ℓ hℓ η hη σ).1) hr_cap
  obtain ⟨_, hW0_c, hW0_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out₀ V₀
    ha_pos ha_max hβ hrsf_pos.le hrplaq hralign hrm_le
    (hplaq_col W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (fun ℓ hℓ η hη σ ↦ (halign_act ℓ hℓ η hη σ).2) hr_cap
  obtain ⟨hB1_c, _, _⟩ := annulusComponents_continuous_fccr L hNf z₀ 0 M_tot
    (a_ker * β) β W_bg_Λ W_out₁ V₁ hW1_c
  obtain ⟨hB0_c, hJ0_c, hA_c⟩ := annulusComponents_continuous_fccr L hNf z₀ 0 M_tot
    (a_ker * β) β W_bg_Λ W_out₀ V₀ hW0_c
  set J := annulusInnerPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out₀ V₀
  set A := annulusLayerCoupling L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ V₀
  set B₁ := annulusOuterPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out₁ V₁
  set B₀ := annulusOuterPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out₀ V₀
  have hJ1_eq : annulusInnerPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out₁ V₁ = J :=
    annulusInnerPot_congr_V_gen_fccr L hNf z₀ M_tot (a_ker * β) β W_bg_Λ W_out₁ W_out₀ V₁ V₀ hV
  have hflat_eq_A : ∀ (B_fn : (Fin (D 0) → ℝ) → ℝ) (z : Fin (flatDim D M_tot) → ℝ),
      flatLayeredDensity D (annulusLayerCoupling L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ V₁)
        (fun _ ↦ B_fn) M_tot 0 z =
      flatLayeredDensity D A (fun _ ↦ B_fn) M_tot 0 z :=
    fun B_fn z ↦ flatLayeredDensity_congr_A_fccr (fun _ ↦ B_fn) 0 M_tot
      (fun _ hk ↦ annulusLayerCoupling_congr_V_gen_fccr L hNf z₀ M_tot (a_ker * β) β
        W_bg_Λ V₁ V₀ hV hk) z
  have hflat1 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₁) 0 M_tot J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW1_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out₁ V₁ (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out₁ V₁ z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out₁ V₁ z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D M_tot), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hJ1_eq, hflat_eq_A B₁, hflat_eq_A B₁, hflat_eq_A B₁, hnorm_e] at h1
    linarith
  have hflat0 : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B₀) 0 M_tot J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW0_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out₀ V₀ (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out₀ V₀ z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out₀ V₀ z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D M_tot), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1
    linarith
  have hX : ∀ k < n + 1, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 M_tot
      ha_nn hβ hralign W_bg_Λ V₀ (by omega) (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap
      y y' hy hy' x x' hx hx'
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rw [h2]; unfold coarseLinkMaxShellDist at hmx
            simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
          rw [dite_pos_fccr hm_e, dite_pos_fccr hm_e]
        · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]) hη σ
    rw [hhol_eq]
    exact (halign_act ℓ hact_mem η hη σ).2
  have hB_diff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i, (x i - y i) ^ 2) := fun x y hx hy ↦ by
    have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
      hrm_le.trans (hr_0_100.trans (by norm_num))
    have hb1 := annulusOuterPot_single_lip_le L hNf z₀ 0 M_tot (a := a_ker * β)
      hβ hr16 W_bg_Λ W_out₁ V₁ x y hx hy
    have hb0 := annulusOuterPot_single_lip_le L hNf z₀ 0 M_tot (a := a_ker * β)
      hβ hr16 W_bg_Λ W_out₀ V₀ x y hx hy
    rw [abs_of_nonneg ha_nn] at hb1 hb0
    have hord : (B₁ x - B₀ x) - (B₁ y - B₀ y) = (B₁ x - B₁ y) - (B₀ x - B₀ y) := by ring
    rw [hord]
    exact (abs_sub _ _).trans ((add_le_add hb1 hb0).trans_eq (by dsimp [lam]; ring))
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))) :=
    hG_c.comp ((continuous_flatHead D_fat (n + 1)).comp
      (continuous_pi fun idx ↦ continuous_apply (e.symm (eqv idx))))
  have hrw1 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 M_tot hrsf_pos
    (a_ker * β) β W_bg_Λ W_out₁ V₁ hW1_c hφ_c
  have hrw0 := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 M_tot hrsf_pos
    (a_ker * β) β W_bg_Λ W_out₀ V₀ hW0_c hφ_c
  dsimp only at hrw1 hrw0
  have hcomp_e : (fun z : Fin (flatDim D M_tot) → ℝ ↦
      G_core (flatHead D_fat (n + 1) (fun idx ↦ z (e (e.symm (eqv idx)))))) =
      fun z ↦ G_core (flatHead D_fat (n + 1) (fun idx ↦ z (eqv idx))) := by
    funext z; congr 2; funext idx; rw [e.apply_symm_apply]
  have hdens1_eq : (fun z : Fin (flatDim D M_tot) → ℝ ↦
        annulusInnerPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out₁ V₁
            (flatHead D M_tot z) +
          flatLayeredDensity D
            (annulusLayerCoupling L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ V₁)
            (fun _ ↦ B₁) M_tot 0 z) =
      fun z ↦ J (flatHead D M_tot z) +
        flatLayeredDensity D A (fun _ ↦ B₁) M_tot 0 z := by
    funext z; rw [hJ1_eq, hflat_eq_A B₁ z]
  rw [hdens1_eq, hcomp_e] at hrw1
  rw [hcomp_e] at hrw0
  rw [hrw1, hrw0]
  exact flatLayered_fatCore_twoOuter_lipschitz_mean_sub_le
    hlt hκ_pos hℓ_nn hlam_nn hLG n r_core hA_c hX hB0_c hB1_c hB_diff
    hflat0 hflat1 hJ0_c hG_c hG_lip

/-- **`FCCR2` (`concentricFatBall_outerShellCondMean_mgf_and_betaFree_slope`).**
    Outer-shell-conditioned fat-core pickup expectation identity, `β`-free/`D 0`-free/`r_sf`-free
    slope ceiling, and Maurey + Root-889 (`LSQ4`) centred-square exponential moments on the fat
    concentric lattice ball `concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)`. -/
theorem concentricFatBall_outerShellCondMean_mgf_and_betaFree_slope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)) → G)
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)) W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 2 + r_core)) W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        let M_tot := n + 2 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D_fat := coalesceFatDim D (n + 1) r_core
        let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
        let eqv := coalesceFatEquiv D (n + 1) r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let J := annulusInnerPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out V
        let A := annulusLayerCoupling L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ V
        let B := annulusOuterPot L hNf z₀ 0 M_tot (a_ker * β) β W_bg_Λ W_out V
        let J_fat : (Fin (D_fat (n + 2)) → ℝ) → ℝ :=
          fun y ↦ coalesceFatInnerPot D A (n + 1) r_core J
            (fun i ↦ y (Fin.cast (coalesceFatDim_head D (n + 1) r_core).symm i))
        let A_fat := coalesceFatCoupling D A (n + 1) r_core
        let W_marg := outerShellMarginalNegLog D_fat (-r_sf) r_sf A_fat (fun _ ↦ B) 0 (n + 1) J_fat
        ∀ {G_core : (Fin (D_fat (n + 2)) → ℝ) → ℝ} {L_G : ℝ},
          0 ≤ L_G →
          Continuous G_core →
          (∀ y y' : Fin (D_fat (n + 2)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
            (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            |G_core y - G_core y'| ≤
              L_G * Real.sqrt (∑ j : Fin (D_fat (n + 2)), (y j - y' j) ^ 2)) →
          let μ_in := outerShellCondMean D_fat (-r_sf) r_sf A_fat (n + 1) J_fat G_core
          let L_eff := L_G * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ
          boxProbExpect (D 0) (-r_sf) r_sf W_marg μ_in =
            boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
              (fun x_Λ ↦ G_core (flatHead D_fat (n + 2) (fun idx ↦ x_Λ (e.symm (eqv idx))))) ∧
          L_eff ≤
            L_G *
              ((54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) /
                ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker)) ^ 2 *
              Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) ∧
          (∀ s : ℝ,
            boxProbExpect (D 0) (-r_sf) r_sf W_marg
                (fun x₀ ↦ Real.exp (s * (μ_in x₀ -
                  boxProbExpect (D 0) (-r_sf) r_sf W_marg μ_in))) ≤
              Real.exp (L_eff ^ 2 * s ^ 2 / κ)) ∧
          (∀ {u : ℝ}, 0 ≤ u → 8 * L_eff ^ 2 * u ≤ κ →
            boxProbExpect (D 0) (-r_sf) r_sf W_marg
                (fun x₀ ↦ Real.exp (u * (μ_in x₀ -
                  boxProbExpect (D 0) (-r_sf) r_sf W_marg μ_in) ^ 2)) ≤
              Real.exp (2 * u * (L_eff ^ 2 / κ))) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n r_core a_ker β r_sf r_plaq r_align W_bg_Λ W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    M_tot Λ_ann D D_fat e eqv κ ℓ_c J A B J_fat A_fat W_marg G_core L_G hLG hG_c hG_lip μ_in L_eff
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ.le
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hκ_pos, hW_c, hW_sc⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out V
    ha_pos ha_max hβ.le hrsf_pos.le hrplaq hralign hrm_le hplaq_col halign_act hr_cap
  obtain ⟨hB_c, hJ_c, hA_c⟩ := annulusComponents_continuous_fccr L hNf z₀ 0 M_tot
    (a_ker * β) β W_bg_Λ W_out V hW_c
  have hflat : FlatChainConvex D (-r_sf) r_sf κ A (fun _ ↦ B) 0 M_tot J := by
    intro z₁ z₂ hz₁ hz₂
    have h1 := hW_sc (fun i ↦ z₁ (e i)) (fun i ↦ z₂ (e i))
      (fun i ↦ hz₁ (e i)) (fun i ↦ hz₂ (e i))
    have hmid_e : (fun i ↦ (z₁ (e i) + z₂ (e i)) / 2) =
        fun i ↦ ((fun j ↦ (z₁ j + z₂ j) / 2) (e i)) := rfl
    rw [hmid_e,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out V (fun j ↦ (z₁ j + z₂ j) / 2),
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out V z₁,
      regStapledChartNegLogDensity_annulus_eq_flatLayered L hNf z₀ 0 M_tot (a_ker * β) β
        W_bg_Λ W_out V z₂] at h1
    have hnorm_e : (∑ i : Fin (regBlockFibreDim L hNf Λ_ann), (z₁ (e i) - z₂ (e i)) ^ 2) =
        ∑ j : Fin (flatDim D M_tot), (z₁ j - z₂ j) ^ 2 :=
      Equiv.sum_comp e (fun j ↦ (z₁ j - z₂ j) ^ 2)
    rw [hnorm_e] at h1
    linarith
  have hX : ∀ k < n + 2, ∀ y y' : Fin (D (k + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) → (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
      ∀ x x' : Fin (D k) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ_c * Real.sqrt (∑ j, (y' j - y j) ^ 2) * Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
    intro k hk y y' hy hy' x x' hx hx'
    refine annulusLayerCoupling_cleanCollar_crossLip_le L hNf z₀ 0 M_tot
      ha_nn hβ.le hralign W_bg_Λ V (by omega) (fun ℓ hmx η hη σ ↦ ?_) hcollar_cap
      y y' hy hy' x x' hx hx'
    have h1_in : ℓ.1 ∈ Λ_ann := by
      unfold coarseLinkMaxShellDist at hmx
      simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hact_mem : ℓ ∈ regActiveCoarseLinks Nc Λ_ann := by
      simp [regActiveCoarseLinks, h1_in]
    have hhol_eq : stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))) ℓ η σ =
        stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)) ℓ η σ :=
      stapledPathHolonomy_congr_pair hNf ℓ (fun e_f he ↦ by
        have hm_e : fineBlock4D hNf e_f.1 ∈ Λ_ann := by
          rcases he with h1 | h2
          · rwa [h1]
          · rw [h2]; unfold coarseLinkMaxShellDist at hmx
            simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : e_f ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
          rw [dite_pos_fccr hm_e, dite_pos_fccr hm_e]
        · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]) hη σ
    rw [hhol_eq]
    exact halign_act ℓ hact_mem η hη σ
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le
    positivity
  obtain ⟨htow_flat, _, _, hmgf1, hmgf2⟩ := fatCore_outerShellCondMean_lipschitz_and_sq_mgf
    (D := D) (A := A) (B := fun _ ↦ B) (t := 0) hlt hκ_pos hℓ_nn hLG n r_core
    hB_c hA_c hX hJ_c hflat hG_c hG_lip
  have hφ_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
      G_core (flatHead D_fat (n + 2) (fun idx ↦ x_Λ (e.symm (eqv idx))))) :=
    hG_c.comp ((continuous_flatHead D_fat (n + 2)).comp
      (continuous_pi fun idx ↦ continuous_apply (e.symm (eqv idx))))
  have hrw := boxProbExpect_annulus_eq_flatLayered L hNf z₀ 0 M_tot hrsf_pos
    (a_ker * β) β W_bg_Λ W_out V hW_c hφ_c
  dsimp only at hrw
  have hcomp_e : (fun z : Fin (flatDim D M_tot) → ℝ ↦
      G_core (flatHead D_fat (n + 2) (fun idx ↦ z (e (e.symm (eqv idx)))))) =
      fun z ↦ G_core (flatHead D_fat (n + 2) (fun idx ↦ z (eqv idx))) := by
    funext z; congr 2; funext idx; rw [e.apply_symm_apply]
  rw [hcomp_e] at hrw
  have hLeff_le : L_eff ≤
      L_G *
        ((54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) /
          ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker)) ^ 2 *
        Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := by
    obtain ⟨_, _, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
    have hc_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    set Cℓ : ℝ := 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
    set Cκ : ℝ := (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker
    have hCℓ_nn : 0 ≤ Cℓ := by
      have hc := (cleanStapledKerCrossConst_pos L).le; positivity
    have hCκ_pos : 0 < Cκ := by positivity
    have hCκβ_pos : 0 < Cκ * β := mul_pos hCκ_pos hβ
    have hℓ_eq : ℓ_c = Cℓ * β := by
      dsimp only [ℓ_c]; unfold annulusCleanCrossConst; dsimp only [Cℓ]; ring
    have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hκ_ge : Cκ * β ≤ κ := by
      dsimp only [κ, Cκ]; unfold kappaStapledChart; linarith
    have hqn : (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n ≤ annulusCleanContractionRatio L a_ker ^ n :=
      pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (hq_le (β := β) hβ.le) n
    have hsq := Real.sqrt_le_sqrt hqn
    dsimp only [L_eff]
    unfold chainSlopeConst
    have hnum_nn : 0 ≤ L_G * ℓ_c * (ℓ_c * 1) := by positivity
    have hpre : L_G * ℓ_c * (ℓ_c * 1 / κ) / κ ≤ L_G * (Cℓ / Cκ) ^ 2 := by
      have ha : L_G * ℓ_c * (ℓ_c * 1 / κ) / κ = (L_G * ℓ_c * (ℓ_c * 1)) / κ / κ := by ring
      rw [ha]
      have hb1 : (L_G * ℓ_c * (ℓ_c * 1)) / κ ≤ (L_G * ℓ_c * (ℓ_c * 1)) / (Cκ * β) :=
        div_le_div_of_nonneg_left hnum_nn hCκβ_pos hκ_ge
      have hb2 : (L_G * ℓ_c * (ℓ_c * 1)) / κ / κ ≤ (L_G * ℓ_c * (ℓ_c * 1)) / κ / (Cκ * β) :=
        div_le_div_of_nonneg_left (div_nonneg hnum_nn hκ_pos.le) hCκβ_pos hκ_ge
      have hb3 := hb2.trans (div_le_div_of_nonneg_right hb1 hCκβ_pos.le)
      have heq : (L_G * ℓ_c * (ℓ_c * 1)) / (Cκ * β) / (Cκ * β) = L_G * (Cℓ / Cκ) ^ 2 := by
        rw [hℓ_eq]; field_simp [hβ.ne', hCκ_pos.ne']
      linarith
    calc L_G * ℓ_c * (ℓ_c * 1 / κ * Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n)) / κ
        = (L_G * ℓ_c * (ℓ_c * 1 / κ) / κ) *
            Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)) ^ n) := by ring
      _ ≤ (L_G * (Cℓ / Cκ) ^ 2) * Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) :=
          mul_le_mul hpre hsq (Real.sqrt_nonneg _) (by positivity)
  exact ⟨htow_flat.trans hrw.symm, hLeff_le, hmgf1, hmgf2⟩

/-- **`FCCR2` (`concentricFatBall_stepSetCondExpect_centred_le`).**
    Root 910 (`CCB2`) lifted to arbitrary core radius `r_core : ℕ` on the fat concentric ball
    `B_fat = concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)`: for every continuous
    intra-block-gauge-invariant pickup `Ψ_in` localized on the core ball
    `B_core = { z | siteInfDist z₀ z ≤ r_core }` and `L_G`-Lipschitz along `embedFatCoreVec`,
    both the 4-function bilinear `stepSetIntegral` inequality and the pointwise centred
    `stepSetCondExpect` bound hold with `ε = L_G * chainSlopeConst κ ℓ_c lam n / κ`. -/
theorem concentricFatBall_stepSetCondExpect_centred_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) → G)
        (Λ_buf Λ_rest : Finset (Site4D Nc))
        (K : Set (NonTreeIn4D Nc Nf hNf Λ_buf → G))
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ),
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) Λ_buf →
        MeasurableSet K →
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core) ∪ Λ_buf) → G,
          ∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ
                (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core))
                  Λ_buf b W))) p).1.1 - 1) ≤ 2 * r_plaq) →
        (∀ b ∈ K, ∀ W : NonTreeOut4D Nc Nf hNf
            (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core) ∪ Λ_buf) → G,
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core)) W_bg_Λ
                  (regGlueOut hNf (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core))
                    Λ_buf b W))) ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        Disjoint (concentricBlockAnnulus4D z₀ 0 (n + 1 + r_core) ∪ Λ_buf) Λ_rest →
        (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        let M_tot := n + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D_fat := coalesceFatDim D n r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε := L_G * chainSlopeConst κ ℓ_c lam n / κ
        let F₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        let G₁ : (Link4D Nf → G) → ℝ := fun U ↦
          (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
        (∀ y y' : Fin (D_fat (n + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ n r_core y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ n r_core y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (D_fat (n + 1)), (y j - y' j) ^ 2)) →
        (∀ U U₀ : Link4D Nf → G,
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ ≤
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U +
            ε * (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
              stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U)) ∧
        (∀ U₀ : Link4D Nf → G,
          0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ →
          ∀ U : Link4D Nf → G,
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                  (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U -
                stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ /
                  stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
                  stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U| ≤
              ε * stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hfat_box⟩ :=
    concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ n r_core a_ker β r_sf r_plaq r_align BΨ L_G
    W_bg_Λ Λ_buf Λ_rest K Vc Ψ_in
    hdisj hK_m ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hK_plaq hK_align hΨ_c hLG hΨ_bd hΨ_loc hdisj2 hΨ_inv
    M_tot Λ_ann D D_fat κ ℓ_c lam ε F₁ G₁ hΨ_lip
  have hlt : -r_sf < r_sf := by linarith
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  obtain ⟨hGreg_m, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ_ann (a_ker * β) β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hΦ_c : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
      Continuous (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc) :=
    fun W ↦ (hZbox_props W Vc).2
  have hc_pos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
  let eqv := coalesceFatEquiv D n r_core
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
  let G_core : (Fin (D_fat (n + 1)) → ℝ) → ℝ := fun y ↦
    Ψ_in (blockFibreGroupField L Nc Nf V_bg₀ (embedFatCoreVec L hNf z₀ n r_core y))
  have hGcore_c : Continuous G_core := by
    dsimp only [G_core]; unfold embedFatCoreVec
    have hbf_c : Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_fccr he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_fccr he]; exact continuous_const
    have happ_c : Continuous (fun y : Fin (D_fat (n + 1)) → ℝ ↦
        fun i : Fin (regBlockFibreDim L hNf Λ_ann) ↦
          Fin.append y (0 : Fin (flatDim D_fat n) → ℝ) (eqv.symm (e i))) :=
      continuous_pi fun i ↦ (continuous_apply _).comp
        ((continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const))
    exact hΨ_c.comp (hbf_c.comp ((embedRegChartVec_laws L hNf Λ_ann).1.comp happ_c))
  have hΨ_eq_Gcore : ∀ (W_out : NonTreeOut4D Nc Nf hNf Λ_ann → G)
      (x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ),
      Ψ_in (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
          (embedRegChartVec L hNf Λ_ann x_Λ)) =
        G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) :=
    fun W_out x_Λ ↦ by
      refine hΨ_loc fun ef hef_core ↦ ?_
      have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := by
        simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef =
          V_bg₀ ef := by
        dsimp only [V_bg₀]
        unfold nonTreeBgToGroupField extendTreeOne patchNonTree
        by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
          rw [dite_pos_fccr hef_ann, dite_pos_fccr hef_ann]
        · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]
      by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
          embedFatCoreVec
        rw [dite_pos_fccr hnt, dite_pos_fccr hnt, hbg_ef,
          coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
          coordBlockSlice_embedRegChartVec_in L hNf Λ_ann _ ⟨ef, hnt⟩ hef_ann]
        congr 3; funext r
        let u_ann : NonTreeIn4D Nc Nf hNf Λ_ann := ⟨⟨ef, hnt⟩, hef_ann⟩
        change x_Λ (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
          Fin.append (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))
            (0 : Fin (flatDim D_fat n) → ℝ)
            (eqv.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))))
        have hu_out : fineBlock4D hNf ef.1 ∈ annulusOuterShells4D z₀ 0 M_tot M_tot :=
          (concentricBlockAnnulus_biUnion_disjoint z₀ 0 M_tot).2.symm ▸ hef_ann
        have he_def : e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
            fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 M_tot M_tot (⟨⟨ef, hnt⟩, hu_out⟩, r) :=
          annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr L hNf z₀ M_tot
            ef hnt hef_ann hu_out r
        have hval_lt : (eqv.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))).val <
            D_fat (n + 1) := by
          change (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))).val < D_fat (n + 1)
          dsimp only [D_fat]
          rw [he_def, coalesceFatDim_head]
          exact fatOuterPair_val_lt_coreBlockDim L hNf z₀ M_tot (n + 1) r_core
            ⟨⟨ef, hnt⟩, hu_out⟩ r le_rfl (by dsimp [M_tot]; omega)
        set idx0 := eqv.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))
        have hidx_eq : idx0 = Fin.castAdd (flatDim D_fat n) ⟨idx0.val, hval_lt⟩ := Fin.ext rfl
        rw [hidx_eq, Fin.append_left]
        change _ = x_Λ (e.symm (eqv (Fin.castAdd (flatDim D_fat n) ⟨idx0.val, hval_lt⟩)))
        rw [← hidx_eq, eqv.apply_symm_apply, e.symm_apply_apply]
      · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
        rw [dite_neg_fccr hnt, dite_neg_fccr hnt, hbg_ef]
  have hball_bilin : ∀ (W_out₁ W_out₀ : NonTreeOut4D Nc Nf hNf Λ_ann → G),
      (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
        ∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ_ann →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
      (∀ W_out ∈ ({W_out₁, W_out₀} : Set _),
        ∀ ℓ ∈ regActiveCoarseLinks Nc Λ_ann,
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (Vc ℓ)).1.1) - 1) ≤ 2 * r_align) →
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun U ↦ Ψ_in (fun ef ↦ carrierOnto L (U ef))) Vc W_out₁ *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) Vc W_out₀ ≤
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun U ↦ Ψ_in (fun ef ↦ carrierOnto L (U ef)) + ε) Vc W_out₀ *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) Vc W_out₁ := by
    intro W_out₁ W_out₀ hpl_col hal_act
    have hTΨ : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun U ↦ Ψ_in (fun ef ↦ carrierOnto L (U ef))) Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦
                Ψ_in (blockFibreGroupField L Nc Nf
                  (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                  (embedRegChartVec L hNf Λ_ann x_Λ)) *
                Real.exp
                  (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
      fun W ↦ regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
        hr_lt_chart W Vc hΨ_c
    have hTε : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun U ↦ Ψ_in (fun ef ↦ carrierOnto L (U ef)) + ε) Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦
                (Ψ_in (blockFibreGroupField L Nc Nf
                  (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
                  (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) *
                Real.exp
                  (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
      fun W ↦ regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
        hr_lt_chart W Vc (Ψ := fun U_H ↦ Ψ_in U_H + ε) (hΨ_c.add continuous_const)
    have hT1 : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β
            ((regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
              fun _ ↦ (1 : ℝ)) Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ_ann) *
            boxIterIntegral (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
              (fun x_Λ ↦ Real.exp
                (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) :=
      fun W ↦ by
        have h := regTreeGauge_chartEvent_numerator_eq L hNf Λ_ann (a_ker * β) β W_bg_Λ hrsf_pos
          hr_lt_chart W Vc (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
        have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦ (1 : ℝ) * Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ)) =
            fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W Vc x_Λ) := by
          funext x_Λ; rw [one_mul]
        rwa [hfun] at h
    rw [hTΨ W_out₁, hT1 W_out₀, hTε W_out₀, hT1 W_out₁]
    have hfn : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
          Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
            (embedRegChartVec L hNf Λ_ann x_Λ))) =
        fun x_Λ ↦ G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx)))) :=
      fun W ↦ funext (hΨ_eq_Gcore W)
    have hhead_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
        G_core (flatHead D_fat (n + 1) (fun idx ↦ x_Λ (e.symm (eqv idx))))) :=
      hGcore_c.comp ((continuous_flatHead D_fat (n + 1)).comp
        (continuous_pi fun idx ↦ continuous_apply (e.symm (eqv idx))))
    have hΨdec_c : ∀ W : NonTreeOut4D Nc Nf hNf Λ_ann → G,
        Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf Λ_ann) → ℝ ↦
          Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W))
            (embedRegChartVec L hNf Λ_ann x_Λ))) := fun W ↦ by
      rw [hfn W]; exact hhead_c
    have hm : |boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
            (embedRegChartVec L hNf Λ_ann x_Λ))) -
        boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ)))| ≤ ε := by
      rw [hfn W_out₁, hfn W_out₀]
      exact hfat_box hNf z₀ n r_core W_bg_Λ W_out₁ W_out₀ Vc Vc (fun _ _ ↦ rfl)
        ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hpl_col
        (fun ℓ hℓ η hη σ ↦ ⟨hal_act W_out₁ (Set.mem_insert _ _) ℓ hℓ η hη σ,
          hal_act W_out₀ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ℓ hℓ η hη σ⟩)
        hLG hGcore_c hΨ_lip
    have hadd : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) =
        boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ))) + ε := by
      have h1 := boxProbExpect_add (a := -r_sf) (b := r_sf)
        (W := regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
        (φ := fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ)))
        (ψ := fun _ ↦ ε) (hΦ_c W_out₀) (hΨdec_c W_out₀) continuous_const
      rwa [boxProbExpect_const hlt (hΦ_c W_out₀) ε] at h1
    have hR : boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₁ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₁))
            (embedRegChartVec L hNf Λ_ann x_Λ))) ≤
        boxProbExpect (regBlockFibreDim L hNf Λ_ann) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out₀ Vc)
          (fun x_Λ ↦ Ψ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out₀))
            (embedRegChartVec L hNf Λ_ann x_Λ)) + ε) := by
      rw [hadd]; linarith [(abs_le.mp hm).2]
    unfold boxProbExpect at hR
    have hN₁_pos := boxPartition_pos hlt (hΦ_c W_out₁)
    have hN₀_pos := boxPartition_pos hlt (hΦ_c W_out₀)
    have h1 := (div_le_div_iff₀ hN₁_pos hN₀_pos).mp hR
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_pos.le hc_pos.le)
    linarith
  -- Buffer & superset enlargement (matching Root 910 `CCB2`)
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    charPlaq_conj G L.carrier.rep
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hΨU_c : Continuous (fun U' : Link4D Nf → G ↦ Ψ_in (fun ef ↦ carrierOnto L (U' ef))) :=
    hΨ_c.comp (continuous_pi fun ef ↦ (continuous_carrierOnto L).comp (continuous_apply ef))
  let fΨ : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
      (fun U' ↦ Ψ_in (fun ef ↦ carrierOnto L (U' ef)))
  let fε : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator
      (fun U' ↦ Ψ_in (fun ef ↦ carrierOnto L (U' ef)) + ε)
  let f1 : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
  have hfΨ_m : Measurable fΨ := hΨU_c.measurable.indicator hGreg_m
  have hfε_m : Measurable fε := (hΨU_c.add continuous_const).measurable.indicator hGreg_m
  have hf1_m : Measurable f1 := measurable_const.indicator hGreg_m
  have hκ_m : Measurable (fun U : Link4D Nf → G ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
    (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
  have hind_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |(regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h U| ≤ B :=
    fun h B hB hh U ↦ by
      by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
      · rw [Set.indicator_of_mem hU]; exact hh U
      · rw [Set.indicator_of_notMem hU, abs_zero]; exact hB
  have hfΨ_b : ∀ U, |fΨ U| ≤ BΨ := hind_b _ BΨ hB0 (fun _ ↦ hΨ_bd _)
  have hfε_b : ∀ U, |fε U| ≤ BΨ + |ε| := hind_b _ (BΨ + |ε|) (add_nonneg hB0 (abs_nonneg _))
    (fun U' ↦ by
      have h1 := abs_le.mp (hΨ_bd (fun ef ↦ carrierOnto L (U' ef)))
      exact abs_le.mpr ⟨by linarith [neg_abs_le ε], by linarith [le_abs_self ε]⟩)
  have hf1_b : ∀ U, |f1 U| ≤ 1 := hind_b _ 1 zero_le_one (fun _ ↦ le_of_eq abs_one)
  have hκ_b : ∀ U : Link4D Nf → G,
      |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1 := fun U ↦ by
    by_cases hU : bufferValuesOf hNf Λ_buf U ∈ K
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]; exact zero_le_one
  have hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ K.indicator (fun _ ↦ (1 : ℝ)) b :=
    fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b
  have hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ_ann → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (V : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf
          (extendTreeOne (patchNonTree hNf Λ_ann W_B (regGlueOut hNf Λ_ann Λ_buf b V)))) =
        K.indicator (fun _ ↦ (1 : ℝ)) b := fun W_B b V ↦ by
    rw [bufferValuesOf_extendTreeOne_patchNonTree_regGlueOut G hNf Λ_ann Λ_buf hdisj W_B b V]
  have hmemK : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G,
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → b ∈ K := fun b hb ↦ by
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hb
    exact lt_irrefl _ hb
  have hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → 0 < K.indicator (fun _ ↦ (1 : ℝ)) b' →
      ∀ (V V' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fΨ Vc
            (regGlueOut hNf Λ_ann Λ_buf b V) *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
            (regGlueOut hNf Λ_ann Λ_buf b' V') ≤
        regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β fε Vc
            (regGlueOut hNf Λ_ann Λ_buf b' V') *
          regTreeGaugeIntegral G hNf Λ_ann L.carrier.wilsonPlaq (a_ker * β) β f1 Vc
            (regGlueOut hNf Λ_ann Λ_buf b V) := by
    intro b b' hb hb' V V'
    have hbK := hmemK b hb
    have hbK' := hmemK b' hb'
    refine hball_bilin (regGlueOut hNf Λ_ann Λ_buf b V) (regGlueOut hNf Λ_ann Λ_buf b' V') ?_ ?_
    · intro W_out hW p hp
      rcases hW with h | h
      · rw [h]; exact hK_plaq b hbK V p hp
      · rw [Set.mem_singleton_iff.mp h]; exact hK_plaq b' hbK' V' p hp
    · intro W_out hW ℓ hℓ η hη σ
      rcases hW with h | h
      · rw [h]; exact hK_align b hbK V ℓ hℓ η hη σ
      · rw [Set.mem_singleton_iff.mp h]; exact hK_align b' hbK' V' ℓ hℓ η hη σ
  have hA : ∀ W W' : NonTreeOut4D Nc Nf hNf (Λ_ann ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W *
          regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W' ≤
        regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W' *
          regTreeGaugeIntegral G hNf (Λ_ann ∪ Λ_buf) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) Vc W :=
    fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf Λ_ann Λ_buf hdisj hs_c
      (a_ker * β) β hfΨ_m hf1_m hfε_m hf1_m hκ_m hfΨ_b hf1_b hfε_b hf1_b hκ_b
      (K.indicator (fun _ ↦ (1 : ℝ))) hκ0 hκ_eq Vc hfour W W'
  have hprod_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ B :=
    fun h B hB hh U ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hh U) (hκ_b U) (abs_nonneg _) hB).trans_eq (mul_one B)
  have hBε0 : 0 ≤ BΨ + |ε| := add_nonneg hB0 (abs_nonneg _)
  have hBstep : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
            (fun U ↦ fΨ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' ≤
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W :=
    fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf (Λ_ann ∪ Λ_buf) Λ_rest hdisj2 hs_c
      (a_ker * β) β (κh := fun _ ↦ (1 : ℝ)) (hfΨ_m.mul hκ_m) (hf1_m.mul hκ_m)
      (hfε_m.mul hκ_m) (hf1_m.mul hκ_m) measurable_const
      (hprod_b fΨ BΨ hB0 hfΨ_b) (hprod_b f1 1 zero_le_one hf1_b)
      (hprod_b fε (BΨ + |ε|) hBε0 hfε_b) (hprod_b f1 1 zero_le_one hf1_b)
      (Bκ := 1) (fun _ ↦ le_of_eq abs_one) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ rfl) Vc
      (fun b b' _ _ V V' ↦ hA (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b V)
        (regGlueOut hNf (Λ_ann ∪ Λ_buf) Λ_rest b' V')) W W'
  have hfε_eq : ∀ U : Link4D Nf → G, fε U = fΨ U + ε * f1 U := fun U ↦ by
    dsimp only [fε, fΨ, f1]
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_one]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, Set.indicator_of_notMem hU,
        mul_zero, add_zero]
  have h3_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)| ≤ B :=
    fun h B hB hh U ↦ by rw [mul_one]; exact hprod_b h B hB hh U
  have hlin : ∀ W : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
          (fun U ↦ fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
            (1 : ℝ)) Vc W =
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β F₁ Vc W +
          ε * regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β G₁ Vc W := fun W ↦ by
    have hfun : (fun U : Link4D Nf → G ↦
          fε U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)) =
        fun U ↦ F₁ U + ε * G₁ U := by
      funext U; dsimp only [F₁, G₁, fΨ, f1]; rw [hfε_eq U]; dsimp only [fΨ, f1]; ring
    rw [hfun]
    exact regTreeGaugeIntegral_add_const_mul G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) hs_c
      (a_ker * β) β ((hfΨ_m.mul hκ_m).mul (measurable_const (a := (1 : ℝ))))
      ((hf1_m.mul hκ_m).mul (measurable_const (a := (1 : ℝ))))
      (h3_b fΨ BΨ hB0 hfΨ_b) (h3_b f1 1 zero_le_one hf1_b) ε Vc W
  have hstar : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq (a_ker * β) β
            F₁ Vc W *
          regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            (a_ker * β) β G₁ Vc W' ≤
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β F₁ Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β G₁ Vc W +
          ε * (regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β G₁ Vc W' *
            regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
              (a_ker * β) β G₁ Vc W) := fun W W' ↦ by
    have h := hBstep W W'
    change regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
          (a_ker * β) β F₁ Vc W *
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
          (a_ker * β) β G₁ Vc W' ≤
      regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
          (a_ker * β) β _ Vc W' *
        regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
          (a_ker * β) β G₁ Vc W at h
    rw [hlin W'] at h
    exact h.trans_eq (by ring)
  have htg : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U :=
    (treeGaugeFixedNonTree_props G hNf).2.1
  have hmem : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      (gaugeTransform4D g U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf ↔
        U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf) := fun g hg U ↦ by
    unfold regNonTreeChartEvent4D; simp only [Set.mem_ofPred_eq, htg g hg U]
  have hind : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ (h : (Link4D Nf → G) → ℝ), (∀ U', h (gaugeTransform4D g U') = h U') →
      ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h (gaugeTransform4D g U) =
        (regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf).indicator h U := fun g hg h hh U ↦ by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ_ann W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmem g hg U).mpr hU), hh U]
    · rw [Set.indicator_of_notMem hU,
        Set.indicator_of_notMem (fun h' ↦ hU ((hmem g hg U).mp h'))]
  have hbv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      bufferValuesOf hNf Λ_buf (gaugeTransform4D g U) = bufferValuesOf hNf Λ_buf U :=
    fun g hg U ↦ by unfold bufferValuesOf; rw [htg g hg U]
  have hF₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, F₁ (gaugeTransform4D g U) = F₁ U := fun g hg U ↦ by
    dsimp only [F₁]; rw [hind g hg _ (hΨ_inv g hg) U, hbv g hg U]
  have hG₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, G₁ (gaugeTransform4D g U) = G₁ U := fun g hg U ↦ by
    dsimp only [G₁]; rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
  have hfine : ∀ U U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ ≤
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U +
        ε * (stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U) := fun U U₀ ↦ by
    rw [stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hF₁_inv Vc U,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hG₁_inv Vc U₀,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hF₁_inv Vc U₀,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj (a_ker * β) β hG₁_inv Vc U]
    exact hstar _ _
  refine ⟨hfine, fun U₀ hpos U ↦ ?_⟩
  have hP : 0 < stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
      (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) Vc U :=
    stepSetPartition_pos G hs_c (a_ker * β) β _ Vc U
  have h1 := hfine U U₀
  have h2 := hfine U₀ U
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div]
  set a_u := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
    (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U
  set g_u := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
    (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U
  set a_0 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
    (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) F₁ Vc U₀
  set g_0 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
    (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U₀
  set P_u := stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
    (a_ker * β) β (regNonTreeLinkSet hNf ((Λ_ann ∪ Λ_buf) ∪ Λ_rest)) Vc U
  have hP0 : P_u ≠ 0 := hP.ne'
  have hg0 : g_0 ≠ 0 := hpos.ne'
  have hx : |a_u * g_0 - a_0 * g_u| ≤ ε * (g_0 * g_u) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hid : a_u / P_u - a_0 / g_0 * (g_u / P_u) = (a_u * g_0 - a_0 * g_u) / (g_0 * P_u) := by
    field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hpos hP), div_le_iff₀ (mul_pos hpos hP)]
  calc |a_u * g_0 - a_0 * g_u| ≤ ε * (g_0 * g_u) := hx
    _ = ε * (g_u / P_u) * (g_0 * P_u) := by field_simp

/-!
## Section 3 (FCCR3): Disjoint-Slice Backward Product and Closed-Form Rough-Tail Elimination
-/

/-- **`FCCR3` (`stepSetCondExpect_pull_out_off_set`).**
    Any factor `g` unchanged under patching links in `S_a` pulls out of `stepSetCondExpect S_a`. -/
theorem stepSetCondExpect_pull_out_off_set (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S_a : Link4D Nf → Prop) [DecidablePred S_a]
    (f g : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hg : ∀ u : Subtype S_a → G, g (patchLinks S_a u U) = g U) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U' ↦ f U' * g U') Vc U =
      g U * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U := by
  have hnum : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a (fun U' ↦ f U' * g U') Vc U =
      g U * stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U := by
    unfold stepSetIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change _ * _ * (f (patchLinks S_a u U) * g (patchLinks S_a u U)) =
      g U * (_ * _ * f (patchLinks S_a u U))
    rw [hg u]
    ring
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div, hnum, mul_div_assoc]

/-- **`FCCR3` (`disjointSlices_stepSetCondExpect_prod_le`).**
    Backward tower factorization across `m` pairwise-disjoint fine-link slices `Δ i ⊆ S`: if each
    measurable `[0, 1]`-valued `ρ i` reads only `Δ i` (is unchanged under patching any set
    disjoint from `Δ i`) and satisfies `stepSetCondExpect (Δ i) (ρ i) Vc U' ≤ p_rough` at every
    `U'`, then `stepSetCondExpect S (∏ i : Fin m, ρ i) Vc U ≤ p_rough ^ m` at every `U`. -/
theorem disjointSlices_stepSetCondExpect_prod_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) {p_rough : ℝ} (hp : 0 ≤ p_rough) :
    ∀ (m : ℕ) (Δ : Fin m → Link4D Nf → Prop) [∀ i, DecidablePred (Δ i)]
      (ρ : Fin m → (Link4D Nf → G) → ℝ),
      (∀ i, ∀ e, Δ i e → S e) →
      (∀ i j, i ≠ j → ∀ e, Δ i e → ¬ Δ j e) →
      (∀ i, Measurable (ρ i)) →
      (∀ i U', 0 ≤ ρ i U' ∧ ρ i U' ≤ 1) →
      (∀ i {U₁ U₂ : Link4D Nf → G}, (∀ e, Δ i e → U₁ e = U₂ e) → ρ i U₁ = ρ i U₂) →
      (∀ i U', stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (Δ i) (ρ i) Vc U' ≤ p_rough) →
      ∀ U : Link4D Nf → G,
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ ∏ i : Fin m, ρ i U') Vc U ≤ p_rough ^ m := by
  intro m
  induction m with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ U
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
      rw [stepSetCondExpect_const G hs a β S 1 Vc U]
  | succ m ih =>
      intro Δ _ ρ hsub hdisj hρ_m hρ_bd hρ_loc hρ_pt U
      let f : (Link4D Nf → G) → ℝ := ρ (Fin.last m)
      let g : (Link4D Nf → G) → ℝ := fun U' ↦ ∏ i : Fin m, ρ i.castSucc U'
      have hf_m : Measurable f := hρ_m (Fin.last m)
      have hg_m : Measurable g :=
        Finset.measurable_prod Finset.univ fun i _ ↦ hρ_m i.castSucc
      have hg_nn : ∀ U', 0 ≤ g U' := fun U' ↦
        Finset.prod_nonneg fun i _ ↦ (hρ_bd i.castSucc U').1
      have hg_le1 : ∀ U', g U' ≤ 1 := fun U' ↦ by
        dsimp only [g]
        have hunit : ∀ (s : Finset (Fin m)),
            (∏ i ∈ s, ρ i.castSucc U') ≤ 1 := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t hat ihs =>
              rw [Finset.prod_cons]
              have ha0 := (hρ_bd a.castSucc U').1
              have ha1 := (hρ_bd a.castSucc U').2
              have ht0 : 0 ≤ ∏ i ∈ t, ρ i.castSucc U' :=
                Finset.prod_nonneg fun i _ ↦ (hρ_bd i.castSucc U').1
              nlinarith
        exact hunit Finset.univ
      have hg_b : ∀ U', |g U'| ≤ 1 := fun U' ↦ by
        rw [abs_of_nonneg (hg_nn U')]; exact hg_le1 U'
      have hfg_b : ∀ U', |f U' * g U'| ≤ 1 := fun U' ↦ by
        have hf0 := (hρ_bd (Fin.last m) U').1
        have hf1 := (hρ_bd (Fin.last m) U').2
        rw [abs_of_nonneg (mul_nonneg hf0 (hg_nn U'))]
        nlinarith [hg_nn U', hg_le1 U']
      have hprod_eq : (fun U' : Link4D Nf → G ↦ ∏ i : Fin (m + 1), ρ i U') =
          fun U' ↦ f U' * g U' := by
        funext U'
        rw [Fin.prod_univ_castSucc]
        dsimp only [f, g]
        ring
      rw [hprod_eq,
        ← stepSetCondExpect_tower G hs a β (Δ (Fin.last m)) S (hsub (Fin.last m))
          (f := fun U' ↦ f U' * g U') (hf_m.mul hg_m) hfg_b Vc U]
      have hg_off : ∀ (U' : Link4D Nf → G) (u : Subtype (Δ (Fin.last m)) → G),
          g (patchLinks (Δ (Fin.last m)) u U') = g U' := fun U' u ↦ by
        dsimp only [g]
        refine Finset.prod_congr rfl fun i _ ↦ hρ_loc i.castSucc fun e he ↦ ?_
        have hnot : ¬ Δ (Fin.last m) e :=
          hdisj i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne e he
        exact patchLinks_of_neg (Δ (Fin.last m)) u U' hnot
      have hpt_inner : ∀ U' : Link4D Nf → G,
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (Δ (Fin.last m))
              (fun U'' ↦ f U'' * g U'') Vc U' ≤
            p_rough * g U' := fun U' ↦ by
        rw [stepSetCondExpect_pull_out_off_set G s a β (Δ (Fin.last m)) f g Vc U' (hg_off U'),
          mul_comm (g U')]
        exact mul_le_mul_of_nonneg_right (hρ_pt (Fin.last m) U') (hg_nn U')
      have hm_inner := measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β
        (Δ (Fin.last m)) (h := fun U'' ↦ f U'' * g U'') (hf_m.mul hg_m) Vc
      have hb_inner : ∀ U', |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β
          (Δ (Fin.last m)) (fun U'' ↦ f U'' * g U'') Vc U'| ≤ 1 :=
        fun U' ↦ abs_stepSetCondExpect_le G hs a β (Δ (Fin.last m))
          (h := fun U'' ↦ f U'' * g U'') (hf_m.mul hg_m) hfg_b Vc U'
      have hpg_b : ∀ U', |p_rough * g U'| ≤ p_rough := fun U' ↦ by
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_of_le_one_right hp (hg_b U')
      have hmono := stepSetCondExpect_mono G hs a β S hm_inner
        (h₂ := fun U' ↦ p_rough * g U') (hg_m.const_mul p_rough)
        hb_inner hpg_b hpt_inner Vc U
      rw [stepSetCondExpect_const_mul G s a β S p_rough g Vc U] at hmono
      have hih := ih (fun i ↦ Δ i.castSucc) (fun i ↦ ρ i.castSucc)
        (fun i ↦ hsub i.castSucc)
        (fun i j hij ↦ hdisj i.castSucc j.castSucc fun h ↦
          hij (Fin.castSucc_inj.mp h))
        (fun i ↦ hρ_m i.castSucc)
        (fun i ↦ hρ_bd i.castSucc)
        (fun i {U₁ U₂} h ↦ hρ_loc i.castSucc h)
        (fun i ↦ hρ_pt i.castSucc) U
      calc stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
              (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (Δ (Fin.last m))
                (fun U'' ↦ f U'' * g U'') Vc U') Vc U
          ≤ p_rough * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S g Vc U := hmono
        _ ≤ p_rough * p_rough ^ m := mul_le_mul_of_nonneg_left hih hp
        _ = p_rough ^ (m + 1) := by rw [pow_succ']

/-- **`FCCR3` (`roughRangeProd`).**
    Contiguous product `∏ i ∈ Finset.Ico a b, (1 - χ i ω)` of rough-group indicators from `a` to
    `b - 1`. -/
def roughRangeProd {Ω : Type*} (χ : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.Ico a b, (1 - χ i ω)

private lemma roughRangeProd_adm_and_bounds {Ω : Type*} (T : ClassCondExpectTower Ω)
    (χ : ℕ → Ω → ℝ) (a : ℕ) :
    ∀ (b : ℕ),
      (∀ i, a ≤ i → i < b → T.Adm (χ i)) →
      (∀ i, a ≤ i → i < b → ∀ ω, 0 ≤ χ i ω ∧ χ i ω ≤ 1) →
      T.Adm (roughRangeProd χ a b) ∧
      ∀ ω, 0 ≤ roughRangeProd χ a b ω ∧ roughRangeProd χ a b ω ≤ 1
  | 0, _, _ => by
      have heq : roughRangeProd χ a 0 = fun _ ↦ (1 : ℝ) := by
        funext ω; unfold roughRangeProd; simp
      rw [heq]
      exact ⟨T.adm_const 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  | b + 1, hadm, hbd => by
      by_cases hab : a ≤ b
      · obtain ⟨ha_prev, hbd_prev⟩ := roughRangeProd_adm_and_bounds T χ a b
          (fun i hai hib ↦ hadm i hai (Nat.lt_succ_of_lt hib))
          (fun i hai hib ↦ hbd i hai (Nat.lt_succ_of_lt hib))
        have hstep : roughRangeProd χ a (b + 1) =
            fun ω ↦ roughRangeProd χ a b ω * (1 - χ b ω) := by
          funext ω; unfold roughRangeProd; exact Finset.prod_Ico_succ_top hab _
        rw [hstep]
        refine ⟨T.adm_mul ha_prev (T.adm_sub (T.adm_const 1) (hadm b hab (Nat.lt_succ_self b))),
          fun ω ↦ ?_⟩
        have hb0 := (hbd b hab (Nat.lt_succ_self b) ω).1
        have hb1 := (hbd b hab (Nat.lt_succ_self b) ω).2
        have hp0 := (hbd_prev ω).1
        have hp1 := (hbd_prev ω).2
        exact ⟨mul_nonneg hp0 (by linarith), by nlinarith⟩
      · have heq : roughRangeProd χ a (b + 1) = fun _ ↦ (1 : ℝ) := by
          funext ω; unfold roughRangeProd
          rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
        rw [heq]
        exact ⟨T.adm_const 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

private lemma bounded_roughGroups_contraction_fccr {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m_base : ℕ) {g χ : ℕ → Ω → ℝ} {δ_max : ℝ} {r_tail : ℕ → ℝ}
    (hδ_max : 0 ≤ δ_max) :
    ∀ (L : ℕ) {M : ℕ}, m_base + L ≤ M →
      T.Adm (g 0) →
      (∀ ω, 0 ≤ g 0 ω) →
      (∀ s < L, T.Adm (χ s)) →
      (∀ s < L, ∀ ω, 0 ≤ χ s ω ∧ χ s ω ≤ 1) →
      (∀ s < L, ∀ ω, g (s + 1) ω = g s ω * (1 - χ s ω)) →
      (∀ s < L, (1 / 2 : ℝ) ≤ T.globalE (χ s)) →
      (∀ s < L, ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + s) (χ s) ω₀ ≤
          T.E (m_base + s) (fun ω ↦ g s ω * χ s ω) ω₀ ∧
        T.E (m_base + s) (fun ω ↦ g s ω * χ s ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + s) (χ s) ω₀) →
      ∀ ω₀ : Ω,
        (∀ s < L, |T.E M (fun ω ↦ 1 - χ s ω) ω₀ - T.globalE (fun ω ↦ 1 - χ s ω)| ≤ r_tail s) →
        |T.E M (g 0) ω₀ - T.globalE (g 0)| ≤
          (∑ s ∈ Finset.range L,
            (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
              2 * Real.exp δ_max * r_tail s) * T.globalE (g s)) +
          |T.E M (g L) ω₀ - T.globalE (g L)|
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | L + 1, M, hM, hg0a, hg0, hχa, hχ, hstep, hhalf, hrat, ω₀, htail => by
      have hML : m_base + L ≤ M := by omega
      have prev := bounded_roughGroups_contraction_fccr T m_base hδ_max L hML hg0a hg0
        (fun s hs ↦ hχa s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hχ s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hhalf s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hrat s (Nat.lt_succ_of_lt hs))
        ω₀ (fun s hs ↦ htail s (Nat.lt_succ_of_lt hs))
      have hgL_props : T.Adm (g L) ∧ ∀ ω, 0 ≤ g L ω := by
        clear prev hM hML htail hrat hhalf
        induction L with
        | zero => exact ⟨hg0a, hg0⟩
        | succ r ih =>
            obtain ⟨ha_r, hnn_r⟩ := ih
              (fun s hs ↦ hχa s (Nat.lt_succ_of_lt hs))
              (fun s hs ↦ hχ s (Nat.lt_succ_of_lt hs))
              (fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs))
            have hr_lt : r < r + 1 + 1 := by omega
            have heq : g (r + 1) = fun ω ↦ g r ω * (1 - χ r ω) := funext (hstep r hr_lt)
            rw [heq]
            exact ⟨T.adm_mul ha_r (T.adm_sub (T.adm_const 1) (hχa r hr_lt)),
              fun ω ↦ mul_nonneg (hnn_r ω) (by linarith [(hχ r hr_lt ω).2])⟩
      have hL_lt : L < L + 1 := Nat.lt_succ_self L
      obtain ⟨μL, hμL_nn, hμL_rat⟩ := hrat L hL_lt
      have hsp := multiplicativeRoughStep_split_bound_on_class T (m_base + L)
        hgL_props.1 (hχa L hL_lt) hμL_nn hδ_max hgL_props.2 (hχ L hL_lt) (hhalf L hL_lt)
        (fun x ↦ (hμL_rat x).1) (fun x ↦ (hμL_rat x).2)
      have hL_bd := hsp.2 hML ω₀
      have hg_next : (fun ω ↦ g L ω * (1 - χ L ω)) = g (L + 1) :=
        funext fun ω ↦ (hstep L hL_lt ω).symm
      rw [hg_next] at hL_bd
      have hrt_L := htail L hL_lt
      have hμ_prod : |μL * (T.E M (fun ω ↦ 1 - χ L ω) ω₀ -
            T.globalE (fun ω ↦ 1 - χ L ω))| ≤
          (2 * Real.exp δ_max * r_tail L) * T.globalE (g L) := by
        rw [abs_mul, abs_of_nonneg hμL_nn]
        have hm1 := mul_le_mul hsp.1 hrt_L (abs_nonneg _) (hμL_nn.trans hsp.1)
        linarith [show (2 * Real.exp δ_max * T.globalE (g L)) * r_tail L =
          (2 * Real.exp δ_max * r_tail L) * T.globalE (g L) by ring]
      have htri : |T.E M (g L) ω₀ - T.globalE (g L)| ≤
          (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            2 * Real.exp δ_max * r_tail L) * T.globalE (g L) +
          |T.E M (g (L + 1)) ω₀ - T.globalE (g (L + 1))| := by
        set X := T.E M (g L) ω₀ - T.globalE (g L)
        set Y := T.E M (g (L + 1)) ω₀ - T.globalE (g (L + 1))
        set Z := μL * (T.E M (fun ω ↦ 1 - χ L ω) ω₀ - T.globalE (fun ω ↦ 1 - χ L ω))
        have hid : X = (X - (Y - Z)) + Y - Z := by ring
        have h1 : |X| ≤ |X - (Y - Z)| + |Y| + |Z| := by
          conv_lhs => rw [hid]
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      rw [Finset.sum_range_succ]
      linarith

private lemma geom_sum_le_two_fccr {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) (L : ℕ) :
    (∑ s ∈ Finset.range L, p ^ s) ≤ 2 := by
  have hid : (1 - p) * (∑ s ∈ Finset.range L, p ^ s) = 1 - p ^ L := by
    induction L with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hpL_nn : 0 ≤ p ^ L := pow_nonneg hp0 L
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range L, p ^ s :=
    Finset.sum_nonneg fun s _ ↦ pow_nonneg hp0 s
  nlinarith

private lemma telescope_theta_sum_fccr {E p : ℝ} (hE : 0 ≤ E) (hp : 0 ≤ p) (L : ℕ) :
    let θ := (1 + 2 * E) * p
    (∑ s ∈ Finset.range L, 2 * E * p ^ (s + 1) * θ ^ (L - s)) + p ^ (L + 1) ≤
      θ ^ (L + 1) := by
  intro θ
  have hpart : ∀ m ≤ L,
      (∑ s ∈ Finset.range m, (θ - p) * p ^ s * θ ^ (L - s)) =
        θ ^ (L + 1) - p ^ m * θ ^ (L + 1 - m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm1
        rw [Finset.sum_range_succ, ih (by omega)]
        have h1 : L + 1 - m = (L - m) + 1 := by omega
        have h2 : L + 1 - (m + 1) = L - m := by omega
        rw [h1, h2, pow_succ, pow_succ]
        ring
  have hL := hpart L le_rfl
  have h1 : L + 1 - L = 1 := by omega
  rw [h1, pow_one] at hL
  have hterm : (∑ s ∈ Finset.range L, 2 * E * p ^ (s + 1) * θ ^ (L - s)) =
      ∑ s ∈ Finset.range L, (θ - p) * p ^ s * θ ^ (L - s) :=
    Finset.sum_congr rfl fun s _ ↦ by dsimp only [θ]; rw [pow_succ]; ring
  rw [hterm, hL]
  have hrem_nn : 0 ≤ p ^ L * (2 * E * p) := by positivity
  have hrem_eq : θ ^ (L + 1) - p ^ L * θ + p ^ (L + 1) =
      θ ^ (L + 1) - p ^ L * (2 * E * p) := by dsimp only [θ]; rw [pow_succ]; ring
  linarith

/-- **`FCCR3` (`closedForm_roughTail_on_class`).**
    Closed-form backward triangular elimination of `r_tail` and `hχ_half` on any
    `ClassCondExpectTower`: whenever `θ := (1 + 2 * Real.exp δ_max) * p_rough ≤ 1 / 2`, every
    group `k < K` automatically satisfies `1 / 2 ≤ T.globalE (χ k)` and
    `|T.E M (1 - χ k) ω₀ - T.globalE (1 - χ k)| ≤ η + θ ^ (K - k)` with
    `η := 4 * Real.exp δ_max * (Real.exp δ_max - 1)`. -/
theorem closedForm_roughTail_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m_base K M : ℕ) (hKM : m_base + K ≤ M)
    {χ : ℕ → Ω → ℝ} {δ_max p_rough : ℝ}
    (hδ_max : 0 ≤ δ_max) (hp_nn : 0 ≤ p_rough)
    (hθ_half : (1 + 2 * Real.exp δ_max) * p_rough ≤ 1 / 2)
    (hχa : ∀ k < K, T.Adm (χ k))
    (hχ : ∀ k < K, ∀ ω, 0 ≤ χ k ω ∧ χ k ω ≤ 1)
    (hrat_prod : ∀ a j, a ≤ j → j < K →
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + j) (χ j) ω₀ ≤
          T.E (m_base + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ∧
        T.E (m_base + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + j) (χ j) ω₀)
    (ω₀ : Ω)
    (hprod_bd : ∀ a b, a ≤ b → b ≤ K →
      T.globalE (roughRangeProd χ a b) ≤ p_rough ^ (b - a) ∧
      T.E M (roughRangeProd χ a b) ω₀ ≤ p_rough ^ (b - a)) :
    let θ := (1 + 2 * Real.exp δ_max) * p_rough
    let η := 4 * Real.exp δ_max * (Real.exp δ_max - 1)
    (∀ k < K, (1 / 2 : ℝ) ≤ T.globalE (χ k)) ∧
    (∀ k < K,
      |T.E M (fun ω ↦ 1 - χ k ω) ω₀ - T.globalE (fun ω ↦ 1 - χ k ω)| ≤
        η + θ ^ (K - k)) := by
  intro θ η
  have hexp_ge1 : 1 ≤ Real.exp δ_max := Real.one_le_exp hδ_max
  have hp_half : p_rough ≤ 1 / 2 := by nlinarith
  have hη_nn : 0 ≤ η := by dsimp only [η]; nlinarith
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  have hsingle_eq : ∀ k : ℕ, roughRangeProd χ k (k + 1) = fun ω ↦ 1 - χ k ω := fun k ↦ by
    funext ω; unfold roughRangeProd; rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
  have hhalf : ∀ k < K, (1 / 2 : ℝ) ≤ T.globalE (χ k) := fun k hk ↦ by
    have hb1 := (hprod_bd k (k + 1) (Nat.le_succ k) hk).1
    rw [hsingle_eq k, Nat.add_sub_cancel_left, pow_one] at hb1
    have hsub := T.globalE_sub (T.adm_const 1) (hχa k hk)
    rw [T.globalE_const] at hsub
    linarith
  refine ⟨hhalf, ?_⟩
  -- Backward strong induction on `L = K - 1 - k`
  have hback : ∀ L < K,
      |T.E M (fun ω ↦ 1 - χ (K - 1 - L) ω) ω₀ -
        T.globalE (fun ω ↦ 1 - χ (K - 1 - L) ω)| ≤ η + θ ^ (L + 1) := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
        intro hLK
        let k := K - 1 - L
        have hk_lt : k < K := by omega
        have hkL_eq : k + 1 + L = K := by omega
        let f : ℕ → Ω → ℝ := fun s ↦ roughRangeProd χ k (k + 1 + s)
        have hf0 : f 0 = fun ω ↦ 1 - χ k ω := by
          dsimp only [f]; rw [Nat.add_zero]; exact hsingle_eq k
        have hfL : f L = roughRangeProd χ k K := by
          dsimp only [f]; rw [hkL_eq]
        have hf_step : ∀ s < L, ∀ ω, f (s + 1) ω = f s ω * (1 - χ (k + 1 + s) ω) :=
          fun s _ ω ↦ by
            dsimp only [f]; unfold roughRangeProd
            have h1 : k + 1 + (s + 1) = (k + 1 + s) + 1 := by omega
            rw [h1]
            exact Finset.prod_Ico_succ_top (by omega) _
        have hML : (m_base + (k + 1)) + L ≤ M := by omega
        have hrec := bounded_roughGroups_contraction_fccr T (m_base + (k + 1))
          (g := f) (χ := fun s ↦ χ (k + 1 + s))
          (r_tail := fun s ↦ η + θ ^ (L - s))
          hδ_max L hML
          (by rw [hf0]; exact T.adm_sub (T.adm_const 1) (hχa k hk_lt))
          (by rw [hf0]; exact fun ω ↦ by linarith [(hχ k hk_lt ω).2])
          (fun s hs ↦ hχa (k + 1 + s) (by omega))
          (fun s hs ↦ hχ (k + 1 + s) (by omega))
          hf_step
          (fun s hs ↦ hhalf (k + 1 + s) (by omega))
          (fun s hs ↦ by
            have hidx : (m_base + (k + 1)) + s = m_base + (k + 1 + s) := by omega
            rw [hidx]
            exact hrat_prod k (k + 1 + s) (by omega) (by omega))
          ω₀
          (fun s hs ↦ by
            let L' := L - 1 - s
            have hL'_lt : L' < L := by omega
            have hk_sub : K - 1 - L' = k + 1 + s := by omega
            have hpow : L' + 1 = L - s := by omega
            have hprev := ih L' hL'_lt (by omega)
            rwa [hk_sub, hpow] at hprev)
        rw [hf0, hfL] at hrec
        -- Bound `|E_M(f L) - globalE(f L)| ≤ p_rough ^ (L + 1)` since both lie in `[0, p^(L+1)]`
        obtain ⟨hfL_adm, hfL_bd⟩ := roughRangeProd_adm_and_bounds T χ k K
          (fun i _ hiK ↦ hχa i hiK) (fun i _ hiK ↦ hχ i hiK)
        have hEM_nn : 0 ≤ T.E M (roughRangeProd χ k K) ω₀ :=
          T.E_nonneg M hfL_adm (fun ω ↦ (hfL_bd ω).1) ω₀
        have hgE_nn : 0 ≤ T.globalE (roughRangeProd χ k K) := by
          have h0 := T.globalE_mono (T.adm_const 0) hfL_adm (fun ω ↦ (hfL_bd ω).1)
          rwa [T.globalE_const] at h0
        have hb_top := hprod_bd k K (by omega) le_rfl
        have hKk : K - k = L + 1 := by omega
        rw [hKk] at hb_top
        have htop_abs : |T.E M (roughRangeProd χ k K) ω₀ -
            T.globalE (roughRangeProd χ k K)| ≤ p_rough ^ (L + 1) :=
          abs_le.mpr ⟨by linarith [hb_top.1], by linarith [hb_top.2]⟩
        -- Bound each summand using `T.globalE (f s) ≤ p_rough ^ (s + 1)`
        have hsum_le : (∑ s ∈ Finset.range L,
              (η + 2 * Real.exp δ_max * (η + θ ^ (L - s))) * T.globalE (f s)) ≤
            ∑ s ∈ Finset.range L,
              (η + 2 * Real.exp δ_max * (η + θ ^ (L - s))) * p_rough ^ (s + 1) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hslt : s < L := Finset.mem_range.mp hs
          have hfac_nn : 0 ≤ η + 2 * Real.exp δ_max * (η + θ ^ (L - s)) := by positivity
          have hbs := (hprod_bd k (k + 1 + s) (by omega) (by omega)).1
          have hsub_s : (k + 1 + s) - k = s + 1 := by omega
          rw [hsub_s] at hbs
          exact mul_le_mul_of_nonneg_left hbs hfac_nn
        have hsplit_sum : (∑ s ∈ Finset.range L,
              (η + 2 * Real.exp δ_max * (η + θ ^ (L - s))) * p_rough ^ (s + 1)) =
            (η * θ * ∑ s ∈ Finset.range L, p_rough ^ s) +
              (∑ s ∈ Finset.range L, 2 * Real.exp δ_max * p_rough ^ (s + 1) * θ ^ (L - s)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [θ]; rw [pow_succ]; ring
        have hgeom := geom_sum_le_two_fccr hp_nn hp_half L
        have hfirst : η * θ * (∑ s ∈ Finset.range L, p_rough ^ s) ≤ η := by
          have hm1 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hη_nn hθ_nn)
          nlinarith [hθ_half]
        have htel := telescope_theta_sum_fccr (Real.exp_nonneg δ_max) hp_nn L
        dsimp only [η] at hrec
        linarith
  intro k hk
  have h1 := hback (K - 1 - k) (by omega)
  have hk_eq : K - 1 - (K - 1 - k) = k := by omega
  have hpow_eq : (K - 1 - k) + 1 = K - k := by omega
  rwa [hk_eq, hpow_eq] at h1

/-- **`FCCR3` (`closedForm_nonnegRough_contraction_on_class`).**
    Closed-form `K`-group contraction for any nonnegative admissible residual `g₀` with
    `0 ≤ g₀ ω ≤ B_g * (1 - χ₀ ω)` under `θ = (1 + 2 * Real.exp δ_max) * p_rough ≤ 1 / 2`:
    `|T.E M g₀ ω₀ - T.globalE g₀| ≤ B_g * (η + θ ^ (K + 1))` with zero `r_tail` or `hχ_half`
    premises. -/
theorem closedForm_nonnegRough_contraction_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m_base K M : ℕ) (hKM : m_base + K ≤ M)
    {g₀ χ₀ : Ω → ℝ} {χ : ℕ → Ω → ℝ} {B_g δ_max p_rough : ℝ}
    (hBg : 0 ≤ B_g) (hδ_max : 0 ≤ δ_max) (hp_nn : 0 ≤ p_rough)
    (hθ_half : (1 + 2 * Real.exp δ_max) * p_rough ≤ 1 / 2)
    (hg₀a : T.Adm g₀) (hχ₀a : T.Adm χ₀)
    (hχa : ∀ k < K, T.Adm (χ k))
    (hχ : ∀ k < K, ∀ ω, 0 ≤ χ k ω ∧ χ k ω ≤ 1)
    (hg₀_bd : ∀ ω, 0 ≤ g₀ ω ∧ g₀ ω ≤ B_g * (1 - χ₀ ω))
    (hrat_prod : ∀ a j, a ≤ j → j < K →
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + j) (χ j) ω₀ ≤
          T.E (m_base + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ∧
        T.E (m_base + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + j) (χ j) ω₀)
    (hrat_g : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + k) (χ k) ω₀ ≤
          T.E (m_base + k) (fun ω ↦ (g₀ ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
        T.E (m_base + k) (fun ω ↦ (g₀ ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + k) (χ k) ω₀)
    (ω₀ : Ω)
    (hprod_bd : ∀ a b, a ≤ b → b ≤ K →
      T.globalE (roughRangeProd χ a b) ≤ p_rough ^ (b - a) ∧
      T.E M (roughRangeProd χ a b) ω₀ ≤ p_rough ^ (b - a))
    (hjoint0_bd : ∀ k ≤ K,
      T.globalE (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ≤ p_rough ^ (k + 1) ∧
      T.E M (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ω₀ ≤ p_rough ^ (k + 1)) :
    let θ := (1 + 2 * Real.exp δ_max) * p_rough
    let η := 4 * Real.exp δ_max * (Real.exp δ_max - 1)
    |T.E M g₀ ω₀ - T.globalE g₀| ≤ B_g * (η + θ ^ (K + 1)) := by
  intro θ η
  have hexp_ge1 : 1 ≤ Real.exp δ_max := Real.one_le_exp hδ_max
  have hp_half : p_rough ≤ 1 / 2 := by nlinarith
  have hη_nn : 0 ≤ η := by dsimp only [η]; nlinarith
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  obtain ⟨hhalf, htail⟩ := closedForm_roughTail_on_class T m_base K M hKM hδ_max hp_nn hθ_half
    hχa hχ hrat_prod ω₀ hprod_bd
  let g_seq : ℕ → Ω → ℝ := fun k ω ↦ g₀ ω * roughRangeProd χ 0 k ω
  have hg0_eq : g_seq 0 = g₀ := by
    funext ω; dsimp only [g_seq]; unfold roughRangeProd; simp
  have hg_step : ∀ k < K, ∀ ω, g_seq (k + 1) ω = g_seq k ω * (1 - χ k ω) := fun k _ ω ↦ by
    dsimp only [g_seq]; unfold roughRangeProd
    rw [Finset.prod_Ico_succ_top (Nat.zero_le k)]; ring
  have hrec := bounded_roughGroups_contraction_fccr T m_base (g := g_seq) (χ := χ)
    (r_tail := fun k ↦ η + θ ^ (K - k)) hδ_max K hKM
    (by rw [hg0_eq]; exact hg₀a)
    (by rw [hg0_eq]; exact fun ω ↦ (hg₀_bd ω).1)
    hχa hχ hg_step hhalf hrat_g ω₀ htail
  rw [hg0_eq] at hrec
  have hgk_gE : ∀ k ≤ K, T.globalE (g_seq k) ≤ B_g * p_rough ^ (k + 1) ∧
      T.E M (g_seq k) ω₀ ≤ B_g * p_rough ^ (k + 1) := fun k hk ↦ by
    obtain ⟨hpr_a, hpr_bd⟩ := roughRangeProd_adm_and_bounds T χ 0 k
      (fun i _ hik ↦ hχa i (lt_of_lt_of_le hik hk))
      (fun i _ hik ↦ hχ i (lt_of_lt_of_le hik hk))
    have hgk_a : T.Adm (g_seq k) := T.adm_mul hg₀a hpr_a
    have hdom_a : T.Adm (fun ω ↦ B_g * ((1 - χ₀ ω) * roughRangeProd χ 0 k ω)) :=
      T.adm_smul B_g (T.adm_mul (T.adm_sub (T.adm_const 1) hχ₀a) hpr_a)
    have hpt : ∀ ω, g_seq k ω ≤ B_g * ((1 - χ₀ ω) * roughRangeProd χ 0 k ω) := fun ω ↦ by
      have hm := mul_le_mul_of_nonneg_right (hg₀_bd ω).2 (hpr_bd ω).1
      linarith [show B_g * (1 - χ₀ ω) * roughRangeProd χ 0 k ω =
        B_g * ((1 - χ₀ ω) * roughRangeProd χ 0 k ω) by ring]
    have h1 := T.globalE_mono hgk_a hdom_a hpt
    rw [T.globalE_smul B_g (T.adm_mul (T.adm_sub (T.adm_const 1) hχ₀a) hpr_a)] at h1
    have h2 := T.E_mono M hgk_a hdom_a hpt ω₀
    rw [T.E_smul M B_g (T.adm_mul (T.adm_sub (T.adm_const 1) hχ₀a) hpr_a)] at h2
    exact ⟨h1.trans (mul_le_mul_of_nonneg_left (hjoint0_bd k hk).1 hBg),
      h2.trans (mul_le_mul_of_nonneg_left (hjoint0_bd k hk).2 hBg)⟩
  obtain ⟨hprK_a, hprK_bd⟩ := roughRangeProd_adm_and_bounds T χ 0 K
    (fun i _ hiK ↦ hχa i hiK) (fun i _ hiK ↦ hχ i hiK)
  have hgK_a : T.Adm (g_seq K) := T.adm_mul hg₀a hprK_a
  have hgK_nn : ∀ ω, 0 ≤ g_seq K ω := fun ω ↦ mul_nonneg (hg₀_bd ω).1 (hprK_bd ω).1
  have hEM_nn : 0 ≤ T.E M (g_seq K) ω₀ := T.E_nonneg M hgK_a hgK_nn ω₀
  have hgE_nn : 0 ≤ T.globalE (g_seq K) := by
    have h0 := T.globalE_mono (T.adm_const 0) hgK_a hgK_nn
    rwa [T.globalE_const] at h0
  have htop_abs : |T.E M (g_seq K) ω₀ - T.globalE (g_seq K)| ≤ B_g * p_rough ^ (K + 1) :=
    abs_le.mpr ⟨by linarith [(hgk_gE K le_rfl).1], by linarith [(hgk_gE K le_rfl).2]⟩
  have hsum_le : (∑ k ∈ Finset.range K,
        (η + 2 * Real.exp δ_max * (η + θ ^ (K - k))) * T.globalE (g_seq k)) ≤
      B_g * ∑ k ∈ Finset.range K,
        (η + 2 * Real.exp δ_max * (η + θ ^ (K - k))) * p_rough ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ K := (Finset.mem_range.mp hk).le
    have hfac_nn : 0 ≤ η + 2 * Real.exp δ_max * (η + θ ^ (K - k)) := by positivity
    have hm := mul_le_mul_of_nonneg_left (hgk_gE k hk_le).1 hfac_nn
    linarith [show (η + 2 * Real.exp δ_max * (η + θ ^ (K - k))) * (B_g * p_rough ^ (k + 1)) =
      B_g * ((η + 2 * Real.exp δ_max * (η + θ ^ (K - k))) * p_rough ^ (k + 1)) by ring]
  have hsplit_sum : (∑ k ∈ Finset.range K,
        (η + 2 * Real.exp δ_max * (η + θ ^ (K - k))) * p_rough ^ (k + 1)) =
      (η * θ * ∑ k ∈ Finset.range K, p_rough ^ k) +
        (∑ k ∈ Finset.range K, 2 * Real.exp δ_max * p_rough ^ (k + 1) * θ ^ (K - k)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [θ]; rw [pow_succ]; ring
  have hgeom := geom_sum_le_two_fccr hp_nn hp_half K
  have hfirst : η * θ * (∑ k ∈ Finset.range K, p_rough ^ k) ≤ η := by
    have hm1 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hη_nn hθ_nn)
    nlinarith [hθ_half]
  have htel := telescope_theta_sum_fccr (Real.exp_nonneg δ_max) hp_nn K
  have htot : (∑ k ∈ Finset.range K,
        (η + 2 * Real.exp δ_max * (η + θ ^ (K - k))) * p_rough ^ (k + 1)) +
      p_rough ^ (K + 1) ≤ η + θ ^ (K + 1) := by
    rw [hsplit_sum]; linarith
  have hmul := mul_le_mul_of_nonneg_left htot hBg
  dsimp only [η] at hrec
  linarith

/-- **`FCCR3` (`closedForm_signed_centred_contraction_on_class`).**
    Full `1`-clean-group + `K`-rough-group closed-form centred contraction on any
    `ClassCondExpectTower`: for admissible `Φ` (`|Φ| ≤ B`, `|c| ≤ B`,
    `|T.E 1 ((Φ - c) * χ₀) ω| ≤ ε₁`) whose Group-`0` residual `(Φ - c)(1 - χ₀)` decomposes as
    `Ψ_pos - Ψ_neg` with `Ψ_pos, Ψ_neg ≥ 0` and `Ψ_pos + Ψ_neg ≤ 2 * B * (1 - χ₀)` (or separately
    bounded by `2 * B * (1 - χ₀)`),
    `|T.E M Φ ω₀ - T.globalE Φ| ≤ 2 * ε₁ + 4 * B * (η + θ ^ (K + 1))` under
    `θ = (1 + 2 * Real.exp δ_max) * p_rough ≤ 1 / 2`, with zero `r_tail` or `hχ_half` premises. -/
theorem closedForm_signed_centred_contraction_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m_base K M : ℕ) (h1M : 1 ≤ M) (hKM : m_base + K ≤ M)
    {Φ χ₀ Ψ_pos Ψ_neg : Ω → ℝ} {χ : ℕ → Ω → ℝ} {B c ε₁ δ_max p_rough : ℝ}
    (hB : 0 ≤ B) (hδ_max : 0 ≤ δ_max) (hp_nn : 0 ≤ p_rough)
    (hθ_half : (1 + 2 * Real.exp δ_max) * p_rough ≤ 1 / 2)
    (hΦa : T.Adm Φ) (hχ₀a : T.Adm χ₀)
    (hpos_a : T.Adm Ψ_pos) (hneg_a : T.Adm Ψ_neg)
    (hχa : ∀ k < K, T.Adm (χ k))
    (hΦ_bd : ∀ ω, |Φ ω| ≤ B) (hc_bd : |c| ≤ B)
    (hχ₀_bd : ∀ ω, 0 ≤ χ₀ ω ∧ χ₀ ω ≤ 1)
    (hχ : ∀ k < K, ∀ ω, 0 ≤ χ k ω ∧ χ k ω ≤ 1)
    (hclean0 : ∀ ω, |T.E 1 (fun ω' ↦ (Φ ω' - c) * χ₀ ω') ω| ≤ ε₁)
    (hΨ_decomp : ∀ ω, (Φ ω - c) * (1 - χ₀ ω) = Ψ_pos ω - Ψ_neg ω)
    (hpos_bd : ∀ ω, 0 ≤ Ψ_pos ω ∧ Ψ_pos ω ≤ 2 * B * (1 - χ₀ ω))
    (hneg_bd : ∀ ω, 0 ≤ Ψ_neg ω ∧ Ψ_neg ω ≤ 2 * B * (1 - χ₀ ω))
    (hrat_prod : ∀ a j, a ≤ j → j < K →
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + j) (χ j) ω₀ ≤
          T.E (m_base + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ∧
        T.E (m_base + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + j) (χ j) ω₀)
    (hrat_pos : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + k) (χ k) ω₀ ≤
          T.E (m_base + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
        T.E (m_base + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + k) (χ k) ω₀)
    (hrat_neg : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (m_base + k) (χ k) ω₀ ≤
          T.E (m_base + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
        T.E (m_base + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
          Real.exp δ_max * μ * T.E (m_base + k) (χ k) ω₀)
    (ω₀ : Ω)
    (hprod_bd : ∀ a b, a ≤ b → b ≤ K →
      T.globalE (roughRangeProd χ a b) ≤ p_rough ^ (b - a) ∧
      T.E M (roughRangeProd χ a b) ω₀ ≤ p_rough ^ (b - a))
    (hjoint0_bd : ∀ k ≤ K,
      T.globalE (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ≤ p_rough ^ (k + 1) ∧
      T.E M (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ω₀ ≤ p_rough ^ (k + 1)) :
    let θ := (1 + 2 * Real.exp δ_max) * p_rough
    let η := 4 * Real.exp δ_max * (Real.exp δ_max - 1)
    |T.E M Φ ω₀ - T.globalE Φ| ≤ 2 * ε₁ + 4 * B * (η + θ ^ (K + 1)) := by
  intro θ η
  obtain ⟨_, _, hgrp0⟩ := cleanGroup_centered_reduction_on_class T hΦa hχ₀a hΦ_bd hc_bd
    hχ₀_bd hclean0
  have h0_step := hgrp0 h1M ω₀
  have hpos := closedForm_nonnegRough_contraction_on_class T m_base K M hKM
    (by linarith : 0 ≤ 2 * B) hδ_max hp_nn hθ_half hpos_a hχ₀a hχa hχ hpos_bd
    hrat_prod hrat_pos ω₀ hprod_bd hjoint0_bd
  have hneg := closedForm_nonnegRough_contraction_on_class T m_base K M hKM
    (by linarith : 0 ≤ 2 * B) hδ_max hp_nn hθ_half hneg_a hχ₀a hχa hχ hneg_bd
    hrat_prod hrat_neg ω₀ hprod_bd hjoint0_bd
  have hΨ_eq : (fun ω ↦ (Φ ω - c) * (1 - χ₀ ω)) = fun ω ↦ Ψ_pos ω - Ψ_neg ω :=
    funext hΨ_decomp
  rw [hΨ_eq, T.E_sub M hpos_a hneg_a ω₀, T.globalE_sub hpos_a hneg_a] at h0_step
  set A := T.E M Φ ω₀ - T.globalE Φ
  set P := T.E M Ψ_pos ω₀ - T.globalE Ψ_pos
  set N := T.E M Ψ_neg ω₀ - T.globalE Ψ_neg
  have hid : A = (A - (P - N)) + P - N := by ring
  have h1 : |A| ≤ |A - (P - N)| + |P| + |N| := by
    conv_lhs => rw [hid]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h2 : (T.E M Ψ_pos ω₀ - T.E M Ψ_neg ω₀) - (T.globalE Ψ_pos - T.globalE Ψ_neg) = P - N := by
    dsimp only [P, N]; ring
  rw [h2] at h0_step
  dsimp only [η, θ] at hpos hneg ⊢
  linarith

end

end Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
