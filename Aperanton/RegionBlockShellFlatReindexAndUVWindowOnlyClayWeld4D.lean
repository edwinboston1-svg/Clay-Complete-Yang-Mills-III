/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
import Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
import Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
import Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D

/-!
# Concentric 4D Block-Shell Flat-Box Reindexing, Iterated Trilinear 16^{-K} Pickup Fading, and
# UV-Window-Only Clay-Complete Correlator Finish-Line Weld

## What this file proves

* RBSH1 (`concentricBlockBall4D`, `concentricBlockShell4D`, `concentricOuterShells4D`,
  `concentricShellDim4D`, `concentricBlockShell_n_eq_singleton`,
  `concentricBlockBall_biUnion_disjoint`, `regBlockFibreDim_concentricBall_eq_flatDim`,
  `regCoordPairEquiv4D`, `concentricBallChartEquivFlatDim`,
  `flatHead_concentricBallChartEquiv_reads_originShell`,
  `boxProbExpect_concentricBall_eq_flatDim`).
  Partitions the concentric block ball around a coarse block center into n + 1 disjoint shells
  ordered from the outermost shell (index 0) to the origin block singleton (index n), proves its
  regional chart dimension equals flatDim of the shell dimensions, and constructs the shell-ordered
  coordinate equivalence carrying the regional chart box expectation onto the flat layered box with
  flatHead reading only the origin block.
* RBSH2 (`concentricShell_adj_or_outerBoundary_of_dist_le_one`,
  `regActiveCoarseLinks_concentricBall_shell_locality`).
  Proves that any two coarse blocks within supremum torus distance 1 either belong to the same or
  adjacent concentric shells, or, when one lies inside the ball and the other outside, meet the
  ball exclusively in the outermost shell (index 0); applies this to every active coarse link of
  the concentric block ball.
* RBSH3 (`iterTrilinearLift4D`, `iterTrilinearLift4D_plaqCurl_sup_and_sq_sixteen_pow`,
  `iterTrilinearLift4D_plaqCurl_sum_sq_le_one`, `sixteen_inv_pow_le_radius_inv_pow4`).
  Iterates the 4D trilinear half-link cochain subdivision lift across K dyadic doublings, proving
  pointwise plaquette curl contraction by (1 / 4)^K, pointwise squared curl contraction by
  (1 / 16)^K (at most 32^4 / R^4 when R <= 32 * 2^K), and global l^2 curl preservation with
  factor 1 across all K.
* RBSH4 (`CoverUVWindowGoodEventTwoLoopLayer2AHyp`,
  `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`, `uvWindowGoodEvent_of_uvWindowSpanningCutSet`,
  `clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget`,
  `clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_layer3B`,
  `uvWindowMGF_zero_beta_satisfied`).
  Replaces the torus-sixteenth far-geometry hypothesis across the correlator Clay-complete routes
  by an ultraviolet-window-only annulus MGF hypothesis restricted strictly to
  1 <= R and R * a_m <= delta_uv / 16 (zero shells past delta_uv / 16), and verifies degenerate
  zero-coupling satisfaction at M_mgf = 1.

## Domain of the theorems

RBSH1 and RBSH2 hold on arbitrary 4D coarse boxes Nc with Nf = 2 * Nc and any compact connected
simple Lie group (G, L). RBSH3 holds on arbitrary real normed spaces across all dyadic levels K.
RBSH4 holds for compact connected simple Lie groups (simply connected where Layer-3B lattice-limit
discharges require simply connectedness) with a faithful carrier representation.
GRADE AT ENTRY (2026-12-08, the desk; root 883).

WHAT IT PROVES.
(1) RBSH1 (concentricBlockBall4D, concentricBlockShell4D, concentricOuterShells4D,
    concentricShellDim4D, concentricBlockShell_n_eq_singleton,
    concentricBlockBall_biUnion_disjoint, regBlockFibreDim_concentricBall_eq_flatDim,
    regCoordPairEquiv4D, concentricBallChartEquivFlatDim,
    flatHead_concentricBallChartEquiv_reads_originShell,
    boxProbExpect_concentricBall_eq_flatDim). With no analytic premise: the ball of blocks of
    radius n (supremum distance) around a block z0 is the disjoint union of n + 1 shells, the
    shell 0 outermost and the shell n the block z0; the dimension of the regional chart of
    the ball is flatDim of the shell dimensions; a bijection of the chart coordinates in the
    order of the shells, under which flatHead reads the coordinates of the block z0 only;
    and boxProbExpect of the regional chart box is boxProbExpect on the flat layered box
    through that bijection (root 871's reindexing).
(2) RBSH2 (concentricShell_adj_or_outerBoundary_of_dist_le_one,
    regActiveCoarseLinks_concentricBall_shell_locality). With no analytic premise: two
    blocks at distance at most 1 lie in the same shell or in two neighbouring shells; a
    block of the ball at distance at most 1 from a block outside it lies in the shell 0;
    every active coarse link of the ball has both ends in one shell or two neighbouring
    shells, or leaves the ball through the shell 0.
(3) RBSH3 (iterTrilinearLift4D, iterTrilinearLift4D_plaqCurl_sup_and_sq_sixteen_pow,
    iterTrilinearLift4D_plaqCurl_sum_sq_le_one, sixteen_inv_pow_le_radius_inv_pow4). With no
    analytic premise, a statement of the lift (no measure): for the K-fold iterate of root
    864's trilinear half-link lift, if every coarse plaquette curl has norm at most M_curl,
    every fine plaquette curl has norm at most (1/4)^K M_curl and square at most
    (1/16)^K M_curl^2; the sum of the squared curls does not grow; and
    (1/16)^K <= 32^4 / R^4 when 1 <= R <= 32 * 2^K.
(4) RBSH4. TWO HYPOTHESIS BUNDLES: CoverUVWindowGoodEventTwoLoopLayer2AHyp (constants and
    good events with: the bound hmgf on the good event for radii inside the short-distance
    window only; the weight of the complement at most C_lf exp(-kappaBanachUV R) inside the
    window; the midpoint clause of the site correlators with a rotation-invariant kernel;
    the two-loop match of the two-point function; the floor of the fourth cumulant) and
    CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp (the same for the spanning-cut-set good
    event, with no slot for the complement). uvWindowGoodEvent_of_uvWindowSpanningCutSet:
    along a divergent schedule the second bundle gives the first (the complement by the
    library's spanningCutSet_hlf_discharge_of_tendsto_atTop).
    TWO IMPLICATIONS, each hypothesis an argument of the theorem and none discharged in the
    module:
    clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget: FROM a
    cold positive schedule, the first bundle for every K and LatticeLimitTargetHyp for every
    K, Nonempty (ClayCompleteCorrelatorYangMills4D G L);
    clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_layer3B: FROM the step form of
    the first input (hstep), the spanning-cut-set bundle along dyadicLastColdSchedule
    (huv_span) and one of three Layer-3B forms (h3B), for a simply connected group with a
    faithful carrier, the same conclusion.
    uvWindowMGF_zero_beta_satisfied: at beta = 0 the window inequality holds for every
    radius, every measurable event and every M_mgf >= 1.

WHAT RBSH4 ADDS to the rows SCHF3c and SAF3 of the library: one named bundle whose hmgf
clause asks the radii of the short-distance window only; no shell past delta_uv / 16 and no
FarGeometryIncrementHyp is among its hypotheses. The bundle huv_span holds hmgf in the
window together with the midpoint clause, the two-loop match and the cumulant floor.

THE DOMAIN OF ITS THEOREMS. RBSH1, RBSH2: every coarse box Nc with Nf = 2 Nc and every
compact connected simple Lie group. RBSH3: every seminormed real space and every K. RBSH4:
compact connected simple Lie groups with a faithful carrier (simply connected for the
second implication), on the schedules named in the hypotheses. It binds ymExpect4D in the
bundles and in the check at beta = 0.

THE CONTROL WORKS: the forged file claims that a block of an inner shell (the shell 1 of
the ball of radius 2 on the box of side 8) is at supremum distance at most 1 from a block
outside the ball; `decide` proves the claimed proposition false, LEAN_RC=1; the file also
holds the proof that RBSH2 would give False from that claim.

Every one of the twenty-three names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UnboundedCold
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.FullMeasureAlgebraicCollarContinuumSO4RepairAndDegenerateCheck4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

noncomputable section

/-!
## Section 1 (`RBSH1`): Concentric 4D Block-Shell Partition and Shell-Ordered `flatDim` Bijection
-/

/-- Concentric coarse-block `ℓ^∞` ball `{ z : Site4D Nc | siteInfDist z₀ z ≤ n }`. -/
def concentricBlockBall4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) : Finset (Site4D Nc) :=
  Finset.univ.filter fun z ↦ siteInfDist z₀ z ≤ n

/-- Concentric `1`-block shell `k` (`0 ≤ k ≤ n`) ordered from outermost (`k = 0`,
    `siteInfDist z₀ z = n`) to innermost (`k = n`, `siteInfDist z₀ z = 0`). -/
def concentricBlockShell4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n k : ℕ) : Finset (Site4D Nc) :=
  if k ≤ n then Finset.univ.filter fun z ↦ siteInfDist z₀ z = n - k else ∅

/-- Union of the `j + 1` outermost concentric block shells `0, …, j`. -/
def concentricOuterShells4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n j : ℕ) : Finset (Site4D Nc) :=
  (Finset.range (j + 1)).biUnion (concentricBlockShell4D z₀ n)

/-- Regional chart dimension of shell `k` inside `concentricBlockBall4D z₀ n`. -/
abbrev concentricShellDim4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n k : ℕ) : ℕ :=
  regBlockFibreDim L hNf (concentricBlockShell4D z₀ n k)

private lemma siteInfDist_eq_zero_iff_rbsh {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x y : Site4D N) : siteInfDist x y = 0 ↔ x = y := by
  constructor
  · intro h0
    funext μ
    have hμ : torusCoordDist (N μ) (x μ) (y μ) ≤ 0 := by
      rw [← h0]
      exact Finset.le_sup (f := fun ρ : Fin 4 ↦ torusCoordDist (N ρ) (x ρ) (y ρ))
        (Finset.mem_univ μ)
    have heq0 : torusCoordDist (N μ) (x μ) (y μ) = 0 := Nat.eq_zero_of_le_zero hμ
    unfold torusCoordDist at heq0
    rcases min_cases (x μ - y μ).val (y μ - x μ).val with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at heq0
      exact sub_eq_zero.mp ((ZMod.val_eq_zero (x μ - y μ)).mp heq0)
    · rw [hm] at heq0
      exact (sub_eq_zero.mp ((ZMod.val_eq_zero (y μ - x μ)).mp heq0)).symm
  · rintro rfl
    exact siteInfDist_self x

/-- **`RBSH1` (`concentricBlockShell_n_eq_singleton`).**
    The innermost shell `k = n` is the singleton `{z₀}` of the origin block. -/
theorem concentricBlockShell_n_eq_singleton
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) :
    concentricBlockShell4D z₀ n n = {z₀} := by
  ext z
  simp only [concentricBlockShell4D, le_rfl, ↓reduceIte, Nat.sub_self, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, siteInfDist_eq_zero_iff_rbsh]
  exact eq_comm

/-- **`RBSH1` (`concentricBlockBall_biUnion_disjoint`).**
    `concentricBlockBall4D z₀ n` is the pairwise-disjoint union of the `n + 1` concentric shells
    `concentricBlockShell4D z₀ n k` (`k ∈ range (n + 1)`). -/
theorem concentricBlockBall_biUnion_disjoint
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ) :
    (Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint (concentricBlockShell4D z₀ n k₁) (concentricBlockShell4D z₀ n k₂)) ∧
    concentricOuterShells4D z₀ n n = concentricBlockBall4D z₀ n := by
  refine ⟨fun k₁ k₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_, ?_⟩
  · unfold concentricBlockShell4D at hz₁ hz₂
    split_ifs at hz₁ with hk₁
    · split_ifs at hz₂ with hk₂
      · have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        omega
      · exact Finset.notMem_empty z hz₂
    · exact Finset.notMem_empty z hz₁
  · ext z
    simp only [concentricOuterShells4D, Finset.mem_biUnion, Finset.mem_range,
      concentricBlockBall4D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hz⟩
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      simp only [concentricBlockShell4D, hkn, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hz
      omega
    · intro hle
      refine ⟨n - siteInfDist z₀ z, by omega, ?_⟩
      have hkn : n - siteInfDist z₀ z ≤ n := Nat.sub_le n _
      simp only [concentricBlockShell4D, hkn, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      omega

private lemma concentricOuterShells4D_zero {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) :
    concentricOuterShells4D z₀ n 0 = concentricBlockShell4D z₀ n 0 := by
  simp [concentricOuterShells4D]

private lemma concentricOuterShells4D_succ {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n j : ℕ) :
    concentricOuterShells4D z₀ n (j + 1) =
      concentricBlockShell4D z₀ n (j + 1) ∪ concentricOuterShells4D z₀ n j ∧
    Disjoint (concentricBlockShell4D z₀ n (j + 1)) (concentricOuterShells4D z₀ n j) := by
  have hpw := (concentricBlockBall_biUnion_disjoint z₀ n).1
  refine ⟨?_, ?_⟩
  · unfold concentricOuterShells4D
    rw [Finset.range_add_one, Finset.biUnion_insert]
  · unfold concentricOuterShells4D
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hz₂
    have hne : j + 1 ≠ k := by
      have hlt : k < j + 1 := Finset.mem_range.mp hk
      omega
    exact Finset.disjoint_left.mp (hpw hne) hz₁ hzk

private lemma regBlockFibreDim_union_disjoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Λ₁ Λ₂ : Finset (Site4D Nc)} (hdisj : Disjoint Λ₁ Λ₂) :
    regBlockFibreDim L hNf (Λ₁ ∪ Λ₂) =
      regBlockFibreDim L hNf Λ₁ + regBlockFibreDim L hNf Λ₂ := by
  unfold regBlockFibreDim
  rw [card_nonTreeIn4D_eq_fortyNine_mul, card_nonTreeIn4D_eq_fortyNine_mul,
    card_nonTreeIn4D_eq_fortyNine_mul, Finset.card_union_of_disjoint hdisj]
  ring

private lemma regBlockFibreDim_outerShells_eq_flatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) :
    ∀ j : ℕ, regBlockFibreDim L hNf (concentricOuterShells4D z₀ n j) =
      flatDim (concentricShellDim4D L hNf z₀ n) j
  | 0 => by
      rw [concentricOuterShells4D_zero]
      rfl
  | j + 1 => by
      obtain ⟨hun, hdisj⟩ := concentricOuterShells4D_succ z₀ n j
      rw [hun, regBlockFibreDim_union_disjoint L hNf hdisj,
        regBlockFibreDim_outerShells_eq_flatDim L hNf z₀ n j]
      rfl

/-- **`RBSH1` (`regBlockFibreDim_concentricBall_eq_flatDim`).**
    The regional chart dimension of `concentricBlockBall4D z₀ n` equals
    `flatDim (concentricShellDim4D L hNf z₀ n) n`. -/
theorem regBlockFibreDim_concentricBall_eq_flatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) :
    regBlockFibreDim L hNf (concentricBlockBall4D z₀ n) =
      flatDim (concentricShellDim4D L hNf z₀ n) n := by
  rw [← (concentricBlockBall_biUnion_disjoint z₀ n).2]
  exact regBlockFibreDim_outerShells_eq_flatDim L hNf z₀ n n

/-- Coordinate-pair bijection `(NonTreeIn4D Nc Nf hNf Λ × Fin (blockFibreLieDim L)) ≃
    Fin (regBlockFibreDim L hNf Λ)`. -/
def regCoordPairEquiv4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    (NonTreeIn4D Nc Nf hNf Λ × Fin (blockFibreLieDim L)) ≃
      Fin (regBlockFibreDim L hNf Λ) :=
  have hm_pos : 0 < blockFibreLieDim L := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
      three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))
    omega
  ((regNonTreeIndexEquiv hNf Λ).prodCongr (Equiv.refl (Fin (blockFibreLieDim L)))).trans
    { toFun := fun p ↦ ⟨p.1.1 * blockFibreLieDim L + p.2.1, by
        have hk : p.1.1 + 1 ≤ Fintype.card (NonTreeIn4D Nc Nf hNf Λ) := p.1.2
        have hj : p.2.1 < blockFibreLieDim L := p.2.2
        have hmul := Nat.mul_le_mul_right (blockFibreLieDim L) hk
        change p.1.1 * blockFibreLieDim L + p.2.1 <
          Fintype.card (NonTreeIn4D Nc Nf hNf Λ) * blockFibreLieDim L
        nlinarith⟩
      invFun := fun idx ↦
        (⟨idx.1 / blockFibreLieDim L, (Nat.div_lt_iff_lt_mul hm_pos).mpr idx.2⟩,
         ⟨idx.1 % blockFibreLieDim L, Nat.mod_lt idx.1 hm_pos⟩)
      left_inv := fun ⟨k, j⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt j.2, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      right_inv := fun idx ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm (idx.1 / blockFibreLieDim L) (blockFibreLieDim L),
          Nat.div_add_mod] }

private def nonTreeUnionSplitEquiv_rbsh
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
  left_inv u := by
    dsimp only
    split_ifs with h1 <;> rfl
  right_inv s := by
    cases s with
    | inl u₁ =>
        dsimp only
        rw [dite_eq_left u₁.2]
    | inr u₂ =>
        have hnot1 : fineBlock4D hNf u₂.1.1.1 ∉ Λ₁ :=
          Finset.disjoint_right.mp hdisj u₂.2
        dsimp only
        rw [dite_eq_right hnot1]

private def outerShellsPairToFlatEquiv_rbsh
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) :
    ∀ j : ℕ,
      (NonTreeIn4D Nc Nf hNf (concentricOuterShells4D z₀ n j) × Fin (blockFibreLieDim L)) ≃
        Fin (flatDim (concentricShellDim4D L hNf z₀ n) j)
  | 0 =>
      let h0 := concentricOuterShells4D_zero z₀ n
      let eSub : NonTreeIn4D Nc Nf hNf (concentricOuterShells4D z₀ n 0) ≃
          NonTreeIn4D Nc Nf hNf (concentricBlockShell4D z₀ n 0) :=
        { toFun := fun u ↦ ⟨u.1, h0 ▸ u.2⟩
          invFun := fun u ↦ ⟨u.1, h0.symm ▸ u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      (eSub.prodCongr (Equiv.refl _)).trans
        (regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ n 0))
  | j + 1 =>
      let hs := concentricOuterShells4D_succ z₀ n j
      let eSplit := nonTreeUnionSplitEquiv_rbsh hNf hs.1 hs.2
      ((eSplit.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
        (((regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ n (j + 1))).sumCongr
          (outerShellsPairToFlatEquiv_rbsh L hNf z₀ n j)).trans finSumFinEquiv)

/-- **`RBSH1` (`concentricBallChartEquivFlatDim`).**
    Shell-ordered coordinate bijection between
    `Fin (regBlockFibreDim L hNf (concentricBlockBall4D z₀ n))`
    and `Fin (flatDim (concentricShellDim4D L hNf z₀ n) n)` placing the origin shell `k = n`
    (`{z₀}`) into `flatHead` and each shell `k` into layer `k`. -/
def concentricBallChartEquivFlatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ) :
    Fin (regBlockFibreDim L hNf (concentricBlockBall4D z₀ n)) ≃
      Fin (flatDim (concentricShellDim4D L hNf z₀ n) n) :=
  let hball := (concentricBlockBall_biUnion_disjoint z₀ n).2
  let eBall : NonTreeIn4D Nc Nf hNf (concentricBlockBall4D z₀ n) ≃
      NonTreeIn4D Nc Nf hNf (concentricOuterShells4D z₀ n n) :=
    { toFun := fun u ↦ ⟨u.1, hball.symm ▸ u.2⟩
      invFun := fun u ↦ ⟨u.1, hball ▸ u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ n)).symm.trans
    ((eBall.prodCongr (Equiv.refl _)).trans (outerShellsPairToFlatEquiv_rbsh L hNf z₀ n n))

/-- **`RBSH1` (`flatHead_concentricBallChartEquiv_reads_originShell`).**
    Under `concentricBallChartEquivFlatDim`, `flatHead` reads exclusively the non-tree coordinates
    whose coarse block is `z₀` (if `x` and `y` agree on all coordinates of block `z₀`, their
    reindexed `flatHead` vectors are identical). -/
theorem flatHead_concentricBallChartEquiv_reads_originShell
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    (x y : Fin (regBlockFibreDim L hNf (concentricBlockBall4D z₀ n)) → ℝ)
    (horig : ∀ (u : NonTreeIn4D Nc Nf hNf (concentricBlockBall4D z₀ n))
      (r : Fin (blockFibreLieDim L)),
      fineBlock4D hNf u.1.1.1 = z₀ →
      x (regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ n) (u, r)) =
        y (regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ n) (u, r))) :
    let e := concentricBallChartEquivFlatDim L hNf z₀ n
    let D := concentricShellDim4D L hNf z₀ n
    flatHead D n (fun idx ↦ x (e.symm idx)) =
      flatHead D n (fun idx ↦ y (e.symm idx)) := by
  dsimp only
  funext i
  cases n with
  | zero =>
      let e := concentricBallChartEquivFlatDim L hNf z₀ 0
      change x (e.symm i) = y (e.symm i)
      set p := (regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ 0 0)).symm i
      have hi : i = regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ 0 0) p :=
        ((regCoordPairEquiv4D L hNf _).apply_symm_apply i).symm
      have hz0 : fineBlock4D hNf p.1.1.1.1 = z₀ := by
        have hm : fineBlock4D hNf p.1.1.1.1 ∈ ({z₀} : Finset (Site4D Nc)) :=
          concentricBlockShell_n_eq_singleton z₀ 0 ▸ p.1.2
        exact Finset.mem_singleton.mp hm
      have hsymm : e.symm i =
          regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ 0)
            (⟨p.1.1, by
              rw [← (concentricBlockBall_biUnion_disjoint z₀ 0).2, concentricOuterShells4D_zero]
              exact p.1.2⟩, p.2) := by
        refine e.symm_apply_eq.mpr ?_
        dsimp [e, concentricBallChartEquivFlatDim, outerShellsPairToFlatEquiv_rbsh]
        rw [(regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ 0)).symm_apply_apply]
        exact hi
      rw [hsymm]
      exact horig _ p.2 hz0
  | succ m =>
      let e := concentricBallChartEquivFlatDim L hNf z₀ (m + 1)
      let idx : Fin (flatDim (concentricShellDim4D L hNf z₀ (m + 1)) (m + 1)) :=
        Fin.castAdd (flatDim (concentricShellDim4D L hNf z₀ (m + 1)) m) i
      change x (e.symm idx) = y (e.symm idx)
      set p := (regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1))).symm i
      have hi : i = regCoordPairEquiv4D L hNf
          (concentricBlockShell4D z₀ (m + 1) (m + 1)) p :=
        ((regCoordPairEquiv4D L hNf _).apply_symm_apply i).symm
      have hz0 : fineBlock4D hNf p.1.1.1.1 = z₀ := by
        have hm : fineBlock4D hNf p.1.1.1.1 ∈ ({z₀} : Finset (Site4D Nc)) :=
          concentricBlockShell_n_eq_singleton z₀ (m + 1) ▸ p.1.2
        exact Finset.mem_singleton.mp hm
      have hu_ball : fineBlock4D hNf p.1.1.1.1 ∈ concentricBlockBall4D z₀ (m + 1) := by
        rw [← (concentricBlockBall_biUnion_disjoint z₀ (m + 1)).2,
          (concentricOuterShells4D_succ z₀ (m + 1) m).1]
        exact Finset.mem_union_left _ p.1.2
      have hsymm : e.symm idx =
          regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ (m + 1))
            (⟨p.1.1, hu_ball⟩, p.2) := by
        refine e.symm_apply_eq.mpr ?_
        have h1 : e (regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ (m + 1))
            (⟨p.1.1, hu_ball⟩, p.2)) =
          finSumFinEquiv
            (((regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1))).sumCongr
              (outerShellsPairToFlatEquiv_rbsh L hNf z₀ (m + 1) m))
              (Equiv.sumProdDistrib _ _ _
                (nonTreeUnionSplitEquiv_rbsh hNf
                  (concentricOuterShells4D_succ z₀ (m + 1) m).1
                  (concentricOuterShells4D_succ z₀ (m + 1) m).2
                  ⟨p.1.1,
                    (concentricBlockBall_biUnion_disjoint z₀ (m + 1)).2.symm ▸ hu_ball⟩,
                  p.2))) := by
          dsimp only [e, concentricBallChartEquivFlatDim, Equiv.trans_apply]
          rw [(regCoordPairEquiv4D L hNf (concentricBlockBall4D z₀ (m + 1))).symm_apply_apply]
          rfl
        have hsplit : nonTreeUnionSplitEquiv_rbsh hNf
            (concentricOuterShells4D_succ z₀ (m + 1) m).1
            (concentricOuterShells4D_succ z₀ (m + 1) m).2
            ⟨p.1.1, (concentricBlockBall_biUnion_disjoint z₀ (m + 1)).2.symm ▸ hu_ball⟩ =
          Sum.inl p.1 := by
          unfold nonTreeUnionSplitEquiv_rbsh
          dsimp only [Equiv.coe_fn_mk]
          rw [dite_eq_left p.1.2]
        have h2 : finSumFinEquiv
            (((regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1))).sumCongr
              (outerShellsPairToFlatEquiv_rbsh L hNf z₀ (m + 1) m))
              (Equiv.sumProdDistrib _ _ _
                (nonTreeUnionSplitEquiv_rbsh hNf
                  (concentricOuterShells4D_succ z₀ (m + 1) m).1
                  (concentricOuterShells4D_succ z₀ (m + 1) m).2
                  ⟨p.1.1,
                    (concentricBlockBall_biUnion_disjoint z₀ (m + 1)).2.symm ▸ hu_ball⟩,
                  p.2))) =
            finSumFinEquiv
              (((regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1))).sumCongr
                (outerShellsPairToFlatEquiv_rbsh L hNf z₀ (m + 1) m))
                (Equiv.sumProdDistrib _ _ _ (Sum.inl p.1, p.2))) :=
          congrArg (fun s ↦ finSumFinEquiv
            (((regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1))).sumCongr
              (outerShellsPairToFlatEquiv_rbsh L hNf z₀ (m + 1) m))
              (Equiv.sumProdDistrib _ _ _ (s, p.2)))) hsplit
        have h3 : finSumFinEquiv
            (((regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1))).sumCongr
              (outerShellsPairToFlatEquiv_rbsh L hNf z₀ (m + 1) m))
              (Equiv.sumProdDistrib _ _ _ (Sum.inl p.1, p.2))) =
            Fin.castAdd (flatDim (concentricShellDim4D L hNf z₀ (m + 1)) m)
              (regCoordPairEquiv4D L hNf (concentricBlockShell4D z₀ (m + 1) (m + 1)) p) := rfl
        exact (congrArg
          (Fin.castAdd (flatDim (concentricShellDim4D L hNf z₀ (m + 1)) m)) hi).trans
          (h1.trans (h2.trans h3)).symm
      rw [hsymm]
      exact horig _ p.2 hz0

/-- **`RBSH1` (`boxProbExpect_concentricBall_eq_flatDim`).**
    Carries `boxProbExpect` on `concentricBlockBall4D z₀ n` directly onto the layered flat box
    `Fin (flatDim (concentricShellDim4D L hNf z₀ n) n) → ℝ` via
    `concentricBallChartEquivFlatDim`. -/
theorem boxProbExpect_concentricBall_eq_flatDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n : ℕ)
    {a b : ℝ} (hab : a ≤ b)
    {W φ : (Fin (regBlockFibreDim L hNf (concentricBlockBall4D z₀ n)) → ℝ) → ℝ}
    (hW : Continuous W) (hφ : Continuous φ) :
    let e := concentricBallChartEquivFlatDim L hNf z₀ n
    boxProbExpect (regBlockFibreDim L hNf (concentricBlockBall4D z₀ n)) a b W φ =
      boxProbExpect (flatDim (concentricShellDim4D L hNf z₀ n) n) a b
        (fun z ↦ W (fun i ↦ z (e i))) (fun z ↦ φ (fun i ↦ z (e i))) := by
  intro e
  exact (boxProbExpect_reindex hab e.symm hW hφ).symm

/-!
## Section 2 (`RBSH2`): Nearest-Neighbor Shell Locality and Outermost-Shell Exterior Separation
-/

/-- **`RBSH2` (`concentricShell_adj_or_outerBoundary_of_dist_le_one`).**
    For any `z₁, z₂ : Site4D Nc` with `siteInfDist z₁ z₂ ≤ 1`:
    1. If `z₁ ∈ concentricBlockShell4D z₀ n k₁` and
       `z₂ ∈ concentricBlockShell4D z₀ n k₂`, then
       `k₁ = k₂ ∨ k₁ + 1 = k₂ ∨ k₂ + 1 = k₁`;
    2. If `z₁ ∈ concentricBlockBall4D z₀ n` and `z₂ ∉ concentricBlockBall4D z₀ n`, then
       `z₁ ∈ concentricBlockShell4D z₀ n 0` (`siteInfDist z₀ z₁ = n`). -/
theorem concentricShell_adj_or_outerBoundary_of_dist_le_one
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ)
    {z₁ z₂ : Site4D Nc} (hdist : siteInfDist z₁ z₂ ≤ 1) :
    (∀ {k₁ k₂ : ℕ},
      z₁ ∈ concentricBlockShell4D z₀ n k₁ →
      z₂ ∈ concentricBlockShell4D z₀ n k₂ →
      k₁ = k₂ ∨ k₁ + 1 = k₂ ∨ k₂ + 1 = k₁) ∧
    (z₁ ∈ concentricBlockBall4D z₀ n →
      z₂ ∉ concentricBlockBall4D z₀ n →
      z₁ ∈ concentricBlockShell4D z₀ n 0) := by
  have htri12 : siteInfDist z₀ z₂ ≤ siteInfDist z₀ z₁ + 1 :=
    (siteInfDist_triangle z₀ z₁ z₂).trans (Nat.add_le_add_left hdist _)
  have htri21 : siteInfDist z₀ z₁ ≤ siteInfDist z₀ z₂ + 1 := by
    have hsym : siteInfDist z₂ z₁ ≤ 1 := by rwa [siteInfDist_symm]
    exact (siteInfDist_triangle z₀ z₂ z₁).trans (Nat.add_le_add_left hsym _)
  refine ⟨fun {k₁ k₂} hz₁ hz₂ ↦ ?_, fun hz₁_in hz₂_out ↦ ?_⟩
  · unfold concentricBlockShell4D at hz₁ hz₂
    split_ifs at hz₁ with hk₁
    · split_ifs at hz₂ with hk₂
      · have hd1 := (Finset.mem_filter.mp hz₁).2
        have hd2 := (Finset.mem_filter.mp hz₂).2
        omega
      · exact absurd hz₂ (Finset.notMem_empty z₂)
    · exact absurd hz₁ (Finset.notMem_empty z₁)
  · simp only [concentricBlockBall4D, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hz₁_in hz₂_out
    simp only [concentricBlockShell4D, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- **`RBSH2` (`regActiveCoarseLinks_concentricBall_shell_locality`).**
    Every active coarse link `ℓ` of `concentricBlockBall4D z₀ n` either:
    1. has both endpoints inside `concentricBlockBall4D z₀ n` in the same or adjacent shells
       (`|k₁ - k₂| ≤ 1`), or
    2. crosses between `concentricBlockBall4D z₀ n` and its complement, with its interior endpoint
       lying exclusively in the outermost shell `concentricBlockShell4D z₀ n 0`. -/
theorem regActiveCoarseLinks_concentricBall_shell_locality
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (n : ℕ)
    {ℓ : Link4D Nc} (hℓ : ℓ ∈ regActiveCoarseLinks Nc (concentricBlockBall4D z₀ n)) :
    (∃ k₁ k₂ : ℕ, k₁ ≤ n ∧ k₂ ≤ n ∧
      ℓ.1 ∈ concentricBlockShell4D z₀ n k₁ ∧
      shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockShell4D z₀ n k₂ ∧
      (k₁ = k₂ ∨ k₁ + 1 = k₂ ∨ k₂ + 1 = k₁)) ∨
    (ℓ.1 ∈ concentricBlockShell4D z₀ n 0 ∧
      shiftSite4D ℓ.1 ℓ.2 ∉ concentricBlockBall4D z₀ n) ∨
    (shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockShell4D z₀ n 0 ∧
      ℓ.1 ∉ concentricBlockBall4D z₀ n) := by
  have hact := (Finset.mem_filter.mp hℓ).2
  have hd1 : siteInfDist ℓ.1 (shiftSite4D ℓ.1 ℓ.2) ≤ 1 :=
    siteInfDist_shiftSite4D_le_one ℓ.1 ℓ.2
  have hd2 : siteInfDist (shiftSite4D ℓ.1 ℓ.2) ℓ.1 ≤ 1 := by
    rw [siteInfDist_symm]; exact hd1
  obtain ⟨hadj, hbd1⟩ := concentricShell_adj_or_outerBoundary_of_dist_le_one z₀ n hd1
  obtain ⟨_, hbd2⟩ := concentricShell_adj_or_outerBoundary_of_dist_le_one z₀ n hd2
  by_cases h1 : ℓ.1 ∈ concentricBlockBall4D z₀ n
  · by_cases h2 : shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockBall4D z₀ n
    · left
      have hd_1 : siteInfDist z₀ ℓ.1 ≤ n := (Finset.mem_filter.mp h1).2
      have hd_2 : siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2) ≤ n := (Finset.mem_filter.mp h2).2
      set k₁ := n - siteInfDist z₀ ℓ.1
      set k₂ := n - siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2)
      have hk₁ : k₁ ≤ n := Nat.sub_le n _
      have hk₂ : k₂ ≤ n := Nat.sub_le n _
      have hm₁ : ℓ.1 ∈ concentricBlockShell4D z₀ n k₁ := by
        simp only [concentricBlockShell4D, hk₁, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and]
        omega
      have hm₂ : shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockShell4D z₀ n k₂ := by
        simp only [concentricBlockShell4D, hk₂, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and]
        omega
      exact ⟨k₁, k₂, hk₁, hk₂, hm₁, hm₂, hadj hm₁ hm₂⟩
    · exact Or.inr (Or.inl ⟨hbd1 h1 h2, h2⟩)
  · have h2 : shiftSite4D ℓ.1 ℓ.2 ∈ concentricBlockBall4D z₀ n := hact.resolve_left h1
    exact Or.inr (Or.inr ⟨hbd2 h2 h1, h1⟩)

/-!
## Section 3 (`RBSH3`): Iterated Trilinear Cochain Lift `16^{-K}` Quadratic Plaquette Pickup Fading
-/

private instance neZero_scaleBox4D_rbsh (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (K : ℕ) (μ : Fin 4) : NeZero (scaleBox4D K Nc μ) :=
  ⟨by
    rw [scaleBox4D_apply]
    exact Nat.mul_ne_zero (Nat.pos_of_ne_zero (pow_ne_zero K two_ne_zero)).ne'
      (NeZero.ne (Nc μ))⟩

/-- `K`-step iterated 4D trilinear half-link cochain subdivision lift from `Nc` to
    `scaleBox4D K Nc`. -/
def iterTrilinearLift4D {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (K : ℕ) → (Link4D Nc → E) → (Link4D (scaleBox4D K Nc) → E)
  | 0, Y => Y
  | K + 1, Y =>
      trilinearHalfLinkLift4D (Nc := scaleBox4D K Nc) (Nf := scaleBox4D (K + 1) Nc)
        (fun _ ↦ rfl) (iterTrilinearLift4D Nc K Y)

/-- **`RBSH3` (`iterTrilinearLift4D_plaqCurl_sup_and_sq_sixteen_pow`).**
    If `∀ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ≤ M_curl` (`0 ≤ M_curl`), then after `K`
    trilinear block lifts every fine plaquette `p : Plaquette4D (scaleBox4D K Nc)` satisfies
    `‖linPlaqCurl (iterTrilinearLift4D Nc K Y) p‖ ≤ (1 / 4)^K * M_curl` and
    `‖linPlaqCurl (iterTrilinearLift4D Nc K Y) p‖^2 ≤ (1 / 16)^K * M_curl^2`. -/
theorem iterTrilinearLift4D_plaqCurl_sup_and_sq_sixteen_pow
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Y : Link4D Nc → E) {M_curl : ℝ} (_hM_nn : 0 ≤ M_curl)
    (hY : ∀ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ≤ M_curl) (K : ℕ) :
    (∀ p : Plaquette4D (scaleBox4D K Nc),
      ‖linPlaqCurl (iterTrilinearLift4D Nc K Y) p‖ ≤ (1 / 4 : ℝ) ^ K * M_curl) ∧
    (∀ p : Plaquette4D (scaleBox4D K Nc),
      ‖linPlaqCurl (iterTrilinearLift4D Nc K Y) p‖ ^ 2 ≤
        (1 / 16 : ℝ) ^ K * M_curl ^ 2) := by
  have hsup : ∀ k : ℕ, ∀ p : Plaquette4D (scaleBox4D k Nc),
      ‖linPlaqCurl (iterTrilinearLift4D Nc k Y) p‖ ≤ (1 / 4 : ℝ) ^ k * M_curl := by
    intro k
    induction k with
    | zero =>
        intro p
        rw [pow_zero, one_mul]
        exact hY p
    | succ k ih =>
        intro p
        have hNf_k : ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ :=
          fun _ ↦ rfl
        let eqv := blockSiteEquiv (Nc := scaleBox4D k Nc)
          (Nf := scaleBox4D (k + 1) Nc) hNf_k
        let q := eqv.symm p.1
        have hp : p = (blockSite4D (Nf := scaleBox4D (k + 1) Nc) q.1 q.2, p.2) :=
          Prod.ext (eqv.apply_symm_apply p.1).symm rfl
        rw [hp]
        have hcurl : linPlaqCurl (iterTrilinearLift4D Nc (k + 1) Y)
            (blockSite4D (Nf := scaleBox4D (k + 1) Nc) q.1 q.2, p.2) =
          (1 / 4 : ℝ) • transversePlaqAvg4D (linPlaqCurl (iterTrilinearLift4D Nc k Y))
            q.1 q.2 p.2 :=
          trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf_k
            (iterTrilinearLift4D Nc k Y) q.1 q.2 p.2
        rw [hcurl]
        unfold transversePlaqAvg4D
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
        have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
        have hsum_le : ‖∑ ζ : Fin 4 → Bool,
            linPlaqCurl (iterTrilinearLift4D Nc k Y)
              (shiftSiteByMask q.1
                (maskAnd4D (Function.update (Function.update q.2 p.2.1.1 false) p.2.1.2 false)
                  ζ), p.2)‖ ≤
            16 * ((1 / 4 : ℝ) ^ k * M_curl) := by
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum fun ζ _ ↦ ih _).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul]
          norm_num
        calc (1 / 4 : ℝ) * ((1 / 16 : ℝ) * _)
            ≤ (1 / 4 : ℝ) * ((1 / 16 : ℝ) * (16 * ((1 / 4 : ℝ) ^ k * M_curl))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (by norm_num)
          _ = (1 / 4 : ℝ) ^ (k + 1) * M_curl := by rw [pow_succ]; ring
  refine ⟨hsup K, fun p ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsup K p) 2
  have heq : ((1 / 4 : ℝ) ^ K * M_curl) ^ 2 = (1 / 16 : ℝ) ^ K * M_curl ^ 2 := by
    rw [mul_pow, ← pow_mul, show (1 / 4 : ℝ) ^ (K * 2) = ((1 / 4 : ℝ) ^ 2) ^ K by
      rw [← pow_mul, mul_comm]]
    norm_num
  rwa [heq] at hsq

/-- **`RBSH3` (`iterTrilinearLift4D_plaqCurl_sum_sq_le_one`).**
    Across `K` trilinear block lifts, the global `ℓ^2` plaquette curl sum never grows
    (factor `1` across all `K : ℕ`). -/
theorem iterTrilinearLift4D_plaqCurl_sum_sq_le_one
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (Y : Link4D Nc → E) (K : ℕ) :
    (∑ p : Plaquette4D (scaleBox4D K Nc),
        ‖linPlaqCurl (iterTrilinearLift4D Nc K Y) p‖ ^ 2) ≤
      ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
  induction K with
  | zero => exact le_rfl
  | succ k ih =>
      exact ((trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le
        (Nc := scaleBox4D k Nc) (Nf := scaleBox4D (k + 1) Nc) (fun _ ↦ rfl)
        (iterTrilinearLift4D Nc k Y)).1).trans ih

/-- **`RBSH3` (`sixteen_inv_pow_le_radius_inv_pow4`).**
    Dyadic scale matching: whenever `1 ≤ R` and `(R : ℝ) ≤ 32 * 2^K`,
    `(1 / 16 : ℝ)^K ≤ 32^4 * ((R : ℝ)⁻¹)^4`. -/
theorem sixteen_inv_pow_le_radius_inv_pow4 {R K : ℕ} (hR1 : 1 ≤ R)
    (hRK : (R : ℝ) ≤ 32 * (2 : ℝ) ^ K) :
    (1 / 16 : ℝ) ^ K ≤ ((32 : ℝ) ^ 4) * ((R : ℝ)⁻¹) ^ 4 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpow4 : (R : ℝ) ^ 4 ≤ (32 * (2 : ℝ) ^ K) ^ 4 :=
    pow_le_pow_left₀ hR_pos.le hRK 4
  have h16 : ((2 : ℝ) ^ K) ^ 4 = (16 : ℝ) ^ K := by
    rw [← pow_mul, mul_comm K 4, pow_mul]
    norm_num
  rw [mul_pow, h16] at hpow4
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ K := by positivity
  have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos hR_pos 4
  rw [one_div_pow, inv_pow, one_div, le_mul_inv_iff₀ hR4_pos, inv_mul_le_iff₀ h16_pos]
  linarith

/-!
## Section 4 (`RBSH4`): UV-Window-Only Clay-Complete Correlator Finish-Line Weld
   (Zero Shells Past `δ_uv / 16`, Zero `FarGeometryIncrementHyp`, Zero `torusSixteenthCutoff`)
-/

/-- **`RBSH4` (`CoverUVWindowGoodEventTwoLoopLayer2AHyp`).**
    Layer-2A correlator bundle replacing `FarGeometryIncrementHyp` (and `A_G`, `δ_band`,
    `torusSixteenthCutoff`) by an ultraviolet-window-only (`1 ≤ R`,
    `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16`) sub-exponential MGF bound on any
    measurable event family `G_good m R` with `C_lf * exp(-kappaBanachUV * R)` complement tail. -/
def CoverUVWindowGoodEventTwoLoopLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf C_lf δ_uv c_AF Λ_YM : ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (mdl₂ : ℝ → ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧
    0 < c_AF ∧ 0 < Λ_YM ∧ 0 < δ4 ∧
    (∀ (m R : ℕ), MeasurableSet (G_good m R)) ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦
              schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k,
              euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
              ε_mid m)) ∧
    ContinuousOn mdl₂ (Set.Ioi 0) ∧
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
    LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- **`RBSH4` (`CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp`).**
    `CoverUVWindowGoodEventTwoLoopLayer2AHyp` specialized to `spanningCutSetGoodEvent4D F_sc ε₀`
    with zero `G_good`, `C_lf`, or `hlf` slot (ask `hmgf` strictly inside
    `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16` only). -/
def CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M_mgf δ_uv ε₀ c_AF Λ_YM : ℝ)
    (mdl₂ : ℝ → ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ C_ann₀ ∧ 1 ≤ M_mgf ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    0 < c_AF ∧ 0 < Λ_YM ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦
              schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k,
              euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
              ε_mid m)) ∧
    ContinuousOn mdl₂ (Set.Ioi 0) ∧
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
    LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- **`RBSH4` (`uvWindowGoodEvent_of_uvWindowSpanningCutSet`).**
    Along any divergent schedule `Tendsto β_sc atTop atTop`,
    `CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp` discharges the large-field tail slot
    automatically via `spanningCutSet_hlf_discharge_of_tendsto_atTop`. -/
theorem uvWindowGoodEvent_of_uvWindowSpanningCutSet
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (h : CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverUVWindowGoodEventTwoLoopLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4,
    hC₀, hM, huv_pos, huv_le1, hε₀, hc_AF, hΛ, hδ4,
    hmgf, hmid, hcont, hmdl_eq, hmatch, hUrs⟩ := h
  refine ⟨C_ann₀, M_mgf, 48 * 81 * (4 / Real.log (100 / 81)) ^ 4, δ_uv, c_AF, Λ_YM,
    (fun m R ↦ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R),
    mdl₂, T₀, δ4, hC₀, hM, huv_pos, huv_le1, hc_AF, hΛ, hδ4,
    (fun _ _ ↦ (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1),
    hmgf, ?_, hmid, hcont, hmdl_eq, hmatch, hUrs⟩
  filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop F_sc hε₀ hβ_top]
    with m hm R hR1 _
  exact hm (twoLoopTorusSide M₁ K m) (2 ^ K m * dyadicConfBase M₁ m) R rfl hR1

/-- **`RBSH4` (`clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget`).**
    Reaches `Nonempty (ClayCompleteCorrelatorYangMills4D G L)` along any cold positive divergent
    schedule from `CoverUVWindowGoodEventTwoLoopLayer2AHyp` and `LatticeLimitTargetHyp`, with
    **zero shells past `δ_uv / 16`** and **zero `FarGeometryIncrementHyp`**. -/
theorem clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (huv_win : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      CoverUVWindowGoodEventTwoLoopLayer2AHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K β_lat)
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      LatticeLimitTargetHyp L ℓ_conf M₀ K β_lat) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  refine clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_latticeLimitTarget L
    hℓ β_lat hβ_pos hcold (fun K hK_top hKm ↦ ?_) h3B
  obtain ⟨C_ann₀, M_mgf, C_lf, δ_uv, c_AF, Λ_YM, G_good, mdl₂, T₀, δ4,
    hC₀, hM, huv_pos, huv_le1, hc_AF, hΛ_pos, hδ4, hG_meas,
    hmgf, hlf, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩ := huv_win K hK_top hKm
  obtain ⟨hC1, hoff_lin, hoff_sq⟩ := faithful_hoffB_of_subexp_annulus_and_largeField
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ hC₀ hM huv_pos huv_le1
    hK_top β_lat G_good hG_meas hmgf hlf
  set C_lin : ℝ := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
              (canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R
                (twoLoopSpacing ℓ_conf M₀) m) (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_lin ^ k * (Nat.factorial k : ℝ) *
      (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ C_lin ^ k := pow_nonneg (by linarith [hC1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨_ho4, hrot⟩ := midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ β_lat K hK_top hoff_shell hmid
  exact ⟨C_lin, hC1, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4, hδ4, hoff_sq, hrot,
    hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩

/-- **`RBSH4` (`clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_layer3B`).**
    Finish-line `CFP5` replacement with **zero `A_G`**, **zero shells past `δ_uv / 16`**, and
    three admitted Layer-3B lattice-limit options (`PrimitiveLayer3BAtLatticeLimitHyp`,
    `SpectralLayer3BAtLatticeLimitHyp`, or `FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp`). -/
theorem clayCompleteCorrelator_of_defectStep_uvWindowCutSet_and_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {M : ℕ} (hM : 0 < M)
    (hstep : ∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M) + δ) (2 ^ k * M) ≤ 1 / 75)
    (huv_span : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      CoverUVWindowSpanningCutSetTwoLoopLayer2AHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      PrimitiveLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₀ K
          (dyadicLastColdSchedule G L M₀) ∨
        SpectralLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
          (dyadicLastColdSchedule G L M₀) ∨
        FullMeasureAlgebraicCollarLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
          (dyadicLastColdSchedule G L M₀)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hU := (unboundedCold_iff_frequent_compact_ceiling_step G L hM).mpr hstep
  have hβ_top := (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU
  exact clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget L
    hfaith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    (dyadicLastColdSchedule_cold G L hM₀)
    (fun K hK_top hKm ↦ uvWindowGoodEvent_of_uvWindowSpanningCutSet L _ hβ_top
      (huv_span K hK_top hKm))
    (fun K hK_top hKm ↦ by
      rcases h3B K hK_top hKm with hp | hs | hfm
      · exact latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L _ rfl rfl F_faith hℓ
          (dyadicLastColdSchedule_pos G L hM₀) hβ_top hK_top hKm
          (dyadicLastColdSchedule_cold G L hM₀) (Or.inl hp)
      · exact latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L _ rfl rfl F_faith hℓ
          (dyadicLastColdSchedule_pos G L hM₀) hβ_top hK_top hKm
          (dyadicLastColdSchedule_cold G L hM₀) (Or.inr hs)
      · exact latticeLimitTarget_of_fullMeasureAlgebraicCollarAtLatticeLimit L _ rfl rfl
          F_faith hℓ (dyadicLastColdSchedule_pos G L hM₀) hβ_top hK_top hKm
          (dyadicLastColdSchedule_cold G L hM₀) hfm)

/-- **`RBSH4` (`uvWindowMGF_zero_beta_satisfied`).**
    Degenerate `β = 0` check on the UV-window `hmgf` inequality: for every `1 ≤ R`, every
    `1 ≤ M_mgf`, and every measurable event `G_ev`, at `β = 0` on `cube4 M` (`[NeZero M]`),
    `annulusCondCentred = 0` and the indicator MGF is at most `1 ≤ M_mgf`. -/
theorem uvWindowMGF_zero_beta_satisfied
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (M : ℕ) [NeZero M] {R : ℕ} (hR1 : 1 ≤ R)
    {C_ann₀ M_mgf : ℝ} (hM_mgf : 1 ≤ M_mgf)
    (G_ev : Set (Link4D (cube4 M) → G_sc)) (hG_meas : MeasurableSet G_ev) :
    ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 M)
      (Set.indicator G_ev
        (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hann0 : ∀ W : Link4D (cube4 M) → G_sc,
      annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 W = 0 :=
    (ballCondExpect_zero_beta_const_and_annulusCondCentred_zero G_sc hs_cont
      (plaqCubeCellField F_sc.wilsonPlaq)
      (fun x ↦ continuous_plaqCubeCellField hs_cont x)
      (fun x u U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x u U)
      0 (fun _ _ hU ↦ plaqCubeCellField_congr_ballLinkPred F_sc.wilsonPlaq hR1 0 hU)).2
  have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hw0 : ∀ U : Link4D (cube4 M) → G_sc, wilsonBoltzmann4D F_sc.wilsonPlaq 0 U = 1 :=
    fun _ ↦ by unfold wilsonBoltzmann4D wilsonAction4D; simp
  have hZ0 : wilsonPartition4D G_sc F_sc.wilsonPlaq 0 (cube4 M) = 1 :=
    (periodicTwistRatio_zero_and_trivialTwist G_sc F_sc.wilsonPlaq (cube4 M) 1 0).2.1
  unfold ymExpect4D
  rw [hZ0, div_one]
  have hle : ∀ U : Link4D (cube4 M) → G_sc,
      wilsonBoltzmann4D F_sc.wilsonPlaq 0 U *
        G_ev.indicator (fun W ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U ≤ 1 := by
    intro U
    rw [hw0 U, one_mul]
    by_cases hU : U ∈ G_ev
    · simp [Set.indicator_of_mem hU, hann0 U]
    · simp [Set.indicator_of_notMem hU]
  have hint : Integrable
      (fun U : Link4D (cube4 M) → G_sc ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq 0 U *
          G_ev.indicator (fun W ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U)
      (linkHaar4D G_sc (cube4 M)) := by
    have heq : (fun U : Link4D (cube4 M) → G_sc ↦
        wilsonBoltzmann4D F_sc.wilsonPlaq 0 U *
          G_ev.indicator (fun W ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U) =
        G_ev.indicator (fun _ ↦ (1 : ℝ)) := by
      funext U
      rw [hw0 U, one_mul]
      by_cases hU : U ∈ G_ev
      · simp [Set.indicator_of_mem hU, hann0 U]
      · simp [Set.indicator_of_notMem hU]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hG_meas
  have h1 : (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq 0 U *
      G_ev.indicator (fun W ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
          (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) U ∂(linkHaar4D G_sc (cube4 M))) ≤ 1 := by
    refine (integral_mono hint (integrable_const (1 : ℝ)) hle).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  exact h1.trans hM_mgf

end

end Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
