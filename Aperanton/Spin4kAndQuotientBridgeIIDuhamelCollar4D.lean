/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# `Spin(4k)` Pure Bridge-II Collapse & `(2 * R + 1)`-Ball Interior Collar Duhamel Reduction
(`Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D`)

Wave-5 Wall-3A synthesis (`B2DC1`–`B2DC4`, pre-code staked in `STAKE_B2DC_WAVE5.md` strictly before
code) advancing `All20FamiliesLayer3ATransferMasterWeld4D` (`L3AM1`–`L3AM2`) and
`NonTrivialCenterBridgeCollarAndDuhamelMatch4D` (`NTCB1`–`NTCB5`):

1. **`B2DC1` (`pureRepChangePlaqDiff`, `pureRepChangeSupBound`,
   `trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff`, `PureRepChangeBridgeIIHyp`,
   `minimalLayer3A_implies_pureRepChangeBridgeII`, `hlayer3A_transfer_of_pureRepChangeBridgeII`,
   `spin4k_pureRepChangeBridgeII_and_layer3A_transfer`):**
   - Whenever `∀ z : π_G.ker, z = 1` (covering `π_G = MonoidHom.id G` and every simply-connected
     group, including chiral `Spin(4k)` where `F_dir = S_+ ⊕ S_-` has `r_K = 1 / 2 ≠ 1` over
     `L_sp.carrier = S_+`), proves unconditionally (`0` open hypotheses) at **every** lattice
     spacing `a`, coupling `β_G`, penalty `α`, torus side `M`, and `n`-point configuration `y`:
     `Fintype.card π_G.ker = 1`, `sheetWeight F_sc π_G α u = 1`,
     `sheetTamedCoverPlaq F_sc π_G s β_G α = s ∘ π_G`, Bridge-I `siteCorr` difference `= 0`, and
     `bridgeIIPlaqActionDiff` collapses identically to the `α`-free pure representation-change
     plaquette difference `pureRepChangePlaqDiff` (`|·| ≤ pureRepChangeSupBound`, removing the
     `superAlphaSchedule` penalty from `B_Y`).
   - Isolates `PureRepChangeBridgeIIHyp F_sc L ℓ_conf` (zero Bridge-I premise, zero
     `sheetTamedCoverPlaq`, zero `superAlphaSchedule`), proves
     `MinimalLayer3AGoodEventHyp → PureRepChangeBridgeIIHyp` and
     `PureRepChangeBridgeIIHyp → J2.hlayer3A_transfer`, specialized to `Spin4kGroup k` (`2 ≤ k`).
2. **`B2DC2` (`singlePlaqQuarticDefect`, `plaqQuarticDefectVar`,
   `cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar`, `duhamelBridgePlaq`,
   `duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq`, `ballCollarPlaqFinset`,
   `ballCollarPlaqFinset_shell_and_card_le_768_cube`,
   `ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le`,
   `shiftedSpanningCutSetGoodEvent4D`,
   `shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split`):**
   - Proves exact constant-`1` (`24 / 24 = 1`) domination of 24-face `cubeQuarticDefectField`
     variance on `cube4 M` by **single-plaquette** quartic Casimir defect variance
     `plaqQuarticDefectVar` at `originPlaq4D M = (0, (0, 1))`.
   - Realizes the `t ∈ [0, 1]` Bridge-II Duhamel interpolated functional as an exact unit-coupling
     Wilson expectation `ymExpect4D G_sc (duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_sc β_G t) 1`.
   - Partitions `Plaquette4D (cube4 M)` around the `(2 * R + 1)`-ball `ballLinkPred M R z`, proves
     every collar plaquette `q ∈ ballCollarPlaqFinset M R z` satisfies
     `R ≤ torusInfDist M z q.1 ≤ R + 1` with `(ballCollarPlaqFinset M R z).card ≤ 768 * (R + 2)^3`,
     and proves the exact `τ ∈ [0, 1]` interior collar Duhamel integration-by-parts identity +
     `768 * (R + 2)^3 * η_col` bound between `W₁` and `W₀`.
   - Proves `shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z` is open, Borel measurable,
     translation-invariant in `ymExpect4D` (inheriting `SCHF3a`'s volume-free `exp(-κ R_cut)` tail),
     and **100% exterior** to `ballLinkPred M R z` whenever `R + 2 ≤ R_cut`, yielding the
     `§9BK.4`-compliant **`W`-dependent `L²`-integrated** `(2 * R + 1)`-ball collar Duhamel split of
     Bridge-II covariances via `W1_ind` + Cauchy–Schwarz (never asking a pointwise-in-`W` uniform
     collar bound across smooth background configurations `U_unif ∈ G_span`).
3. **`B2DC3` & `B2DC4` (`CollarDuhamelLayer3AHyp`, `PureSpin4kCollarDuhamelHyp`,
   `minimalLayer3A_of_collarDuhamel`, `hlayer3A_transfer_of_collarDuhamel`,
   `spanningCutSet_fourLayer_clayComplete4D_of_collarDuhamel`,
   `centralCover_clusterFree_clayComplete4D_of_collarDuhamel`,
   `all20_collarDuhamel_layer3A_master_weld`,
   `spin8_bridgeII_collarDuhamel_and_clayComplete4D_weld`,
   `su2_so3_collarDuhamel_and_clayComplete4D_weld`):**
   - Reduces `MinimalLayer3AGoodEventHyp` (`R = d / 2` for `4 ≤ d = plaqMinSiteDist`, where
     `768 * (R + 2)^3 * (d + 1)⁻⁹ ≤ 768 * (d + 1)⁻⁶`) to single-plaquette quartic Casimir defect
     variance `→ 0` + `W`-integrated `(2 * R + 1)`-ball collar Duhamel covariance decay on
     `shiftedSpanningCutSetGoodEvent4D`, welded across all `20` simple Lie families and instantiated
     concretely on `Spin(8)` and `SU(2) → SO(3)`.

## What this file does not prove

- On `Spin(4k)` (`PureSpin4kCollarDuhamelHyp`) and on the `10` non-simply-connected quotient
  families (`CollarDuhamelLayer3AHyp`), single-plaquette quartic Casimir defect variance `→ 0`,
  `W`-integrated `(2 * R + 1)`-ball interior collar Duhamel covariance decay on
  `shiftedSpanningCutSetGoodEvent4D`, interpolated `t ∈ (0, 1]` bad-event tail control, `O(1)`
  `L²` fluctuation/spectator bounds, and (when `π_G.ker ≠ ⊥`) interior Bridge-I collar decay remain
  explicit hypotheses.
- On `Spin4kGroup k`, `SimplyConnectedSpace` holds unconditionally on `UnivCover` in `HEAD` while
  taken as an explicit typeclass hypothesis on the concrete matrix group in `B2DC4a`'s `J2`
  sub-conjunct (`hlayer3A_transfer` on `Spin4kGroup k` requires no `SimplyConnectedSpace` premise).
- Cover two-loop schedule coldness `hcold_sc`, Layer 2A (`CoverSpanningCutSetLayer2AHyp`), and
  Layer 3B (`Layer3BSubExpMGFAtLatticeLimitHyp` / `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`)
  remain explicit hypotheses in `B2DC3`–`B2DC4`.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
  proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
- No proof holes, no added postulates, no kernel-bypass evaluators.

## Attribution (`W = 0`)

Finite-ball Fubini conditioning, Fundamental Theorem of Calculus Duhamel interpolation, and discrete
24-face Cauchy–Schwarz carry `W = 0` as classical techniques; the `Spin(4k)` `α`-free pure
representation-change collapse, `768 * (R + 2)^3` ball-collar surface-area bound, exterior
localization of `shiftedSpanningCutSetGoodEvent4D`, and all-20-family Lean 4 kernel welds are
earned here.
-/

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.PlaquetteChessboard4D (plaqVal lt01 plaqVal_perm_rev)
open Aperanton.MonopoleFreeOpenCylinder4D (ymExpect4D_perm_axes)
open Aperanton.PlaquetteLargeFieldRate4D (exists_perm_plane ymExpect4D_plaqVal_site_indep)
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

noncomputable section

/-!
## Section 1 (`B2DC1`): Trivial-Kernel / `Spin(4k)` Exact Bridge-I Vanishing & Pure
Representation-Change Bridge-II Reduction
-/

/-- Pure representation-change single-plaquette action difference
    `β_G * s (π_G u) - β_sc * F_sc.wilsonPlaq u` (completely free of `sheetWeight` and `α`). -/
def pureRepChangePlaqDiff
    {G_sc G : Type} [Group G_sc] [TopologicalSpace G_sc] [Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (s : G → ℝ) (β_G β_sc : ℝ) (u : G_sc) : ℝ :=
  β_G * s (π_G u) - β_sc * F_sc.wilsonPlaq u

/-- Pure representation-change single-plaquette sup-norm envelope
    `|β_G| * repDim + |β_sc| * d_sc` (completely free of `2 * |α| * d_sc + |π_G.ker|`). -/
def pureRepChangeSupBound (d_sc repDim : ℕ) (β_G β_sc : ℝ) : ℝ :=
  |β_G| * (repDim : ℝ) + |β_sc| * (d_sc : ℝ)

/-- Canonical finiteness witness for `(MonoidHom.id G).ker = ⊥`. -/
lemma identityKerFin (G : Type) [Group G] : ((MonoidHom.id G).ker : Set G).Finite :=
  Set.Finite.subset (Set.finite_singleton 1) fun _ hz ↦ Set.mem_singleton_iff.mpr hz

/-- Continuity of `carrierOnto L : G →* carrierRange L`. -/
lemma carrierOntoCont
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Continuous (carrierOnto L) :=
  Continuous.subtype_mk (continuous_repToUnitaryHom L.carrier.rep) _

/-- Surjectivity of `carrierOnto L : G →* carrierRange L`. -/
lemma carrierOntoSurj
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Function.Surjective (carrierOnto L) :=
  (repToUnitaryHom L.carrier.rep).rangeRestrict_surjective

/-- Finiteness of `(carrierOnto L).ker` on any compact connected simple Lie group `(G, L)`. -/
lemma carrierOntoKerFin
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ((carrierOnto L).ker : Set G).Finite :=
  finite_ker_carrierOnto L

/-- Canonical 1-loop Hasenfratz shift along the identity cover `π_G = MonoidHom.id G`
    (`π = carrierOnto L`, non-zero on `Spin(4k)` where `F_sc = S_+ ⊕ S_-` and `L.carrier = S_+`). -/
def identityHasenfratzShift
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  hasenfratzOneLoopShift F_sc L (carrierOnto L)
    (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)

/-- **`B2DC1a` (`trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff` — zero open
    hypotheses):**
    Whenever `∀ z : π_G.ker, z = 1` (holding for `π_G = MonoidHom.id G` and for every central cover
    of any simply-connected group, including `Spin(4k)`):
    1. `Fintype.card π_G.ker = 1` and `¬ ∃ z : π_G.ker, z ≠ 1`;
    2. `sheetWeight F_sc π_G α u = 1` and `sheetTamedCoverPlaq F_sc π_G s β_G α = s ∘ π_G` at every
       `(β_G, α, u)`;
    3. `bridgeIIPlaqActionDiff` collapses identically to `pureRepChangePlaqDiff` (independent of
       `α`), bounded pointwise by `pureRepChangeSupBound d_sc L.repDim β_G β_sc ≤
       bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_G α β_sc`;
    4. Bridge-I / monopole-sheet / center-coset `siteCorr` differences vanish identically (`= 0`)
       at every `(β_G, α, Z_G, M, a, n, y)`. -/
theorem trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    [Fintype π_G.ker] (htriv : ∀ z : π_G.ker, z = 1) :
    Fintype.card π_G.ker = 1 ∧
    (¬ ∃ z : π_G.ker, z ≠ 1) ∧
    (∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π_G α u = 1) ∧
    (∀ (s : G → ℝ) (β_G α : ℝ), sheetTamedCoverPlaq F_sc π_G s β_G α = s ∘ π_G) ∧
    (∀ (β_G α β_sc : ℝ) (u : G_sc),
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u =
        pureRepChangePlaqDiff F_sc π_G L.carrier.wilsonPlaq β_G β_sc u) ∧
    (∀ (β_G α β_sc : ℝ) (u : G_sc),
      |pureRepChangePlaqDiff F_sc π_G L.carrier.wilsonPlaq β_G β_sc u| ≤
        pureRepChangeSupBound d_sc L.repDim β_G β_sc ∧
      pureRepChangeSupBound d_sc L.repDim β_G β_sc ≤
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_G α β_sc) ∧
    (∀ (β_G α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      |siteCorr L.carrier.wilsonPlaq β_G (cube4 M) a
          (rescaledCubeField L.carrier Z_G β_G (cube4 M)) n y -
        siteCorr (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M) a
          (aff Z_G
            (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M)
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| = 0) := by
  have hcard1 : Fintype.card π_G.ker = 1 := by
    have huniv : (Finset.univ : Finset π_G.ker) = {1} := by
      ext z; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact htriv z
    rw [← Finset.card_univ, huniv, Finset.card_singleton]
  have hno_z : ¬ ∃ z : π_G.ker, z ≠ 1 := fun ⟨z, hz⟩ ↦ hz (htriv z)
  have hqccd := piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero
    F_sc L π_G hπG_cont hπG_haar htriv
  have hsF_abs : ∀ u : G_sc, |F_sc.wilsonPlaq u| ≤ (d_sc : ℝ) :=
    (faithful_wilsonPlaq_laws F_sc).2.2.2.2.2.1
  have hsG_1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) :=
    Aperanton.Peristrophe.wilsonPlaq_one L.carrier
  have hsL_abs : ∀ v : G, |L.carrier.wilsonPlaq v| ≤ (L.repDim : ℝ) := fun v ↦ by
    rw [← hsG_1]; exact abs_wilsonPlaq_le L.carrier v
  refine ⟨hcard1, hno_z, hqccd.1, hqccd.2.1,
    fun β_G α β_sc u ↦ ?_, fun β_G α β_sc u ↦ ⟨?_, ?_⟩,
    fun β_G α Z_G M iM a n y ↦ ?_⟩
  · unfold bridgeIIPlaqActionDiff pureRepChangePlaqDiff
    rw [hqccd.2.1 L.carrier.wilsonPlaq β_G α]
    rfl
  · unfold pureRepChangePlaqDiff pureRepChangeSupBound
    calc |β_G * L.carrier.wilsonPlaq (π_G u) - β_sc * F_sc.wilsonPlaq u|
        ≤ |β_G * L.carrier.wilsonPlaq (π_G u)| + |β_sc * F_sc.wilsonPlaq u| :=
          abs_sub _ _
      _ = |β_G| * |L.carrier.wilsonPlaq (π_G u)| + |β_sc| * |F_sc.wilsonPlaq u| := by
          rw [abs_mul, abs_mul]
      _ ≤ |β_G| * (L.repDim : ℝ) + |β_sc| * (d_sc : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hsL_abs (π_G u)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hsF_abs u) (abs_nonneg _))
  · unfold pureRepChangeSupBound bridgeIIPlaqSupBound
    have h1 : (0 : ℝ) ≤ 2 * |α| * (d_sc : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (Fintype.card π_G.ker : ℝ) := Nat.cast_nonneg _
    linarith
  · have : NeZero M := iM
    have heq := hqccd.2.2 β_G α Z_G M a n y
    dsimp only at heq
    rw [heq, sub_self, abs_zero]

/-- **Pure Representation-Change Bridge-II Hypothesis (`PureRepChangeBridgeIIHyp`):**
    On `π_G = MonoidHom.id G` (specifically `Spin(4k)` chiral `L_sp` vs faithful Dirac `F_dir`),
    eliminates 100% of Bridge-I collar, `sheetTamedCoverPlaq`, `centralKernelPlaqGap`, and
    `superAlphaSchedule` terms, isolating Layer 3A purely to the `α`-free representation-change
    Duhamel interpolation between `wilsonAction4D F_sc.wilsonPlaq β_sc` and
    `wilsonAction4D L.carrier.wilsonPlaq β_G` at `β_sc = r_K * β_G + identityHasenfratzShift`. -/
def PureRepChangeBridgeIIHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
    ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
    Tendsto δβ atTop (𝓝 0) →
    ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          identityHasenfratzShift F_sc L)
        (dyadicConfBase M₁ m) ≤ 1 / 80) →
    (∃ (ε_good1 ε_tail1 : ℕ → ℝ)
      (G_good1 : ∀ m : ℕ, Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)) →
        Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
      (∀ m : ℕ, 0 ≤ ε_good1 m) ∧ (∀ m : ℕ, 0 ≤ ε_tail1 m) ∧
      Tendsto ε_good1 atTop (𝓝 0) ∧ Tendsto ε_tail1 atTop (𝓝 0) ∧
      (∀ (m : ℕ) (p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m))),
        MeasurableSet (G_good1 m p)) ∧
      (∀ᶠ m : ℕ in atTop,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
          |duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
            (wilsonAction4D F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                identityHasenfratzShift F_sc L))
            (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
            ((G_good1 m p).indicator (fun U ↦
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                  plaqCubeCellField L.carrier.wilsonPlaq 0 U -
                duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                  (wilsonAction4D F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      identityHasenfratzShift F_sc L))
                  (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
                  (fun V ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                    plaqCubeCellField L.carrier.wilsonPlaq 0 V) t) *
              (pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    identityHasenfratzShift F_sc L)
                  (plaquetteHolonomy4D U p) -
                duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                  (wilsonAction4D F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      identityHasenfratzShift F_sc L))
                  (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
                  (fun V ↦ pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      identityHasenfratzShift F_sc L)
                    (plaquetteHolonomy4D V p)) t))) t| ≤
            ε_good1 m /
              ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                  (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p +
                1 : ℕ) : ℝ) ^ 6) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
          4 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| *
              pureRepChangeSupBound d_sc L.repDim (twoLoopBetaSchedule G L β_cross δβ m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  identityHasenfratzShift F_sc L) *
              duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    identityHasenfratzShift F_sc L))
                (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
                ((G_good1 m p)ᶜ.indicator (fun _ ↦ 1)) t ≤
            ε_tail1 m /
              ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                  (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p +
                1 : ℕ) : ℝ) ^ 6)) ∧
      Tendsto (fun m : ℕ ↦
        ymExpect4D G F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            identityHasenfratzShift F_sc L)
          (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ (cubeQuarticDefectField F_sc L (MonoidHom.id G)
              (twoLoopSpacing ℓ_conf M₁ m) 0 U -
            fieldMean F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                identityHasenfratzShift F_sc L)
              (cube4 (twoLoopTorusSide M₁ K m))
              (cubeQuarticDefectField F_sc L (MonoidHom.id G)
                (twoLoopSpacing ℓ_conf M₁ m))) ^ 2))
        atTop (𝓝 0)) ∧
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ (ε_good ε_tail : ℕ → ℝ) (M_spec : ℝ),
        (∀ m : ℕ, 0 ≤ ε_good m) ∧ (∀ m : ℕ, 0 ≤ ε_tail m) ∧
        Tendsto ε_good atTop (𝓝 0) ∧ Tendsto ε_tail atTop (𝓝 0) ∧ 0 ≤ M_spec ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          (∃ G_good : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)) →
              Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            (∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)), MeasurableSet (G_good p)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              |duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    identityHasenfratzShift F_sc L))
                (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
                ((G_good p).indicator (fun U ↦
                  ((∏ i : Fin n,
                      rescaledCubeField L.carrier
                        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          identityHasenfratzShift F_sc L))
                      (wilsonAction4D L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        rescaledCubeField L.carrier
                          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        identityHasenfratzShift F_sc L)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          identityHasenfratzShift F_sc L))
                      (wilsonAction4D L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          identityHasenfratzShift F_sc L)
                        (plaquetteHolonomy4D V p)) t))) t| ≤
                ε_good m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              4 * (2 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m|) ^ n *
                  pureRepChangeSupBound d_sc L.repDim (twoLoopBetaSchedule G L β_cross δβ m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      identityHasenfratzShift F_sc L) *
                  duhamelActionExpect (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        identityHasenfratzShift F_sc L))
                    (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
                    ((G_good p)ᶜ.indicator (fun _ ↦ 1)) t ≤
                ε_tail m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6)) ∧
          (∀ j : Fin n,
            ymExpect4D G F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                identityHasenfratzShift F_sc L)
              (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ (∏ i ∈ Finset.univ.erase j,
                (if i.1 < j.1 then
                  rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U
                 else
                  faithfulRescaledCubeField F_sc
                    (killingAmplitudeRatio F_sc L *
                      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      identityHasenfratzShift F_sc L)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)) ^ 2) ≤
              M_spec ^ 2))

private lemma duhamelActionExpect_nonneg_indicator_one
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A₀ A₁ : Ω → ℝ) (S : Set Ω) (t : ℝ) :
    0 ≤ duhamelActionExpect μ A₀ A₁ (S.indicator fun _ ↦ (1 : ℝ)) t := by
  unfold duhamelActionExpect duhamelActionPartition
  exact div_nonneg
    (integral_nonneg fun ω ↦
      mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- **`B2DC1b-1` (`minimalLayer3A_implies_pureRepChangeBridgeII` — zero open hypotheses):**
    Along `π_G = MonoidHom.id G`, `MinimalLayer3AGoodEventHyp` implies `PureRepChangeBridgeIIHyp`
    (with the sharper `α`-free `pureRepChangeSupBound ≤ bridgeIIPlaqSupBound`). -/
theorem minimalLayer3A_implies_pureRepChangeBridgeII
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ)
    (hmin : MinimalLayer3AGoodEventHyp F_sc L (MonoidHom.id G) (carrierOnto L)
      continuous_id (carrierOntoCont L) (carrierOntoSurj L)
      (identityKerFin G) (carrierOntoKerFin L) ℓ_conf) :
    PureRepChangeBridgeIIHyp F_sc L ℓ_conf := by
  intro M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold_sc
  have : NeZero M₁ := iM₁
  let iFin : Fintype (MonoidHom.id G).ker := (identityKerFin G).fintype
  let _ : Fintype (MonoidHom.id G).ker := iFin
  have htriv_all := trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff
    F_sc L (MonoidHom.id G) continuous_id Measure.map_id
    (fun z ↦ Subtype.ext z.2)
  have hcomp_id : L.carrier.wilsonPlaq ∘ (MonoidHom.id G : G → G) = L.carrier.wilsonPlaq := rfl
  obtain ⟨_, ⟨ε_g1, ε_t1, G_g1, hg1_nn, ht1_nn, hg1_z, ht1_z, hG1_m, h1_ev, hvar_z⟩, hbII_n⟩ :=
    hmin hβc hδ_lo hδ_zero K hK_top hcold_sc
  refine ⟨⟨ε_g1, ε_t1, G_g1, hg1_nn, ht1_nn, hg1_z, ht1_z, hG1_m, ?_, hvar_z⟩, ?_⟩
  · filter_upwards [h1_ev] with m hm
    let N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let δ_Z := @centralKernelPlaqGap G G _ _ _ _ _ d_sc F_sc (MonoidHom.id G) iFin
    let α_m := superAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) m
    let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
    let β_scm := killingCouplingRatio F_sc L * β_Gm + identityHasenfratzShift F_sc L
    have hst : sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm α_m =
        L.carrier.wilsonPlaq :=
      (htriv_all.2.2.2.1 L.carrier.wilsonPlaq β_Gm α_m).trans hcomp_id
    have hyd_fn : bridgeIIPlaqActionDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm α_m
          β_scm =
        pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm β_scm :=
      funext (htriv_all.2.2.2.2.1 β_Gm α_m β_scm)
    have hsup_le : pureRepChangeSupBound d_sc L.repDim β_Gm β_scm ≤
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card (MonoidHom.id G).ker) β_Gm α_m β_scm :=
      (htriv_all.2.2.2.2.2.1 β_Gm α_m β_scm 1).2
    dsimp only [α_m, β_Gm, β_scm, δ_Z, identityHasenfratzShift] at hst hyd_fn hsup_le
    refine ⟨fun t ht p ↦ ?_, fun t ht p ↦ ?_⟩
    · have h0 := hm.1 t ht p
      dsimp only [identityHasenfratzShift] at h0 ⊢
      rw [hst, hcomp_id, hyd_fn] at h0
      exact h0
    · have h0 := hm.2 t ht p
      dsimp only [identityHasenfratzShift] at h0 ⊢
      rw [hst] at h0
      have hd_nn := duhamelActionExpect_nonneg_indicator_one
        (linkHaar4D G (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L (carrierOnto L)
              (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)))
        (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
        (G_g1 m p)ᶜ t
      have hfac : 4 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| *
            pureRepChangeSupBound d_sc L.repDim (twoLoopBetaSchedule G L β_cross δβ m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L (carrierOnto L)
                  (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)) ≤
          4 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| *
            bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card (MonoidHom.id G).ker)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G G _ _ _ _ _ d_sc F_sc (MonoidHom.id G) iFin)
                (twoLoopSpacing ℓ_conf M₁) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L (carrierOnto L)
                  (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)) :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)
      exact (mul_le_mul_of_nonneg_right hfac hd_nn).trans h0
  · intro n hn δ hδ
    obtain ⟨ε_g, ε_t, M_sp, hg_nn, ht_nn, hg_z, ht_z, hM_nn, hn_ev⟩ := hbII_n hn hδ
    refine ⟨ε_g, ε_t, M_sp, hg_nn, ht_nn, hg_z, ht_z, hM_nn, ?_⟩
    filter_upwards [hn_ev] with m hm y hy_sh hy_bl
    let N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let δ_Z := @centralKernelPlaqGap G G _ _ _ _ _ d_sc F_sc (MonoidHom.id G) iFin
    let α_m := superAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) m
    let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
    let β_scm := killingCouplingRatio F_sc L * β_Gm + identityHasenfratzShift F_sc L
    have hst : sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm α_m =
        L.carrier.wilsonPlaq :=
      (htriv_all.2.2.2.1 L.carrier.wilsonPlaq β_Gm α_m).trans hcomp_id
    have hyd_fn : bridgeIIPlaqActionDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm α_m
          β_scm =
        pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm β_scm :=
      funext (htriv_all.2.2.2.2.1 β_Gm α_m β_scm)
    have hsup_le : pureRepChangeSupBound d_sc L.repDim β_Gm β_scm ≤
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card (MonoidHom.id G).ker) β_Gm α_m β_scm :=
      (htriv_all.2.2.2.2.2.1 β_Gm α_m β_scm 1).2
    have hφ_eq : aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
          (fieldMean (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq β_Gm α_m)
            β_Gm (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G)))
          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G)) =
        rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
          β_Gm (cube4 N_m) := by
      rw [hst, hcomp_id]; rfl
    dsimp only [N_m, α_m, β_Gm, β_scm, δ_Z, identityHasenfratzShift] at hst hyd_fn hsup_le hφ_eq
    obtain ⟨⟨G_gn, hGn_m, hGn_g, hGn_b⟩, hspec⟩ := hm y hy_sh hy_bl
    refine ⟨⟨G_gn, hGn_m, fun t ht p ↦ ?_, fun t ht p ↦ ?_⟩, fun j ↦ ?_⟩
    · have h0 := hGn_g t ht p
      dsimp only [identityHasenfratzShift] at h0 ⊢
      rw [hφ_eq, hst, hyd_fn] at h0
      exact h0
    · have h0 := hGn_b t ht p
      dsimp only [identityHasenfratzShift] at h0 ⊢
      rw [hst] at h0
      have hd_nn := duhamelActionExpect_nonneg_indicator_one
        (linkHaar4D G (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L (carrierOnto L)
              (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)))
        (wilsonAction4D L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m))
        (G_gn p)ᶜ t
      have hfac : 4 * (2 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m|) ^ n *
            pureRepChangeSupBound d_sc L.repDim (twoLoopBetaSchedule G L β_cross δβ m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L (carrierOnto L)
                  (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)) ≤
          4 * (2 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m|) ^ n *
            bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card (MonoidHom.id G).ker)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G G _ _ _ _ _ d_sc F_sc (MonoidHom.id G) iFin)
                (twoLoopSpacing ℓ_conf M₁) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L (carrierOnto L)
                  (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L)) :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)
      exact (mul_le_mul_of_nonneg_right hfac hd_nn).trans h0
    · have h0 := hspec j
      dsimp only [identityHasenfratzShift] at h0 ⊢
      rw [hφ_eq] at h0
      exact h0

/-- **`B2DC1b-2` (`hlayer3A_transfer_of_pureRepChangeBridgeII`):**
    Discharges `J2`'s exact `hlayer3A_transfer` at `Δβ_1loop = identityHasenfratzShift F_sc L`
    directly from `PureRepChangeBridgeIIHyp F_sc L ℓ_conf` (using the `α`-free
    `pureRepChangeSupBound` and `0 = 0` Bridge I, with zero `superAlphaSchedule` or
    `centralKernelPlaqGap`). -/
theorem hlayer3A_transfer_of_pureRepChangeBridgeII
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf)
    (hpure : PureRepChangeBridgeIIHyp F_sc L ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          identityHasenfratzShift F_sc L)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                identityHasenfratzShift F_sc L)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  identityHasenfratzShift F_sc L)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  let iFin : Fintype (MonoidHom.id G).ker := (identityKerFin G).fintype
  let _ : Fintype (MonoidHom.id G).ker := iFin
  have htriv_all := trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff
    F_sc L (MonoidHom.id G) continuous_id Measure.map_id
    (fun z ↦ Subtype.ext z.2)
  have hcomp_id : L.carrier.wilsonPlaq ∘ (MonoidHom.id G : G → G) = L.carrier.wilsonPlaq := rfl
  obtain ⟨⟨ε_g1, ε_t1, G_g1, hg1_nn, ht1_nn, hg1_z, ht1_z, hG1_m, h1_ev, hvar_z⟩, hbII_n⟩ :=
    hpure hβc hδ_lo hδ_zero K hK_top hcold_sc
  refine ⟨1, one_pos, fun {k} hk {δ} hδ _hδ1 ↦ ?_⟩
  obtain ⟨ε_g, ε_t, M_sp, hg_nn, ht_nn, hg_z, ht_z, hM_nn, hn_ev⟩ := hbII_n hk hδ
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + identityHasenfratzShift F_sc L
  let varSeq : ℕ → ℝ := fun m ↦
    have : NeZero (twoLoopTorusSide M₁ K m) :=
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun U ↦ (cubeQuarticDefectField F_sc L (MonoidHom.id G) (a_lat m) 0 U -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (cubeQuarticDefectField F_sc L (MonoidHom.id G) (a_lat m))) ^ 2)
  let ε_seq : ℕ → ℝ := fun m ↦
    6 * (k : ℝ) * S_inf * (ε_g m + ε_t m) +
      (k : ℝ) * M_sp * (6 * S_inf * (ε_g1 m + ε_t1 m) + Real.sqrt (varSeq m))
  have hε_zero : Tendsto ε_seq atTop (𝓝 0) := by
    have hgt0 : Tendsto (fun m ↦ ε_g m + ε_t m) atTop (𝓝 0) := by
      simpa only [add_zero] using hg_z.add ht_z
    have hduh_n0 : Tendsto (fun m ↦ 6 * (k : ℝ) * S_inf * (ε_g m + ε_t m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hgt0.const_mul (6 * (k : ℝ) * S_inf)
    have hgt1_0 : Tendsto (fun m ↦ 6 * S_inf * (ε_g1 m + ε_t1 m)) atTop (𝓝 0) := by
      have hs1 : Tendsto (fun m ↦ ε_g1 m + ε_t1 m) atTop (𝓝 0) := by
        simpa only [add_zero] using hg1_z.add ht1_z
      simpa only [mul_zero] using hs1.const_mul (6 * S_inf)
    have hsqrt0 : Tendsto (fun m ↦ Real.sqrt (varSeq m)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hvar_z
      rwa [Real.sqrt_zero] at hc
    have hop0 : Tendsto (fun m ↦ (k : ℝ) * M_sp *
        (6 * S_inf * (ε_g1 m + ε_t1 m) + Real.sqrt (varSeq m))) atTop (𝓝 0) := by
      have hsum := hgt1_0.add hsqrt0
      rw [add_zero] at hsum
      simpa only [mul_zero] using hsum.const_mul ((k : ℝ) * M_sp)
    simpa only [add_zero] using hduh_n0.add hop0
  refine ⟨ε_seq, hε_zero, ?_⟩
  have hk_pos : 0 < k := by omega
  filter_upwards [h1_ev, hn_ev] with m hm1 hmn y hy_sh hy_bl
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  have hst0 : sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) 0 =
      L.carrier.wilsonPlaq :=
    (htriv_all.2.2.2.1 L.carrier.wilsonPlaq (β_G m) 0).trans hcomp_id
  have hyd0 : ∀ u : G,
      bridgeIIPlaqActionDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) 0 (β_sc m) u =
        pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) (β_sc m) u :=
    htriv_all.2.2.2.2.1 (β_G m) 0 (β_sc m)
  have hφ0 : aff Z_Gm
        (fieldMean (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) 0)
          (β_G m) (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G)))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G)) =
      rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m) := by
    rw [hst0, hcomp_id]; rfl
  have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L (MonoidHom.id G)
    continuous_id (β_G m) 0 (β_sc m) Z_Gm (M := N_m)
  have hpure_b : ∀ u : G,
      |pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) (β_sc m) u| ≤
        pureRepChangeSupBound d_sc L.repDim (β_G m) (β_sc m) :=
    fun u ↦ (htriv_all.2.2.2.2.2.1 (β_G m) 0 (β_sc m) u).1
  have hA1_m : AEStronglyMeasurable (wilsonAction4D L.carrier.wilsonPlaq (β_G m))
      (linkHaar4D G (cube4 N_m)) := by
    have h := hbds.2.2.2.2.2.1; rwa [hst0] at h
  have hA1_b := by
    have h := hbds.2.2.2.2.2.2.2.1; rw [hst0] at h; exact h
  have hY_m : ∀ p : Plaquette4D (cube4 N_m),
      AEStronglyMeasurable (fun U : Link4D (cube4 N_m) → G ↦
        pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) (β_sc m)
          (plaquetteHolonomy4D U p)) (linkHaar4D G (cube4 N_m)) := fun p ↦ by
    have h := hbds.2.2.2.2.2.2.2.2.2.2.1 p
    simpa only [hyd0] using h
  have hcov1_shell : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      |duhamelActionCovPair (linkHaar4D G (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
        (wilsonAction4D (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) 0)
          (β_G m))
        (fun U ↦ Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G) 0 U)
        (fun U ↦ bridgeIIPlaqActionDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq
          (β_G m) 0 (β_sc m) (plaquetteHolonomy4D U p)) t| ≤
        (ε_g1 m + ε_t1 m) /
          ((plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p + 1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    simp only [hst0, hcomp_id, hyd0]
    have hΨ1_m : AEStronglyMeasurable
        (fun U : Link4D (cube4 N_m) → G ↦ Z_Gm * plaqCubeCellField L.carrier.wilsonPlaq 0 U)
        (linkHaar4D G (cube4 N_m)) := hbds.2.2.2.2.2.2.2.2.1
    have hΨ1_b : ∀ U : Link4D (cube4 N_m) → G,
        |Z_Gm * plaqCubeCellField L.carrier.wilsonPlaq 0 U| ≤ |Z_Gm| := hbds.2.2.2.2.2.2.2.2.2.1
    have hsp1 := goodEvent_duhamelActionCovPair_split_le
      (linkHaar4D G (cube4 N_m))
      hbds.2.2.2.2.1 hA1_m hΨ1_m (hY_m p)
      hbds.2.2.2.2.2.2.1 hA1_b hΨ1_b
      (fun U ↦ hpure_b (plaquetteHolonomy4D U p))
      (hG1_m m p) t
    exact (hsp1.trans (add_le_add (hm1.1 t ht p) (hm1.2 t ht p))).trans_eq (add_div _ _ _).symm
  let x_y : Fin k → Site4D (cube4 N_m) :=
    fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) k y i)
  obtain ⟨⟨G_gn, hGn_m, hGn_g, hGn_b⟩, hspec_l2⟩ := hmn y hy_sh hy_bl
  have hΨ_cont : Continuous (fun U : Link4D (cube4 N_m) → G ↦
      ∏ i : Fin k, rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m) (x_y i) U) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_const.mul
        ((continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq (x_y i)).sub
          continuous_const)
  have hduh_eq := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    F_sc (MonoidHom.id G)
    (show Continuous (L.carrier.wilsonPlaq ∘ (MonoidHom.id G)) from
      L.carrier.continuous_wilsonPlaq.comp continuous_id)
    (β_G m) 0 (β_sc m) (M := N_m) hΨ_cont
  have hduh_le : |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 N_m) (a_lat m)
        (rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m)) k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m)
        (rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m)) k y| ≤
      6 * (k : ℝ) * S_inf * (ε_g m + ε_t m) := by
    unfold siteCorr siteCorrSites
    change |ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 N_m)
          (fun U ↦ ∏ i : Fin k,
            rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m) (x_y i) U) -
        ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (fun U ↦ ∏ i : Fin k,
            rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m) (x_y i) U)| ≤ _
    have hduh_eq' := hduh_eq
    simp only [hst0, hyd0] at hduh_eq'
    rw [hduh_eq']
    have hΨn_mb := hbds.2.2.2.2.2.2.2.2.2.2.2 x_y
    rw [hφ0] at hΨn_mb
    exact duhamelCov_shell_of_goodEvent_and_badTail
      (linkHaar4D G (cube4 N_m))
      hbds.2.2.2.2.1 hA1_m hΨn_mb.1
      hbds.2.2.2.2.2.2.1 hA1_b hΨn_mb.2
      hk_pos x_y
      (fun p U ↦ pureRepChangePlaqDiff F_sc (MonoidHom.id G) L.carrier.wilsonPlaq
        (β_G m) (β_sc m) (plaquetteHolonomy4D U p))
      hY_m
      (fun p U ↦ hpure_b (plaquetteHolonomy4D U p))
      G_gn hGn_m (hg_nn m) (ht_nn m) hGn_g hGn_b
  have hspec_tamed : ∀ j : Fin k,
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        (fun U ↦ (∏ i ∈ Finset.univ.erase j,
          (if i.1 < j.1 then
            aff Z_Gm
              (fieldMean
                (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m) 0)
                (β_G m) (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ MonoidHom.id G)) (x_y i) U
           else
            faithfulRescaledCubeField F_sc Z_scm (β_sc m) (cube4 N_m) (x_y i) U)) ^ 2) ≤
        M_sp ^ 2 := fun j ↦ by
    rw [hφ0]; exact hspec_l2 j
  have hop_le := operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2
    F_sc L (MonoidHom.id G) continuous_id (carrierOnto L)
    (carrierOntoCont L) (carrierOntoSurj L) (carrierOntoKerFin L) (fun _ ↦ rfl)
    a_lat m (β_G m) 0 (β_sc m) (M := N_m) (a_lat m) k y
    (add_nonneg (hg1_nn m) (ht1_nn m)) hM_nn hcov1_shell hspec_tamed
  dsimp only at hop_le
  rw [hφ0] at hop_le
  exact (abs_sub_le _
    (siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m)
      (rescaledCubeField L.carrier Z_Gm (β_G m) (cube4 N_m)) k y) _).trans
    (add_le_add hduh_le hop_le)

/-- **`B2DC1c` (`spin4k_pureRepChangeBridgeII_and_layer3A_transfer`):**
    Specializes `B2DC1a`–`B2DC1b` to `Spin4kGroup k` (`2 ≤ k`, `F_dir = spin4kDiracFaithfulCarrier k
    hk`, `L_sp = spin4kIsCompactConnectedSimpleLieGroup k hk`):
    - `killingCouplingRatio F_dir L_sp = 1 / 2 ≠ 1` and `killingAmplitudeRatio F_dir L_sp = 1 / 2 ≠
      1`;
    - Bridge-I / monopole-sheet / center-coset `siteCorr` differences vanish identically (`= 0`) at
      every `(β_G, α, Z_G, M, a, n, y)`;
    - `PureRepChangeBridgeIIHyp F_dir L_sp ℓ_conf` yields `J2`'s exact `hlayer3A_transfer` at
      `Δβ_1loop = identityHasenfratzShift F_dir L_sp` with `r_K = 1 / 2`. -/
theorem spin4k_pureRepChangeBridgeII_and_layer3A_transfer
    (k : ℕ) (hk : 2 ≤ k) :
    killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
      (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
      (spin4kIsCompactConnectedSimpleLieGroup k hk) ≠ 1 ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
      (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
    (∀ (β_G α β_sc : ℝ) (u : Spin4kGroup k),
      @bridgeIIPlaqActionDiff (Spin4kGroup k) (Spin4kGroup k) _ _ _
        (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
        (MonoidHom.id (Spin4kGroup k)) (identityKerFin (Spin4kGroup k)).fintype
        (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β_G α β_sc u =
      pureRepChangePlaqDiff (spin4kDiracFaithfulCarrier k hk) (MonoidHom.id (Spin4kGroup k))
        (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β_G β_sc u) ∧
    (∀ (β_G α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β_G (cube4 M) a
          (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier Z_G β_G
            (cube4 M)) n y -
        siteCorr
          (@sheetTamedCoverPlaq (Spin4kGroup k) (Spin4kGroup k) _ _ _
            (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
            (MonoidHom.id (Spin4kGroup k)) (identityKerFin (Spin4kGroup k)).fintype
            (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β_G α)
          β_G (cube4 M) a
          (aff Z_G
            (fieldMean
              (@sheetTamedCoverPlaq (Spin4kGroup k) (Spin4kGroup k) _ _ _
                (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
                (MonoidHom.id (Spin4kGroup k)) (identityKerFin (Spin4kGroup k)).fintype
                (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β_G α)
              β_G (cube4 M)
              (plaqCubeCellField ((spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq ∘
                MonoidHom.id (Spin4kGroup k))))
            (plaqCubeCellField ((spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq ∘
              MonoidHom.id (Spin4kGroup k)))) n y| = 0) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      PureRepChangeBridgeIIHyp (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ},
        2 * oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
        ∀ {δβ : ℕ → ℝ},
        (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
            (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) *
              twoLoopBetaSchedule (Spin4kGroup k)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
              identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                (spin4kIsCompactConnectedSimpleLieGroup k hk))
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                    (canonicalCubeScale
                      (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                    (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                        (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) := by
  let _ : Fintype (MonoidHom.id (Spin4kGroup k)).ker := (identityKerFin (Spin4kGroup k)).fintype
  have hsp := spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero k hk
  have htriv := trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff
    (spin4kDiracFaithfulCarrier k hk) (spin4kIsCompactConnectedSimpleLieGroup k hk)
    (MonoidHom.id (Spin4kGroup k)) continuous_id Measure.map_id
    (fun z ↦ Subtype.ext z.2)
  exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, htriv.2.2.2.2.1, htriv.2.2.2.2.2.2,
    fun {_ℓ_conf} hℓ hpure {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_pureRepChangeBridgeII
        (spin4kDiracFaithfulCarrier k hk) (spin4kIsCompactConnectedSimpleLieGroup k hk)
        hℓ hpure hβc hδ_lo hδ_zero K hK_top hcold⟩

/-!
## Section 2 (`B2DC2`): Single-Plaquette Quartic Casimir Defect Variance, `(2 * R + 1)`-Ball
`≤ 768 * (R + 2)^3` Collar Duhamel IBP, & Spanning-Cut-Set Exterior Localization
-/

/-- Canonical reference plaquette `(0, (0, 1))` at the origin of `cube4 M`. -/
def originPlaq4D (M : ℕ) : Plaquette4D (cube4 M) :=
  (0, ⟨(0, 1), by decide⟩)

/-- Single-plaquette Killing-matched quartic Casimir defect functional on `u : G_sc` at lattice
    spacing `a` (whose 24-face unit-cube average is `cubeQuarticDefectField`). -/
def singlePlaqQuarticDefect
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (a : ℝ) (u : G_sc) : ℝ :=
  -(a⁻¹ ^ 4) *
    ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)) -
      killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ))))

/-- Single-plaquette quartic Casimir defect variance under `(G_sc, F_sc.wilsonPlaq, β_sc)` at
    `originPlaq4D M`. -/
def plaqQuarticDefectVar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (β_sc : ℝ) (M : ℕ) [NeZero M] (a : ℝ) : ℝ :=
  ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
    (fun U ↦ (singlePlaqQuarticDefect F_sc L π_G a (plaquetteHolonomy4D U (originPlaq4D M)) -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun V ↦ singlePlaqQuarticDefect F_sc L π_G a
          (plaquetteHolonomy4D V (originPlaq4D M)))) ^ 2)

private lemma ymExpect4D_cube4_plaquette_eq_originPlaq
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs_inv : ∀ u : G_sc, s u⁻¹ = s u) (β : ℝ)
    {M : ℕ} [NeZero M]
    {q : G_sc → ℝ} (hq_inv : ∀ u : G_sc, q u⁻¹ = q u) (f : ℝ → ℝ)
    (p : Plaquette4D (cube4 M)) :
    ymExpect4D G_sc s β (cube4 M) (fun U ↦ f (q (plaquetteHolonomy4D U p))) =
      ymExpect4D G_sc s β (cube4 M)
        (fun U ↦ f (q (plaquetteHolonomy4D U (originPlaq4D M)))) := by
  obtain ⟨y, ⟨⟨a, b⟩, hab⟩⟩ := p
  obtain ⟨σ, ha, hb⟩ := exists_perm_plane a b hab
  have hcube_σ : (cube4 M) ∘ σ = cube4 M := rfl
  have h1 : ymExpect4D G_sc s β (cube4 M)
        (fun U ↦ f (q (plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩)))) =
      ymExpect4D G_sc s β (cube4 M)
        (fun U ↦ f (plaqVal q 0 1 lt01 U (permSitePull σ y))) := by
    have hp := ymExpect4D_perm_axes G_sc hs_inv β (cube4 M) σ
      (fun U : Link4D (cube4 M) → G_sc ↦
        f (q (plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩))))
    rw [← hp]
    have hpt : ∀ U : Link4D ((cube4 M) ∘ σ) → G_sc,
        q (plaquetteHolonomy4D (permLinkConfig G_sc σ U) (y, ⟨(a, b), hab⟩)) =
          plaqVal q 0 1 lt01 U (permSitePull σ y) :=
      fun U ↦ plaqVal_perm_rev hq_inv σ U y hab lt01 ha hb
    simp only [hpt]
    rfl
  have hsite : ∀ x : Site4D (cube4 M), ymExpect4D G_sc s β (cube4 M)
        (fun U ↦ f (plaqVal q 0 1 lt01 U x)) =
      ymExpect4D G_sc s β (cube4 M) (fun U ↦ f (plaqVal q 0 1 lt01 U 0)) := by
    intro x
    have h := Aperanton.Peristrophe.ymExpect4D_shiftConfig (N := cube4 M) s β (x - 0)
      (fun U : Link4D (cube4 M) → G_sc ↦ f (plaqVal q 0 1 lt01 U x))
    have hpt : ∀ U : Link4D (cube4 M) → G_sc,
        plaqVal q 0 1 lt01 (Aperanton.Peristrophe.shiftConfig (x - 0) U) x =
          plaqVal q 0 1 lt01 U 0 := fun U ↦ by
      have h0 := Aperanton.PlaquetteLargeFieldRate4D.plaqVal_shiftConfig q 0 1 lt01 (x - 0) U 0
      have hxy : (0 : Site4D (cube4 M)) + (x - 0) = x := by abel
      rw [hxy] at h0
      exact h0
    simp only [hpt] at h
    exact h.symm
  rw [h1]
  exact hsite _

/-- **`B2DC2a-1` (`cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar` — zero open hypotheses):**
    Exact constant-`1` (`24 / 24 = 1`) reduction of 24-face `cubeQuarticDefectField` variance on
    `cube4 M` to **single-plaquette** quartic Casimir defect variance `plaqQuarticDefectVar` at
    `originPlaq4D M = (0, (0, 1))`. -/
theorem cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (β_sc : ℝ) (M : ℕ) [NeZero M] (a : ℝ) :
    0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc M a ∧
    (∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      cubeQuarticDefectField F_sc L π_G a x U =
        (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          singlePlaqQuarticDefect F_sc L π_G a
            (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ∧
    ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (cubeQuarticDefectField F_sc L π_G a 0 U -
          fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
            (cubeQuarticDefectField F_sc L π_G a)) ^ 2) ≤
      plaqQuarticDefectVar F_sc L π_G β_sc M a := by
  have hsF_laws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hsF_laws.2.1
  have hsF_inv : ∀ u : G_sc, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u := hsF_laws.2.2.2.1
  have hZ_pos := wilsonPartition4D_pos G_sc hsF_cont β_sc (cube4 M)
  have hvar_nn : 0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc M a :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
  have havg : ∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      cubeQuarticDefectField F_sc L π_G a x U =
        (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          singlePlaqQuarticDefect F_sc L π_G a
            (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) := fun x U ↦ by
    unfold cubeQuarticDefectField singlePlaqQuarticDefect
    rw [← Finset.mul_sum]
    ring
  refine ⟨hvar_nn, havg, ?_⟩
  let q : G_sc → ℝ := singlePlaqQuarticDefect F_sc L π_G a
  have hq_cont : Continuous q := by
    unfold q singlePlaqQuarticDefect
    have h1 : Continuous (fun u : G_sc ↦
        (killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ))) :=
      continuous_const.mul
        ((continuous_const (y := (1 : ℝ))).sub
          ((L.carrier.continuous_wilsonPlaq.comp hπG_cont).div_const (L.repDim : ℝ)))
    have h2 : Continuous (fun u : G_sc ↦
        killingAmplitudeRatio F_sc L *
          ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ)))) :=
      continuous_const.mul
        (continuous_const.mul
          ((continuous_const (y := (1 : ℝ))).sub (hsF_cont.div_const (d_sc : ℝ))))
    exact continuous_const.mul (h1.sub h2)
  have hq_inv : ∀ u : G_sc, q u⁻¹ = q u := fun u ↦ by
    unfold q singlePlaqQuarticDefect
    rw [map_inv, L.carrier.wilsonPlaq_inv (π_G u), hsF_inv u]
  let pFace : CubeFace4D → Plaquette4D (cube4 M) := fun f ↦ (cubeShiftSite 0 f.1.1, f.1.2)
  let m₀ : ℝ := ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
    (fun V ↦ q (plaquetteHolonomy4D V (originPlaq4D M)))
  have hface_mean : ∀ f : CubeFace4D,
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun V ↦ q (plaquetteHolonomy4D V (pFace f))) = m₀ :=
    fun f ↦ ymExpect4D_cube4_plaquette_eq_originPlaq hsF_inv β_sc hq_inv id (pFace f)
  have hface_var : ∀ f : CubeFace4D,
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2) =
      plaqQuarticDefectVar F_sc L π_G β_sc M a :=
    fun f ↦ ymExpect4D_cube4_plaquette_eq_originPlaq hsF_inv β_sc hq_inv
      (fun r ↦ (r - m₀) ^ 2) (pFace f)
  have hB_w := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hsF_cont β_sc
  have hmean_cube : fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
        (cubeQuarticDefectField F_sc L π_G a) = m₀ := by
    unfold fieldMean ymExpect4D
    have hnum_eq : (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * cubeQuarticDefectField F_sc L π_G a 0 U) =
        fun U ↦ (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          (wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * q (plaquetteHolonomy4D U (pFace f))) := by
      funext U
      rw [havg 0 U, ← mul_assoc, mul_comm (wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U) (1 / 24 : ℝ),
        mul_assoc, Finset.mul_sum]
    have hint_m : ∀ f ∈ (Finset.univ : Finset CubeFace4D),
        Integrable (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * q (plaquetteHolonomy4D U (pFace f)))
          (linkHaar4D G_sc (cube4 M)) := fun f _ ↦ by
      have hc : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U * q (plaquetteHolonomy4D U (pFace f))) :=
        hB_w.mul (hq_cont.comp (continuous_plaquetteHolonomy4D G_sc (pFace f)))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hnum_eq, integral_const_mul, integral_finsetSum Finset.univ hint_m,
      mul_div_assoc, Finset.sum_div]
    have hsum_m₀ : (∑ f : CubeFace4D,
          (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            q (plaquetteHolonomy4D U (pFace f)) ∂(linkHaar4D G_sc (cube4 M))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)) = 24 * m₀ := by
      have hc : ∀ f ∈ (Finset.univ : Finset CubeFace4D),
          (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            q (plaquetteHolonomy4D U (pFace f)) ∂(linkHaar4D G_sc (cube4 M))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) = m₀ :=
        fun f _ ↦ hface_mean f
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul]
      norm_num
    rw [hsum_m₀]; ring
  have hpt_cs : ∀ U : Link4D (cube4 M) → G_sc,
      (cubeQuarticDefectField F_sc L π_G a 0 U -
          fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (cubeQuarticDefectField F_sc L π_G a)) ^ 2 ≤
        (1 / 24 : ℝ) * ∑ f : CubeFace4D, (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2 := by
    intro U
    rw [havg 0 U, hmean_cube]
    let X : CubeFace4D → ℝ := fun f ↦ q (plaquetteHolonomy4D U (pFace f)) - m₀
    have h24 : (∑ _f : CubeFace4D, (1 : ℝ)) = 24 := by
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; norm_num
    have hsub : (1 / 24 : ℝ) * (∑ f : CubeFace4D, q (plaquetteHolonomy4D U (pFace f))) - m₀ =
        (1 / 24 : ℝ) * ∑ f : CubeFace4D, X f := by
      dsimp only [X]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul]
      ring
    rw [hsub]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset CubeFace4D)) (f := X)
    rw [Finset.card_univ, card_cubeFace4D] at hcs
    have hcs' : (∑ f : CubeFace4D, X f) ^ 2 ≤ 24 * ∑ f : CubeFace4D, (X f) ^ 2 := by
      exact_mod_cast hcs
    calc ((1 / 24 : ℝ) * ∑ f : CubeFace4D, X f) ^ 2
        = (1 / 576 : ℝ) * (∑ f : CubeFace4D, X f) ^ 2 := by ring
      _ ≤ (1 / 576 : ℝ) * (24 * ∑ f : CubeFace4D, (X f) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs' (by norm_num)
      _ = (1 / 24 : ℝ) * ∑ f : CubeFace4D, (X f) ^ 2 := by ring
  have hLHS_cont : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
      (cubeQuarticDefectField F_sc L π_G a 0 U -
        fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (cubeQuarticDefectField F_sc L π_G a)) ^ 2) := by
    have hc_cube : Continuous (cubeQuarticDefectField F_sc L π_G a (0 : Site4D (cube4 M))) := by
      rw [funext (havg 0)]
      exact continuous_const.mul (continuous_finsetSum _ fun f _ ↦
        hq_cont.comp (continuous_plaquetteHolonomy4D G_sc (pFace f)))
    exact (hc_cube.sub continuous_const).pow 2
  have hRHS_cont : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
      (1 / 24 : ℝ) * ∑ f : CubeFace4D, (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun f _ ↦
      ((hq_cont.comp (continuous_plaquetteHolonomy4D G_sc (pFace f))).sub continuous_const).pow 2)
  have hmono : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (cubeQuarticDefectField F_sc L π_G a 0 U -
          fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
            (cubeQuarticDefectField F_sc L π_G a)) ^ 2) ≤
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2) := by
    unfold ymExpect4D
    exact div_le_div_of_nonneg_right
      (integral_mono
        ((hB_w.mul hLHS_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hB_w.mul hRHS_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun U ↦ mul_le_mul_of_nonneg_left (hpt_cs U) (Real.exp_pos _).le)
      hZ_pos.le
  have hRHS_eq : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2) =
      plaqQuarticDefectVar F_sc L π_G β_sc M a := by
    unfold ymExpect4D
    have hnum_eq : (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            ((1 / 24 : ℝ) * ∑ f : CubeFace4D,
              (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2)) =
        fun U ↦ (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          (wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2) := by
      funext U
      rw [← mul_assoc, mul_comm (wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U) (1 / 24 : ℝ),
        mul_assoc, Finset.mul_sum]
    have hint_v : ∀ f ∈ (Finset.univ : Finset CubeFace4D),
        Integrable (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2)
          (linkHaar4D G_sc (cube4 M)) := fun f _ ↦ by
      have hc : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
          wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2) :=
        hB_w.mul (((hq_cont.comp (continuous_plaquetteHolonomy4D G_sc (pFace f))).sub
          continuous_const).pow 2)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hnum_eq, integral_const_mul, integral_finsetSum Finset.univ hint_v,
      mul_div_assoc, Finset.sum_div]
    have hsum_v : (∑ f : CubeFace4D,
          (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2 ∂(linkHaar4D G_sc (cube4 M))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)) =
        24 * plaqQuarticDefectVar F_sc L π_G β_sc M a := by
      have hc : ∀ f ∈ (Finset.univ : Finset CubeFace4D),
          (∫ U, wilsonBoltzmann4D F_sc.wilsonPlaq β_sc U *
            (q (plaquetteHolonomy4D U (pFace f)) - m₀) ^ 2 ∂(linkHaar4D G_sc (cube4 M))) /
            wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) =
          plaqQuarticDefectVar F_sc L π_G β_sc M a :=
        fun f _ ↦ hface_var f
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul]
      norm_num
    rw [hsum_v]; ring
  exact hmono.trans_eq hRHS_eq

/-- Interpolated Duhamel plaquette class function
    `duhamelBridgePlaq s₀ s₁ β₀ β₁ t u = (1 - t) * β₀ * s₀ u + t * β₁ * s₁ u`, realizing the
    `t`-interpolated Duhamel expectation as an exact unit-coupling Wilson measure! -/
def duhamelBridgePlaq {G_sc : Type} (s₀ s₁ : G_sc → ℝ) (β₀ β₁ t : ℝ) (u : G_sc) : ℝ :=
  (1 - t) * β₀ * s₀ u + t * β₁ * s₁ u

/-- **`B2DC2a-2` (`duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq` — zero open
    hypotheses):**
    Identifies `duhamelActionExpect (linkHaar4D G_sc (cube4 M)) (wilsonAction4D s₀ β₀)
    (wilsonAction4D s₁ β₁) Φ t` identically with the single-plaquette Wilson expectation
    `ymExpect4D G_sc (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) 1 (cube4 M) Φ` at every `t : ℝ` and every
    integrable/measurable `Φ`. -/
theorem duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s₀ s₁ : G_sc → ℝ} (hs₀ : Continuous s₀) (hs₁ : Continuous s₁)
    (β₀ β₁ t : ℝ) {M : ℕ} [NeZero M] :
    Continuous (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) ∧
    (∀ U : Link4D (cube4 M) → G_sc,
      wilsonAction4D (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) 1 U =
        (1 - t) * wilsonAction4D s₀ β₀ U + t * wilsonAction4D s₁ β₁ U) ∧
    (∀ Φ : (Link4D (cube4 M) → G_sc) → ℝ,
      duhamelActionExpect (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D s₀ β₀) (wilsonAction4D s₁ β₁) Φ t =
        ymExpect4D G_sc (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) 1 (cube4 M) Φ) := by
  have hcont : Continuous (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) := by
    unfold duhamelBridgePlaq
    exact (continuous_const.mul hs₀).add (continuous_const.mul hs₁)
  have hact : ∀ U : Link4D (cube4 M) → G_sc,
      wilsonAction4D (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) 1 U =
        (1 - t) * wilsonAction4D s₀ β₀ U + t * wilsonAction4D s₁ β₁ U := fun U ↦ by
    unfold wilsonAction4D duhamelBridgePlaq
    rw [one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  refine ⟨hcont, hact, fun Φ ↦ ?_⟩
  unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D wilsonBoltzmann4D
  simp_rw [hact]

/-- Enumerates the `4` boundary directed links of `p : Plaquette4D (cube4 M)`. -/
def plaqEdgeLink4D {M : ℕ} (p : Plaquette4D (cube4 M)) (i : Fin 4) : Link4D (cube4 M) :=
  match i with
  | 0 => (p.1, p.2.1.1)
  | 1 => (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  | 2 => (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  | 3 => (p.1, p.2.1.2)

/-- Strictly interior plaquettes of the `(2 * R + 1)`-ball `ballLinkPred M R z`: all `4` boundary
    links lie inside `ballLinkPred M R z`. -/
def ballInteriorPlaqPred (M R : ℕ) (z : Site4D (cube4 M)) (p : Plaquette4D (cube4 M)) : Prop :=
  ∀ i : Fin 4, ballLinkPred M R z (plaqEdgeLink4D p i)

/-- Collar-crossing plaquettes of the `(2 * R + 1)`-ball `ballLinkPred M R z`: plaquettes reading
    at least one interior link and at least one exterior link. -/
def ballCollarPlaqPred (M R : ℕ) (z : Site4D (cube4 M)) (p : Plaquette4D (cube4 M)) : Prop :=
  plaqTouchesBall M R z p = true ∧ ¬ ballInteriorPlaqPred M R z p

/-- Finset of collar-crossing plaquettes of `ballLinkPred M R z` on `cube4 M`. -/
def ballCollarPlaqFinset (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Finset (Plaquette4D (cube4 M)) := by
  classical
  exact Finset.univ.filter (ballCollarPlaqPred M R z)

/-- Strictly interior bulk action on `ballLinkPred M R z` (independent of exterior `W`). -/
def ballBulkAction {G : Type} [Group G] (s : G → ℝ) (β : ℝ)
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M R z) → G) : ℝ := by
  classical
  exact β * ∑ p ∈ Finset.univ.filter (ballInteriorPlaqPred M R z),
    s (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) p)

/-- Collar-crossing boundary action on `ballCollarPlaqFinset M R z` coupling `u_in` to `W`. -/
def ballCollarAction {G : Type} [Group G] (s : G → ℝ) (β : ℝ)
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M R z) → G) : ℝ :=
  β * ∑ p ∈ ballCollarPlaqFinset M R z,
    s (plaquetteHolonomy4D (patchBallLinks M R z u_in W) p)

private def insertAxis4 {α : Type} (μ : Fin 4) (v₀ : α) (rest : Fin 3 → α) (i : Fin 4) : α :=
  match i with
  | 0 => if μ = 0 then v₀ else rest 0
  | 1 => if μ = 1 then v₀ else if μ = 0 then rest 0 else rest 1
  | 2 => if μ = 2 then v₀ else if μ = 3 then rest 2 else rest 1
  | 3 => if μ = 3 then v₀ else rest 2

private def removeAxis4 {α : Type} (μ : Fin 4) (f : Fin 4 → α) (j : Fin 3) : α :=
  match j with
  | 0 => if μ = 0 then f 1 else f 0
  | 1 => if μ = 0 ∨ μ = 1 then f 2 else f 1
  | 2 => if μ = 3 then f 2 else f 3

private lemma insertAxis4_removeAxis4 {α : Type} (μ : Fin 4) (f : Fin 4 → α) :
    insertAxis4 μ (f μ) (removeAxis4 μ f) = f := by
  funext ν
  fin_cases μ <;> fin_cases ν <;> rfl

private def shellCoordChoice (M R : ℕ) (u : ZMod M) (s : Fin 4) : ZMod M :=
  match s with
  | 0 => u + (R : ZMod M)
  | 1 => u - (R : ZMod M)
  | 2 => u + ((R + 1 : ℕ) : ZMod M)
  | 3 => u - ((R + 1 : ℕ) : ZMod M)

private def ballCoordChoice (M R : ℕ) (u : ZMod M) (k : Fin (2 * (R + 2))) : ZMod M :=
  if k.1 < R + 2 then u + (k.1 : ZMod M) else u - ((k.1 - (R + 2) : ℕ) : ZMod M)

private lemma exists_shellCoordChoice {M R : ℕ} [NeZero M] (u v : ZMod M)
    (hlo : R ≤ torusCoordDist M u v) (hhi : torusCoordDist M u v ≤ R + 1) :
    ∃ s : Fin 4, shellCoordChoice M R u s = v := by
  set d := torusCoordDist M u v
  have hd_cases : d = R ∨ d = R + 1 := by omega
  have hval_or : (v - u).val = d ∨ (u - v).val = d := by
    unfold d torusCoordDist
    rcases le_total (u - v).val (v - u).val with h | h
    · exact Or.inr (min_eq_left h).symm
    · exact Or.inl (min_eq_right h).symm
  rcases hd_cases with hdR | hdR1 <;> rcases hval_or with hvu | huv
  · refine ⟨0, ?_⟩
    unfold shellCoordChoice
    have hcast : ((v - u).val : ZMod M) = (R : ZMod M) := by rw [hvu, hdR]
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast]; ring
  · refine ⟨1, ?_⟩
    unfold shellCoordChoice
    have hcast : ((u - v).val : ZMod M) = (R : ZMod M) := by rw [huv, hdR]
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast]; ring
  · refine ⟨2, ?_⟩
    unfold shellCoordChoice
    have hcast : ((v - u).val : ZMod M) = ((R + 1 : ℕ) : ZMod M) := by rw [hvu, hdR1]
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast]; ring
  · refine ⟨3, ?_⟩
    unfold shellCoordChoice
    have hcast : ((u - v).val : ZMod M) = ((R + 1 : ℕ) : ZMod M) := by rw [huv, hdR1]
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast]; ring

private lemma exists_ballCoordChoice {M R : ℕ} [NeZero M] (u v : ZMod M)
    (hhi : torusCoordDist M u v ≤ R + 1) :
    ∃ k : Fin (2 * (R + 2)), ballCoordChoice M R u k = v := by
  set d := torusCoordDist M u v
  have hd_lt : d < R + 2 := by omega
  have hval_or : (v - u).val = d ∨ (u - v).val = d := by
    unfold d torusCoordDist
    rcases le_total (u - v).val (v - u).val with h | h
    · exact Or.inr (min_eq_left h).symm
    · exact Or.inl (min_eq_right h).symm
  rcases hval_or with hvu | huv
  · refine ⟨⟨d, by omega⟩, ?_⟩
    unfold ballCoordChoice
    simp only [hd_lt, ↓reduceIte]
    have hcast : ((v - u).val : ZMod M) = (d : ZMod M) := by rw [hvu]
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast]; ring
  · refine ⟨⟨(R + 2) + d, by omega⟩, ?_⟩
    have hnot_lt : ¬ ((R + 2) + d < R + 2) := by omega
    have hsub_eq : (R + 2) + d - (R + 2) = d := by omega
    unfold ballCoordChoice
    simp only [hnot_lt, ↓reduceIte, hsub_eq]
    have hcast : ((u - v).val : ZMod M) = (d : ZMod M) := by rw [huv]
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast]; ring

/-- **`B2DC2b` (`ballCollarPlaqFinset_shell_and_card_le_768_cube` — zero open hypotheses):**
    On any `cube4 M` (`[NeZero M]`), radius `R : ℕ`, and center `z : Site4D (cube4 M)`:
    1. Every collar plaquette `q ∈ ballCollarPlaqFinset M R z` lies in the thin 2-layer shell
       `R ≤ torusInfDist M z q.1 ∧ torusInfDist M z q.1 ≤ R + 1`;
    2. The collar plaquette count satisfies the `O(R³)` surface-area bound
       `(ballCollarPlaqFinset M R z).card ≤ 768 * (R + 2) ^ 3`! -/
theorem ballCollarPlaqFinset_shell_and_card_le_768_cube
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    (∀ q ∈ ballCollarPlaqFinset M R z,
      R ≤ torusInfDist M z q.1 ∧ torusInfDist M z q.1 ≤ R + 1) ∧
    (ballCollarPlaqFinset M R z).card ≤ 768 * (R + 2) ^ 3 := by
  classical
  have hshell : ∀ q ∈ ballCollarPlaqFinset M R z,
      R ≤ torusInfDist M z q.1 ∧ torusInfDist M z q.1 ≤ R + 1 := by
    intro q hq
    unfold ballCollarPlaqFinset at hq
    obtain ⟨htouch, hnot_int⟩ := (Finset.mem_filter.mp hq).2
    unfold plaqTouchesBall at htouch
    rw [decide_eq_true_eq] at htouch
    have hhi : torusInfDist M z q.1 ≤ R + 1 := by
      rcases htouch with h0 | h1 | h2
      · omega
      · have hs := torusInfDist_shiftSite4D_le_one q.1 q.2.1.1
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (shiftSite4D q.1 q.2.1.1) q.1
        omega
      · have hs := torusInfDist_shiftSite4D_le_one q.1 q.2.1.2
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (shiftSite4D q.1 q.2.1.2) q.1
        omega
    have hlo : R ≤ torusInfDist M z q.1 := by
      by_contra hlt
      apply hnot_int
      intro i
      have hxR : torusInfDist M z q.1 + 1 ≤ R := by omega
      fin_cases i
      · exact (Nat.le_add_right _ 1).trans hxR
      · change torusInfDist M z (shiftSite4D q.1 q.2.1.1) ≤ R
        have htr := torusInfDist_triangle z q.1 (shiftSite4D q.1 q.2.1.1)
        have hs := torusInfDist_shiftSite4D_le_one q.1 q.2.1.1
        omega
      · change torusInfDist M z (shiftSite4D q.1 q.2.1.2) ≤ R
        have htr := torusInfDist_triangle z q.1 (shiftSite4D q.1 q.2.1.2)
        have hs := torusInfDist_shiftSite4D_le_one q.1 q.2.1.2
        omega
      · exact (Nat.le_add_right _ 1).trans hxR
    exact ⟨hlo, hhi⟩
  refine ⟨hshell, ?_⟩
  let Param := PlaqPlane4D × Fin 4 × Fin 4 × (Fin 3 → Fin (2 * (R + 2)))
  let otherAxis : Fin 4 → Fin 3 → Fin 4
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2
  have hremove_eq : ∀ (μ : Fin 4) (f : Fin 4 → ZMod M) (j : Fin 3),
      removeAxis4 μ f j = f (otherAxis μ j) := by
    intro μ f j; fin_cases μ <;> fin_cases j <;> rfl
  let mkPlaq : Param → Plaquette4D (cube4 M) := fun ⟨pl, μ, s, ks⟩ ↦
    (insertAxis4 μ (shellCoordChoice M R (z μ) s)
      (fun j ↦ ballCoordChoice M R (z (otherAxis μ j)) (ks j)), pl)
  have hsub : ballCollarPlaqFinset M R z ⊆ Finset.univ.image mkPlaq := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := hshell q hq
    rcases q with ⟨x, pl⟩
    dsimp only at hlo hhi
    have hex_μ : ∃ μ : Fin 4, R ≤ torusCoordDist M (z μ) (x μ) := by
      rcases Nat.eq_zero_or_pos R with rfl | hR_pos
      · exact ⟨0, Nat.zero_le _⟩
      · by_contra hno
        push Not at hno
        have hsup_le : torusInfDist M z x ≤ R - 1 :=
          Finset.sup_le fun μ _ ↦ Nat.le_sub_one_of_lt (hno μ)
        omega
    obtain ⟨μ, hμ_lo⟩ := hex_μ
    have hall_hi : ∀ ν : Fin 4, torusCoordDist M (z ν) (x ν) ≤ R + 1 := fun ν ↦
      (Finset.le_sup (f := fun α : Fin 4 ↦ torusCoordDist M (z α) (x α))
        (Finset.mem_univ ν)).trans hhi
    obtain ⟨s, hs⟩ := exists_shellCoordChoice (M := M) (z μ) (x μ) hμ_lo (hall_hi μ)
    have hex_k : ∀ ν : Fin 4, ∃ k : Fin (2 * (R + 2)), ballCoordChoice M R (z ν) k = x ν :=
      fun ν ↦ exists_ballCoordChoice (M := M) (z ν) (x ν) (hall_hi ν)
    let kFn : Fin 4 → Fin (2 * (R + 2)) := fun ν ↦ Classical.choose (hex_k ν)
    have hkFn : ∀ ν : Fin 4, ballCoordChoice M R (z ν) (kFn ν) = x ν :=
      fun ν ↦ Classical.choose_spec (hex_k ν)
    refine Finset.mem_image.mpr
      ⟨(pl, μ, s, fun j ↦ kFn (otherAxis μ j)), Finset.mem_univ _, ?_⟩
    dsimp only [mkPlaq]
    congr 1
    have hrest_eq : (fun j : Fin 3 ↦ ballCoordChoice M R (z (otherAxis μ j))
          (kFn (otherAxis μ j))) = removeAxis4 μ x := by
      funext j
      rw [hkFn (otherAxis μ j), hremove_eq μ x j]
    rw [hrest_eq, hs]
    exact insertAxis4_removeAxis4 (α := ZMod M) μ x
  have hcard_pl : Fintype.card PlaqPlane4D = 6 := by decide
  have hcard_param : Fintype.card Param = 768 * (R + 2) ^ 3 := by
    dsimp only [Param]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hcard_pl,
      Finset.prod_const, Finset.card_univ]
    ring
  calc (ballCollarPlaqFinset M R z).card
      ≤ (Finset.univ.image mkPlaq).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
    _ = 768 * (R + 2) ^ 3 := by rw [Finset.card_univ, hcard_param]

/-- Any plaquette `p` based at `z = p.1` has all `4` of its boundary links inside
    `ballLinkPred M R p.1` whenever `1 ≤ R`. -/
theorem plaq_holonomy_local_in_ballLinkPred
    {G : Type} [Group G] {M R : ℕ} [NeZero M] (hr : 1 ≤ R)
    (p : Plaquette4D (cube4 M)) :
    (∀ i : Fin 4, ballLinkPred M R p.1 (plaqEdgeLink4D p i)) ∧
    ∀ (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) →
      plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  have hall : ∀ i : Fin 4, ballLinkPred M R p.1 (plaqEdgeLink4D p i) := by
    intro i
    fin_cases i
    · change torusInfDist M p.1 p.1 ≤ R
      rw [torusInfDist_self]; exact Nat.zero_le R
    · change torusInfDist M p.1 (shiftSite4D p.1 p.2.1.1) ≤ R
      exact (torusInfDist_shiftSite4D_le_one p.1 p.2.1.1).trans hr
    · change torusInfDist M p.1 (shiftSite4D p.1 p.2.1.2) ≤ R
      exact (torusInfDist_shiftSite4D_le_one p.1 p.2.1.2).trans hr
    · change torusInfDist M p.1 p.1 ≤ R
      rw [torusInfDist_self]; exact Nat.zero_le R
  refine ⟨hall, fun U₁ U₂ hU ↦ ?_⟩
  have h0 := hU _ (hall 0)
  have h1 := hU _ (hall 1)
  have h2 := hU _ (hall 2)
  have h3 := hU _ (hall 3)
  dsimp only [plaqEdgeLink4D] at h0 h1 h2 h3
  unfold plaquetteHolonomy4D
  dsimp only
  rw [h0, h1, h2, h3]

private lemma duhamelActionCovPair_sum_finset
    {Ω ι : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ X : Ω → ℝ} (S : Finset ι) (Y : ι → Ω → ℝ)
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hX_m : AEStronglyMeasurable X μ)
    (hY_m : ∀ i ∈ S, AEStronglyMeasurable (Y i) μ)
    {B₀ B₁ B_X : ℝ} (B_Y : ι → ℝ)
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hX_b : ∀ ω, |X ω| ≤ B_X)
    (hY_b : ∀ i ∈ S, ∀ ω, |Y i ω| ≤ B_Y i) (t : ℝ) :
    duhamelActionCovPair μ A₀ A₁ X (fun ω ↦ ∑ i ∈ S, Y i ω) t =
      ∑ i ∈ S, duhamelActionCovPair μ A₀ A₁ X (Y i) t := by
  have hZ_ne : duhamelActionPartition μ A₀ A₁ t ≠ 0 :=
    ((hasDerivAt_duhamelActionExpect_and_ftc μ hA₀_m hA₁_m hX_m hA₀_b hA₁_b hX_b).1 t).ne'
  have hint_wt : ∀ (f : Ω → ℝ), AEStronglyMeasurable f μ →
      (∃ B : ℝ, ∀ ω, |f ω| ≤ B) →
      Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * f ω) μ := by
    intro f hf_m ⟨B, hf_b⟩
    refine (integrable_const (Real.exp (|1 - t| * |B₀| + |t| * |B₁|) * max 0 B)).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        ((hA₀_m.const_mul (1 - t)).add (hA₁_m.const_mul t))).mul hf_m)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : (1 - t) * A₀ ω + t * A₁ ω ≤ |1 - t| * |B₀| + |t| * |B₁| := by
      have h1 : (1 - t) * A₀ ω ≤ |(1 - t) * A₀ ω| := le_abs_self _
      have h2 : t * A₁ ω ≤ |t * A₁ ω| := le_abs_self _
      rw [abs_mul] at h1 h2
      have hB0 : |A₀ ω| ≤ |B₀| := (hA₀_b ω).trans (le_abs_self B₀)
      have hB1 : |A₁ ω| ≤ |B₁| := (hA₁_b ω).trans (le_abs_self B₁)
      linarith [mul_le_mul_of_nonneg_left hB0 (abs_nonneg (1 - t)),
        mul_le_mul_of_nonneg_left hB1 (abs_nonneg t)]
    exact mul_le_mul (Real.exp_le_exp.mpr hexp_le)
      ((hf_b ω).trans (le_max_right 0 B)) (abs_nonneg _) (Real.exp_pos _).le
  have hexp_sum : ∀ (Z : ι → Ω → ℝ),
      (∀ i ∈ S, Integrable (fun ω ↦ Real.exp ((1 - t) * A₀ ω + t * A₁ ω) * Z i ω) μ) →
      duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∑ i ∈ S, Z i ω) t =
        ∑ i ∈ S, duhamelActionExpect μ A₀ A₁ (Z i) t := by
    intro Z hZ_int
    unfold duhamelActionExpect
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum S hZ_int, Finset.sum_div]
  unfold duhamelActionCovPair
  dsimp only
  set mX := duhamelActionExpect μ A₀ A₁ X t
  let mY : ι → ℝ := fun i ↦ duhamelActionExpect μ A₀ A₁ (Y i) t
  have hmY_sum : duhamelActionExpect μ A₀ A₁ (fun ω ↦ ∑ i ∈ S, Y i ω) t = ∑ i ∈ S, mY i :=
    hexp_sum Y fun i hi ↦ hint_wt (Y i) (hY_m i hi) ⟨B_Y i, hY_b i hi⟩
  rw [hmY_sum]
  have hpt : (fun ω ↦ (X ω - mX) * ((∑ i ∈ S, Y i ω) - ∑ i ∈ S, mY i)) =
      fun ω ↦ ∑ i ∈ S, (X ω - mX) * (Y i ω - mY i) := by
    funext ω; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hpt]
  exact hexp_sum (fun i ω ↦ (X ω - mX) * (Y i ω - mY i)) fun i hi ↦
    hint_wt _ ((hX_m.sub aestronglyMeasurable_const).mul
      ((hY_m i hi).sub aestronglyMeasurable_const))
      ⟨(|B_X| + |mX|) * (|B_Y i| + |mY i|), fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul
          ((abs_sub _ _).trans (add_le_add ((hX_b ω).trans (le_abs_self _)) (le_rfl)))
          ((abs_sub _ _).trans (add_le_add ((hY_b i hi ω).trans (le_abs_self _)) (le_rfl)))
          (abs_nonneg _) (by positivity)⟩

/-- **`B2DC2c` (`ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le` — zero open
    hypotheses):**
    Exact `(2 * R + 1)`-ball interior collar Duhamel integration-by-parts (`τ ∈ [0, 1]`) and
    `768 * (R + 2)^3` surface-area covariance bound for any observable `Y` local in
    `ballLinkPred M R z`:
    1. `ballCondExpect G_sc s β M R z Y W₁ - ballCondExpect G_sc s β M R z Y W₀` equals the
       `τ ∈ [0, 1]` integral of the sum over `q ∈ ballCollarPlaqFinset M R z` of the single-collar
       plaquette Duhamel covariance `duhamelActionCovPair (ballLinkHaar G_sc M R z)`;
    2. Whenever each collar plaquette covariance is bounded by `η_col` across `τ ∈ Set.Icc 0 1`
       (`0 ≤ η_col`),
       `|ballCondExpect ... W₁ - ballCondExpect ... W₀| ≤ (768 * (R + 2)^3) * η_col`! -/
theorem ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ)
    {M R : ℕ} [NeZero M] (_hr : 1 ≤ R) (z : Site4D (cube4 M))
    {Y : (Link4D (cube4 M) → G_sc) → ℝ} (hY_cont : Continuous Y)
    (hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    (W₀ W₁ : Link4D (cube4 M) → G_sc) :
    (ballCondExpect G_sc s β M R z Y W₁ - ballCondExpect G_sc s β M R z Y W₀ =
      ∫ τ in (0 : ℝ)..1,
        ∑ q ∈ ballCollarPlaqFinset M R z,
          duhamelActionCovPair (ballLinkHaar G_sc M R z)
            (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₀ u_in)
            (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₁ u_in)
            (fun u_in ↦ Y (patchBallLinks M R z u_in (fun _ ↦ 1)))
            (fun u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q) -
              s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q))) τ) ∧
    (∀ {η_col : ℝ}, 0 ≤ η_col →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
            (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₀ u_in)
            (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₁ u_in)
            (fun u_in ↦ Y (patchBallLinks M R z u_in (fun _ ↦ 1)))
            (fun u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q) -
              s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q))) τ| ≤ η_col) →
      |ballCondExpect G_sc s β M R z Y W₁ - ballCondExpect G_sc s β M R z Y W₀| ≤
        (768 * ((R + 2 : ℕ) : ℝ) ^ 3) * η_col) := by
  classical
  have : IsProbabilityMeasure (ballLinkHaar G_sc M R z) := by
    unfold ballLinkHaar; infer_instance
  let A₀ : (Subtype (ballLinkPred M R z) → G_sc) → ℝ :=
    fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₀ u_in
  let A₁ : (Subtype (ballLinkPred M R z) → G_sc) → ℝ :=
    fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₁ u_in
  let Ψ : (Subtype (ballLinkPred M R z) → G_sc) → ℝ :=
    fun u_in ↦ Y (patchBallLinks M R z u_in (fun _ ↦ 1))
  let Δ_q : Plaquette4D (cube4 M) → (Subtype (ballLinkPred M R z) → G_sc) → ℝ :=
    fun q u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q) -
      s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q))
  have hpatch_cont : ∀ W : Link4D (cube4 M) → G_sc,
      Continuous (fun u_in : Subtype (ballLinkPred M R z) → G_sc ↦
        patchBallLinks M R z u_in W) := fun W ↦
    continuous_pi fun e ↦ by
      unfold patchBallLinks
      by_cases he : ballLinkPred M R z e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M R z))
      · simp only [he, ↓reduceDIte]; exact continuous_const
  have hbulk_cont : Continuous (ballBulkAction s β M R z) := by
    unfold ballBulkAction
    exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G_sc q).comp (hpatch_cont (fun _ ↦ 1))))
  have hcol_cont : ∀ W, Continuous (ballCollarAction s β M R z W) := fun W ↦ by
    unfold ballCollarAction
    exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G_sc q).comp (hpatch_cont W)))
  have hA₀_cont : Continuous A₀ := hbulk_cont.add (hcol_cont W₀)
  have hA₁_cont : Continuous A₁ := hbulk_cont.add (hcol_cont W₁)
  have hΨ_cont : Continuous Ψ := hY_cont.comp (hpatch_cont (fun _ ↦ 1))
  have hΔ_cont : ∀ q : Plaquette4D (cube4 M), Continuous (Δ_q q) := fun q ↦
    continuous_const.mul
      ((hs.comp ((continuous_plaquetteHolonomy4D G_sc q).comp (hpatch_cont W₁))).sub
       (hs.comp ((continuous_plaquetteHolonomy4D G_sc q).comp (hpatch_cont W₀))))
  obtain ⟨uA₀, _, huA₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA₀_cont.abs.continuousOn
  obtain ⟨uA₁, _, huA₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA₁_cont.abs.continuousOn
  obtain ⟨uΨ, _, huΨ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΨ_cont.abs.continuousOn
  obtain ⟨us, _, hus⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hs.abs.continuousOn
  have hΔ_b : ∀ q : Plaquette4D (cube4 M), ∀ u_in, |Δ_q q u_in| ≤ 2 * |β| * |s us| := by
    intro q u_in
    dsimp only [Δ_q]
    rw [abs_mul]
    have h1 : |s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q)| ≤ |s us| :=
      hus (Set.mem_univ _)
    have h0 : |s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q)| ≤ |s us| :=
      hus (Set.mem_univ _)
    calc |β| * |s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q) -
            s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q)|
        ≤ |β| * (|s us| + |s us|) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h0)) (abs_nonneg β)
      _ = 2 * |β| * |s us| := by ring
  have hftc_laws := hasDerivAt_duhamelActionExpect_and_ftc (ballLinkHaar G_sc M R z)
    hA₀_cont.aestronglyMeasurable hA₁_cont.aestronglyMeasurable hΨ_cont.aestronglyMeasurable
    (fun u ↦ huA₀ (Set.mem_univ u)) (fun u ↦ huA₁ (Set.mem_univ u))
    (fun u ↦ huΨ (Set.mem_univ u))
  have hcond_eq : ∀ W : Link4D (cube4 M) → G_sc,
      ballCondExpect G_sc s β M R z Y W =
        (∫ u_in, Real.exp (ballBulkAction s β M R z u_in +
            ballCollarAction s β M R z W u_in) * Ψ u_in ∂(ballLinkHaar G_sc M R z)) /
          ∫ u_in, Real.exp (ballBulkAction s β M R z u_in +
            ballCollarAction s β M R z W u_in) ∂(ballLinkHaar G_sc M R z) := by
    intro W
    let extB : ℝ := extWilsonBoltzmann G_sc s β M R z W
    have hboltz : ∀ u_in : Subtype (ballLinkPred M R z) → G_sc,
        wilsonBoltzmann4D s β (patchBallLinks M R z u_in W) =
          extB * Real.exp (ballBulkAction s β M R z u_in +
            ballCollarAction s β M R z W u_in) := by
      intro u_in
      unfold wilsonBoltzmann4D wilsonAction4D extB extWilsonBoltzmann
        ballBulkAction ballCollarAction ballCollarPlaqFinset
      rw [← Real.exp_add, ← mul_add, ← mul_add]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p ↦ plaqTouchesBall M R z p = true), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hnot : ¬ (plaqTouchesBall M R z p = true) := (Finset.mem_filter.mp hp).2
        unfold plaqTouchesBall at hnot
        rw [decide_eq_true_eq] at hnot
        push Not at hnot
        rcases hnot with ⟨h0, h1, h2⟩
        have hn0 : ¬ ballLinkPred M R z (p.1, p.2.1.1) := not_le.mpr h0
        have hn0' : ¬ ballLinkPred M R z (p.1, p.2.1.2) := not_le.mpr h0
        have hn1 : ¬ ballLinkPred M R z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
        have hn2 : ¬ ballLinkPred M R z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
        congr 1
        unfold plaquetteHolonomy4D patchBallLinks
        simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]
      · have hpart_filt : Finset.univ.filter (fun p ↦ plaqTouchesBall M R z p = true) =
            Finset.univ.filter (ballInteriorPlaqPred M R z) ∪
              Finset.univ.filter (ballCollarPlaqPred M R z) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
            ballCollarPlaqPred]
          constructor
          · intro ht
            by_cases hi : ballInteriorPlaqPred M R z p
            · exact Or.inl hi
            · exact Or.inr ⟨ht, hi⟩
          · rintro (hi | ⟨ht, _⟩)
            · unfold plaqTouchesBall
              rw [decide_eq_true_eq]
              exact Or.inl (hi 0)
            · exact ht
        have hdisj_filt : Disjoint
            (Finset.univ.filter (ballInteriorPlaqPred M R z))
            (Finset.univ.filter (ballCollarPlaqPred M R z)) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2
          exact h2.2 h1
        rw [hpart_filt, Finset.sum_union hdisj_filt]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hall : ∀ i : Fin 4, ballLinkPred M R z (plaqEdgeLink4D p i) :=
          (Finset.mem_filter.mp hp).2
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
        dsimp only [plaqEdgeLink4D] at h0 h1 h2 h3
        congr 1
        unfold plaquetteHolonomy4D patchBallLinks
        simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hΨ_W : ∀ u_in : Subtype (ballLinkPred M R z) → G_sc,
        Y (patchBallLinks M R z u_in W) = Ψ u_in := fun u_in ↦
      hY_loc _ _ fun e he ↦ by simp only [patchBallLinks, he, ↓reduceDIte]
    unfold ballCondExpect ballCondPartition
    have hnum : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M R z u_in W) *
          Y (patchBallLinks M R z u_in W)) =
        fun u_in ↦ extB * (Real.exp (ballBulkAction s β M R z u_in +
          ballCollarAction s β M R z W u_in) * Ψ u_in) := by
      funext u_in; rw [hboltz u_in, hΨ_W u_in, mul_assoc]
    simp_rw [hnum, hboltz, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have h0_eq : duhamelActionExpect (ballLinkHaar G_sc M R z) A₀ A₁ Ψ 0 =
      ballCondExpect G_sc s β M R z Y W₀ := by
    rw [hcond_eq W₀]
    unfold duhamelActionExpect duhamelActionPartition
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  have h1_eq : duhamelActionExpect (ballLinkHaar G_sc M R z) A₀ A₁ Ψ 1 =
      ballCondExpect G_sc s β M R z Y W₁ := by
    rw [hcond_eq W₁]
    unfold duhamelActionExpect duhamelActionPartition
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl
  have hcov_sum : ∀ τ : ℝ,
      duhamelActionCov (ballLinkHaar G_sc M R z) A₀ A₁ Ψ τ =
        ∑ q ∈ ballCollarPlaqFinset M R z,
          duhamelActionCovPair (ballLinkHaar G_sc M R z) A₀ A₁ Ψ (Δ_q q) τ := fun τ ↦ by
    have hdiff : (fun u_in ↦ A₁ u_in - A₀ u_in) =
        fun u_in ↦ ∑ q ∈ ballCollarPlaqFinset M R z, Δ_q q u_in := by
      funext u_in
      dsimp only [A₁, A₀, Δ_q]
      unfold ballCollarAction
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold duhamelActionCov
    rw [hdiff]
    exact duhamelActionCovPair_sum_finset (ballLinkHaar G_sc M R z)
      (ballCollarPlaqFinset M R z) Δ_q
      hA₀_cont.aestronglyMeasurable hA₁_cont.aestronglyMeasurable hΨ_cont.aestronglyMeasurable
      (fun q _ ↦ (hΔ_cont q).aestronglyMeasurable)
      (fun _ ↦ 2 * |β| * |s us|)
      (fun u ↦ huA₀ (Set.mem_univ u)) (fun u ↦ huA₁ (Set.mem_univ u))
      (fun u ↦ huΨ (Set.mem_univ u))
      (fun q _ u ↦ hΔ_b q u) τ
  have hftc_eq : ballCondExpect G_sc s β M R z Y W₁ - ballCondExpect G_sc s β M R z Y W₀ =
      ∫ τ in (0 : ℝ)..1,
        ∑ q ∈ ballCollarPlaqFinset M R z,
          duhamelActionCovPair (ballLinkHaar G_sc M R z) A₀ A₁ Ψ (Δ_q q) τ := by
    rw [← h1_eq, ← h0_eq, hftc_laws.2.2.2.2.2]
    exact intervalIntegral.integral_congr fun τ _ ↦ hcov_sum τ
  refine ⟨hftc_eq, fun {η_col} hη_nn hη_b ↦ ?_⟩
  rw [hftc_eq]
  have hcont_sum : Continuous (fun τ : ℝ ↦
      ∑ q ∈ ballCollarPlaqFinset M R z,
        duhamelActionCovPair (ballLinkHaar G_sc M R z) A₀ A₁ Ψ (Δ_q q) τ) := by
    rw [← funext hcov_sum]
    exact hftc_laws.2.2.1
  have hcard_le : ((ballCollarPlaqFinset M R z).card : ℝ) ≤ 768 * ((R + 2 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast (ballCollarPlaqFinset_shell_and_card_le_768_cube M R z).2
  have hpt_sum : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |∑ q ∈ ballCollarPlaqFinset M R z,
          duhamelActionCovPair (ballLinkHaar G_sc M R z) A₀ A₁ Ψ (Δ_q q) τ| ≤
        (768 * ((R + 2 : ℕ) : ℝ) ^ 3) * η_col := by
    intro τ hτ
    calc |∑ q ∈ ballCollarPlaqFinset M R z,
            duhamelActionCovPair (ballLinkHaar G_sc M R z) A₀ A₁ Ψ (Δ_q q) τ|
        ≤ ∑ q ∈ ballCollarPlaqFinset M R z,
            |duhamelActionCovPair (ballLinkHaar G_sc M R z) A₀ A₁ Ψ (Δ_q q) τ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ ballCollarPlaqFinset M R z, η_col :=
          Finset.sum_le_sum fun q hq ↦ hη_b τ hτ q hq
      _ = ((ballCollarPlaqFinset M R z).card : ℝ) * η_col := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (768 * ((R + 2 : ℕ) : ℝ) ^ 3) * η_col :=
          mul_le_mul_of_nonneg_right hcard_le hη_nn
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := (768 * ((R + 2 : ℕ) : ℝ) ^ 3) * η_col)
    fun τ hτ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hτ
      rw [Real.norm_eq_abs]
      exact hpt_sum τ ⟨hτ.1.le, hτ.2⟩
  have _ := hcont_sum
  rw [Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hint_norm
  exact hint_norm

/-- Base-site translated spanning-cut-set good event centered at `z : Site4D (cube4 M)`:
    configurations `U` whose translate `shiftConfig z U` (`e ↦ U (e.1 + z, e.2)`) lies in
    `spanningCutSetGoodEvent4D F ε₀ M R_cut`. -/
def shiftedSpanningCutSetGoodEvent4D
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ) (M R_cut : ℕ) (z : Site4D (cube4 M)) :
    Set (Link4D (cube4 M) → G) :=
  {U | Aperanton.Peristrophe.shiftConfig (-z) U ∈ spanningCutSetGoodEvent4D F ε₀ M R_cut}

private lemma ymExpect4D_mul_le_sqrt_sq_of_nonneg_bdd
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {f g : (Link4D (cube4 M) → G_sc) → ℝ}
    (hf_m : AEStronglyMeasurable f (linkHaar4D G_sc (cube4 M)))
    (hg_m : AEStronglyMeasurable g (linkHaar4D G_sc (cube4 M)))
    {Bf Bg : ℝ}
    (hf_nn : ∀ W, 0 ≤ f W) (hf_b : ∀ W, f W ≤ Bf)
    (hg_nn : ∀ W, 0 ≤ g W) (hg_b : ∀ W, g W ≤ Bg) :
    ymExpect4D G_sc s β (cube4 M) (fun W ↦ f W * g W) ≤
      Real.sqrt (ymExpect4D G_sc s β (cube4 M) (fun W ↦ (f W) ^ 2)) *
        Real.sqrt (ymExpect4D G_sc s β (cube4 M) (fun W ↦ (g W) ^ 2)) := by
  have hZ := wilsonPartition4D_pos G_sc hs β (cube4 M)
  have hw_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs β
  obtain ⟨W_w, _, hWw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hw_cont.abs.continuousOn
  have hint : ∀ (h : (Link4D (cube4 M) → G_sc) → ℝ),
      AEStronglyMeasurable h (linkHaar4D G_sc (cube4 M)) →
      ∀ {Bh : ℝ}, (∀ W, |h W| ≤ Bh) →
      Integrable (fun W ↦ wilsonBoltzmann4D s β W * h W) (linkHaar4D G_sc (cube4 M)) := by
    intro h hh_m Bh hh_b
    refine (integrable_const (|wilsonBoltzmann4D s β W_w| * max 0 Bh)).mono'
      (hw_cont.aestronglyMeasurable.mul hh_m) (Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hWw (Set.mem_univ W))
      ((hh_b W).trans (le_max_right 0 Bh)) (abs_nonneg _) (abs_nonneg _)
  have hBf_nn : 0 ≤ Bf := (hf_nn (fun _ ↦ 1)).trans (hf_b (fun _ ↦ 1))
  have hi_f2 : Integrable (fun W ↦ wilsonBoltzmann4D s β W * (f W) ^ 2)
      (linkHaar4D G_sc (cube4 M)) :=
    hint _ (hf_m.pow 2) (Bh := Bf ^ 2) fun W ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hf_nn W) (hf_b W) 2
  have hi_g2 : Integrable (fun W ↦ wilsonBoltzmann4D s β W * (g W) ^ 2)
      (linkHaar4D G_sc (cube4 M)) :=
    hint _ (hg_m.pow 2) (Bh := Bg ^ 2) fun W ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hg_nn W) (hg_b W) 2
  have hi_fg : Integrable (fun W ↦ wilsonBoltzmann4D s β W * (f W * g W))
      (linkHaar4D G_sc (cube4 M)) :=
    hint _ (hf_m.mul hg_m) (Bh := Bf * Bg) fun W ↦ by
      rw [abs_of_nonneg (mul_nonneg (hf_nn W) (hg_nn W))]
      exact mul_le_mul (hf_b W) (hg_b W) (hg_nn W) hBf_nn
  set u := ymExpect4D G_sc s β (cube4 M) (fun W ↦ (f W) ^ 2)
  set v := ymExpect4D G_sc s β (cube4 M) (fun W ↦ (g W) ^ 2)
  set c := ymExpect4D G_sc s β (cube4 M) (fun W ↦ f W * g W)
  have hu_nn : 0 ≤ u :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ.le
  have hv_nn : 0 ≤ v :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ.le
  have hc_nn : 0 ≤ c :=
    div_nonneg (integral_nonneg fun W ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn W) (hg_nn W))) hZ.le
  have hquad : ∀ r : ℝ, 0 ≤ u - (2 * r) * c + (r ^ 2) * v := fun r ↦ by
    have hq_nn : 0 ≤ (∫ W, wilsonBoltzmann4D s β W * (f W - r * g W) ^ 2
        ∂(linkHaar4D G_sc (cube4 M))) / wilsonPartition4D G_sc s β (cube4 M) :=
      div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ.le
    have hi_diff : Integrable (fun W ↦ wilsonBoltzmann4D s β W * (f W) ^ 2 -
        (2 * r) * (wilsonBoltzmann4D s β W * (f W * g W))) (linkHaar4D G_sc (cube4 M)) :=
      hi_f2.sub (hi_fg.const_mul (2 * r))
    have hpt_q : (fun W ↦ wilsonBoltzmann4D s β W * (f W - r * g W) ^ 2) =
        fun W ↦ (wilsonBoltzmann4D s β W * (f W) ^ 2 -
            (2 * r) * (wilsonBoltzmann4D s β W * (f W * g W))) +
          (r ^ 2) * (wilsonBoltzmann4D s β W * (g W) ^ 2) := by
      funext W; ring
    rw [hpt_q, integral_add hi_diff (hi_g2.const_mul (r ^ 2)),
      integral_sub hi_f2 (hi_fg.const_mul (2 * r)), integral_const_mul, integral_const_mul,
      add_div, sub_div, mul_div_assoc, mul_div_assoc] at hq_nn
    exact hq_nn
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [← hv0, Real.sqrt_zero, mul_zero]
    by_contra hc_not
    have hc_pos : 0 < c := lt_of_not_ge hc_not
    have hqr := hquad ((u + 1) / (2 * c))
    rw [← hv0, mul_zero, add_zero] at hqr
    have hsimp : (2 * ((u + 1) / (2 * c))) * c = u + 1 := by field_simp [hc_pos.ne']
    linarith
  · have hqr := hquad (c / v)
    have hsimp : u - (2 * (c / v)) * c + (c / v) ^ 2 * v = u - c ^ 2 / v := by
      field_simp [hv_pos.ne']; ring
    rw [hsimp] at hqr
    have hdiv : c ^ 2 / v ≤ u := by linarith
    have hmul : c ^ 2 ≤ u * v := (div_le_iff₀ hv_pos).mp hdiv
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc_nn).symm
      _ ≤ Real.sqrt (u * v) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt u * Real.sqrt v := Real.sqrt_mul hu_nn v

/-- **`B2DC2d` (`shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split` — zero open
    hypotheses, `§9BK.4`-compliant `W`-dependent `L²`-integrated collar bound):**
    1. `shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z` is open, Borel measurable, has
       `z`-independent bad-event `ymExpect4D` (`= ymExpect4D ... ((spanningCutSetGoodEvent4D F_sc
       ε₀ M R_cut)ᶜ.indicator 1)`), and whenever `R + 2 ≤ R_cut` is **100% exterior** to
       `ballLinkPred M R z`;
    2. Combining `B2DC2a-2` (`duhamelBridgePlaq`) + `W1_ind`
       (`ymExpect4D_indicator_mul_ballCondExpect_eq`) + `B2DC2c` (`768 * (R + 2)^3` collar IBP) +
       `duhamelActionExpect` Cauchy–Schwarz: for **any `W`-dependent** continuous nonnegative
       collar covariance majorant `η_col : (Link4D (cube4 M) → G_sc) → ℝ` (never requiring a
       pointwise-in-`W` uniform constant across smooth configurations `U_unif ∈ G_span`!),
       `|E_t[G_span.indicator ((Ψ_y - E_t[Ψ_y]) * (Y_p - E_t[Y_p]))]|` is bounded by
       `2 * √(E_t[(Ψ_y - E_t[Ψ_y])^2]) * (768 * (R + 2)^3 * √(E_t[G_span.indicator (η_col^2)])) +
        4 * B_Ψ * B_Y * E_t[G_spanᶜ.indicator 1]`! -/
theorem shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ε₀ : ℝ) {M : ℕ} [NeZero M] :
    (∀ (R_cut : ℕ) (z : Site4D (cube4 M)),
      IsOpen (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z) ∧
      MeasurableSet (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z) ∧
      ∀ (s : G_sc → ℝ) (β : ℝ),
        ymExpect4D G_sc s β (cube4 M)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
        ymExpect4D G_sc s β (cube4 M)
          ((spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)ᶜ.indicator fun _ ↦ (1 : ℝ))) ∧
    (∀ {R R_cut : ℕ}, R + 2 ≤ R_cut → ∀ (z : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) →
      (U₁ ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z ↔
        U₂ ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)) ∧
    (∀ {s_F s_T : G_sc → ℝ}, Continuous s_F → Continuous s_T →
      ∀ (β_sc β_G t : ℝ) {R : ℕ}, 1 ≤ R →
      ∀ (p : Plaquette4D (cube4 M))
        {Ψ Y : (Link4D (cube4 M) → G_sc) → ℝ},
      Continuous Ψ → Continuous Y →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R p.1 e → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂) →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) → Y U₁ = Y U₂) →
      ∀ {B_Ψ B_Y : ℝ}, 0 ≤ B_Ψ → 0 ≤ B_Y →
      (∀ U, |Ψ U| ≤ B_Ψ) → (∀ U, |Y U| ≤ B_Y) →
      ∀ {η_col : (Link4D (cube4 M) → G_sc) → ℝ},
      Continuous η_col → (∀ W, 0 ≤ η_col W) →
      (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1,
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R p.1,
          |duhamelActionCovPair (ballLinkHaar G_sc M R p.1)
              (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
                ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 (fun _ ↦ 1) u_in)
              (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
                ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 W u_in)
              (fun u_in ↦ Y (patchBallLinks M R p.1 u_in (fun _ ↦ 1)))
              (fun u_in ↦ 1 *
                (duhamelBridgePlaq s_F s_T β_sc β_G t
                  (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in W) q) -
                duhamelBridgePlaq s_F s_T β_sc β_G t
                  (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in (fun _ ↦ 1)) q))) τ| ≤
            η_col W) →
      |duhamelActionExpect (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1).indicator (fun U ↦
            (Ψ U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
              (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) *
            (Y U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
              (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Y t))) t| ≤
        2 * Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
            (fun U ↦ (Ψ U - duhamelActionExpect (linkHaar4D G_sc (cube4 M))
              (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) ^ 2) t) *
          (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 M))
              (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1).indicator
                (fun W ↦ (η_col W) ^ 2)) t)) +
        4 * B_Ψ * B_Y * duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1)ᶜ.indicator
              (fun _ ↦ (1 : ℝ))) t) := by
  have hshift_cont : ∀ z : Site4D (cube4 M),
      Continuous (Aperanton.Peristrophe.shiftConfig (G := G_sc) (-z)) := fun z ↦ by
    refine continuous_pi fun e ↦ ?_
    have hfun : (fun U : Link4D (cube4 M) → G_sc ↦
          Aperanton.Peristrophe.shiftConfig (G := G_sc) (-z) U e) =
        fun U ↦ U (e.1 - -z, e.2) := by
      funext U
      rcases e with ⟨x, μ⟩
      have h := Aperanton.Peristrophe.shiftConfig_apply (G := G_sc) (-z) U (x - -z) μ
      rwa [sub_add_cancel] at h
    rw [hfun]
    exact continuous_apply _
  have hpart1 : ∀ (R_cut : ℕ) (z : Site4D (cube4 M)),
      IsOpen (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z) ∧
      MeasurableSet (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z) ∧
      ∀ (s : G_sc → ℝ) (β : ℝ),
        ymExpect4D G_sc s β (cube4 M)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
        ymExpect4D G_sc s β (cube4 M)
          ((spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    intro R_cut z
    have hopen0 := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀
      (M := M) (R := R_cut)).1
    have hopen : IsOpen (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z) :=
      hopen0.preimage (hshift_cont z)
    refine ⟨hopen, hopen.measurableSet, fun s β ↦ ?_⟩
    have hsh := Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G_sc) (N := cube4 M) s β (-z)
      ((spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)ᶜ.indicator fun _ ↦ (1 : ℝ))
    have hpt : ((spanningCutSetGoodEvent4D F_sc ε₀ M R_cut)ᶜ.indicator fun _ ↦ (1 : ℝ)) ∘
          Aperanton.Peristrophe.shiftConfig (-z) =
        (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦ (1 : ℝ) := by
      funext U
      by_cases hU : U ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z
      · have hU' : Aperanton.Peristrophe.shiftConfig (-z) U ∈
            spanningCutSetGoodEvent4D F_sc ε₀ M R_cut := hU
        simp [hU, hU']
      · have hU' : Aperanton.Peristrophe.shiftConfig (-z) U ∉
            spanningCutSetGoodEvent4D F_sc ε₀ M R_cut := hU
        simp [hU, hU']
    change ymExpect4D G_sc s β (cube4 M)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z)ᶜ.indicator fun _ ↦ (1 : ℝ)) = _
    rw [← hpt]
    exact hsh
  have hpart2 : ∀ {R R_cut : ℕ}, R + 2 ≤ R_cut → ∀ (z : Site4D (cube4 M))
      (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R z e → U₁ e = U₂ e) →
      (U₁ ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z ↔
        U₂ ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z) := by
    intro R R_cut hR z U₁ U₂ hU
    have hrough_eq : ∀ x : Site4D (cube4 M), R_cut ≤ torusInfDist M 0 x →
        (isRoughSite4D F_sc ε₀ (Aperanton.Peristrophe.shiftConfig (-z) U₁) x ↔
          isRoughSite4D F_sc ε₀ (Aperanton.Peristrophe.shiftConfig (-z) U₂) x) := by
      intro x hx
      have hdist_xz : R_cut ≤ torusInfDist M z (x + z) := by
        have htr := torusInfDist_add_right M 0 x z
        rw [zero_add] at htr
        rwa [← htr] at hx
      have hhol_eq : ∀ pl : PlaqPlane4D,
          plaquetteHolonomy4D (Aperanton.Peristrophe.shiftConfig (-z) U₁) (x, pl) =
            plaquetteHolonomy4D (Aperanton.Peristrophe.shiftConfig (-z) U₂) (x, pl) := by
        intro pl
        have h1 := Aperanton.Peristrophe.plaquetteHolonomy4D_shiftConfig (-z) U₁ (x + z) pl
        have h2 := Aperanton.Peristrophe.plaquetteHolonomy4D_shiftConfig (-z) U₂ (x + z) pl
        rw [add_neg_cancel_right] at h1 h2
        rw [h1, h2]
        have he0 : ¬ ballLinkPred M R z (x + z, pl.1.1) := by
          unfold ballLinkPred; dsimp only; omega
        have he3 : ¬ ballLinkPred M R z (x + z, pl.1.2) := by
          unfold ballLinkPred; dsimp only; omega
        have he1 : ¬ ballLinkPred M R z (shiftSite4D (x + z) pl.1.1, pl.1.2) := by
          unfold ballLinkPred; dsimp only
          have hs := torusInfDist_shiftSite4D_le_one (x + z) pl.1.1
          rw [torusInfDist_symm] at hs
          have htr := torusInfDist_triangle z (shiftSite4D (x + z) pl.1.1) (x + z)
          omega
        have he2 : ¬ ballLinkPred M R z (shiftSite4D (x + z) pl.1.2, pl.1.1) := by
          unfold ballLinkPred; dsimp only
          have hs := torusInfDist_shiftSite4D_le_one (x + z) pl.1.2
          rw [torusInfDist_symm] at hs
          have htr := torusInfDist_triangle z (shiftSite4D (x + z) pl.1.2) (x + z)
          omega
        unfold plaquetteHolonomy4D
        dsimp only
        rw [hU _ he0, hU _ he1, hU _ he2, hU _ he3]
      unfold isRoughSite4D
      simp_rw [hhol_eq]
    unfold shiftedSpanningCutSetGoodEvent4D spanningCutSetGoodEvent4D IsSpanningRoughPath4D
    simp only [Set.mem_ofPred_eq]
    refine not_congr (exists_congr fun γ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall₂_congr fun x _ ↦ ?_)
    exact ⟨fun ⟨hr1, hlo, hhi⟩ ↦ ⟨(hrough_eq x hlo).mp hr1, hlo, hhi⟩,
      fun ⟨hr2, hlo, hhi⟩ ↦ ⟨(hrough_eq x hlo).mpr hr2, hlo, hhi⟩⟩
  refine ⟨hpart1, hpart2, ?_⟩
  intro s_F s_T hsF hsT β_sc β_G t R hR1 p Ψ Y hΨ_c hY_c hΨ_ext hY_loc
    B_Ψ B_Y hBΨ_nn hBY_nn hΨ_b hY_b η_col hη_c hη_nn hcol_b
  let s_t := duhamelBridgePlaq s_F s_T β_sc β_G t
  have hduh_w := duhamelActionExpect_wilson_eq_ymExpect4D_duhamelBridgePlaq
    hsF hsT β_sc β_G t (M := M)
  have hs_t_c : Continuous s_t := hduh_w.1
  let G_sp := shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1
  have hG_meas : MeasurableSet G_sp := (hpart1 (R + 2) p.1).2.1
  have hG_ext := hpart2 (le_rfl : R + 2 ≤ R + 2) p.1
  simp_rw [hduh_w.2.2]
  set mΨ := ymExpect4D G_sc s_t 1 (cube4 M) Ψ
  set mY := ymExpect4D G_sc s_t 1 (cube4 M) Y
  have hZ_pos := wilsonPartition4D_pos G_sc hs_t_c 1 (cube4 M)
  have hB_wt := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_t_c 1
  obtain ⟨W_w, _, hWw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_wt.abs.continuousOn
  obtain ⟨W_η, _, hWη⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hη_c.continuousOn
  have hint_wt : ∀ (h : (Link4D (cube4 M) → G_sc) → ℝ),
      AEStronglyMeasurable h (linkHaar4D G_sc (cube4 M)) →
      ∀ {Bh : ℝ}, (∀ W, |h W| ≤ Bh) →
      Integrable (fun W ↦ wilsonBoltzmann4D s_t 1 W * h W) (linkHaar4D G_sc (cube4 M)) := by
    intro h hh_m Bh hh_b
    refine (integrable_const (|wilsonBoltzmann4D s_t 1 W_w| * max 0 Bh)).mono'
      (hB_wt.aestronglyMeasurable.mul hh_m) (Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hWw (Set.mem_univ W))
      ((hh_b W).trans (le_max_right 0 Bh)) (abs_nonneg _) (abs_nonneg _)
  have hind_prod : (G_sp.indicator fun U ↦ (Ψ U - mΨ) * (Y U - mY)) =
      fun U ↦ G_sp.indicator (fun V ↦ Ψ V - mΨ) U * (Y U - mY) := by
    funext U
    by_cases hU : U ∈ G_sp <;> simp [hU]
  have hΨm_c : Continuous (fun V : Link4D (cube4 M) → G_sc ↦ Ψ V - mΨ) :=
    hΨ_c.sub continuous_const
  have hYm_c : Continuous (fun U : Link4D (cube4 M) → G_sc ↦ Y U - mY) :=
    hY_c.sub continuous_const
  have htower := ymExpect4D_indicator_mul_ballCondExpect_eq G_sc hs_t_c 1 (r := R) p.1
    hG_meas hG_ext hΨm_c hYm_c
    (fun U₁ U₂ hU ↦ congrArg (· - mΨ) (hΨ_ext U₁ U₂ hU))
  rw [hind_prod, htower]
  let κ_Y : (Link4D (cube4 M) → G_sc) → ℝ := ballCondExpect G_sc s_t 1 M R p.1 Y
  have hκ_cont : Continuous κ_Y := (continuous_ballCondExpect G_sc hs_t_c 1 M R p.1 hY_c).2
  have hκ_sub : ∀ W, ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W = κ_Y W - mY := by
    intro W
    have hsub := Aperanton.NestedBallConditionalTowerLaw4D.ballCondExpect_sub G_sc hs_t_c 1
      (r := R) p.1 (Φ₁ := Y) (Φ₂ := fun _ ↦ mY) hY_c continuous_const W
    rw [hsub]
    have hZ_b := (ballCondPartition_pos G_sc hs_t_c 1 M R p.1 W).ne'
    have hconst : ballCondExpect G_sc s_t 1 M R p.1 (fun _ ↦ mY) W = mY := by
      unfold ballCondExpect ballCondPartition
      rw [integral_mul_const]
      exact mul_div_cancel_left₀ mY hZ_b
    rw [hconst]
  have hmY_eq_κ : mY = ymExpect4D G_sc s_t 1 (cube4 M) κ_Y :=
    (Aperanton.NestedBallConditionalTowerLaw4D.ymExpect4D_ballCondExpect_eq G_sc hs_t_c 1 (r := R)
      p.1 hY_c).symm
  let κ₀ : ℝ := κ_Y (fun _ ↦ 1)
  have hκ_b : ∀ W, |κ_Y W| ≤ B_Y :=
    fun W ↦ abs_ballCondExpect_le G_sc hs_t_c 1 M R p.1 hY_c hY_b W
  have hΔ_all_b : ∀ W, |κ_Y W - κ₀| ≤ 2 * B_Y := fun W ↦ by
    calc |κ_Y W - κ₀| ≤ |κ_Y W| + |κ₀| := abs_sub _ _
      _ ≤ B_Y + B_Y := add_le_add (hκ_b W) (hκ_b (fun _ ↦ 1))
      _ = 2 * B_Y := by ring
  let K_R : ℝ := 768 * ((R + 2 : ℕ) : ℝ) ^ 3
  have hKR_nn : 0 ≤ K_R := by dsimp only [K_R]; positivity
  have hΔ_good_b : ∀ W ∈ G_sp, |κ_Y W - κ₀| ≤ K_R * η_col W := fun W hW ↦
    (ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le
      hs_t_c 1 hR1 p.1 hY_c hY_loc (fun _ ↦ 1) W).2 (hη_nn W) (hcol_b W hW)
  let g_ind : (Link4D (cube4 M) → G_sc) → ℝ := G_sp.indicator η_col
  have hg_m : AEStronglyMeasurable g_ind (linkHaar4D G_sc (cube4 M)) :=
    hη_c.aestronglyMeasurable.indicator hG_meas
  have hg_nn : ∀ W, 0 ≤ g_ind W := fun W ↦ Set.indicator_nonneg (fun W' _ ↦ hη_nn W') W
  have hw_pos : ∀ U : Link4D (cube4 M) → G_sc, 0 < wilsonBoltzmann4D s_t 1 U := fun U ↦ by
    unfold wilsonBoltzmann4D; exact Real.exp_pos _
  have hg_b : ∀ W, g_ind W ≤ η_col W_η := fun W ↦ by
    dsimp only [g_ind]
    by_cases hW : W ∈ G_sp
    · rw [Set.indicator_of_mem hW]; exact hWη (Set.mem_univ W)
    · rw [Set.indicator_of_notMem hW]; exact hη_nn W_η
  have hg_sq : (fun W ↦ (g_ind W) ^ 2) = G_sp.indicator (fun W ↦ (η_col W) ^ 2) := by
    funext W; by_cases hW : W ∈ G_sp <;> simp [g_ind, hW]
  have hmΨ_b : |mΨ| ≤ B_Ψ := by
    dsimp only [mΨ]
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    have hi1 := hint_wt Ψ hΨ_c.aestronglyMeasurable hΨ_b
    have hi2 := hint_wt (fun _ ↦ B_Ψ) aestronglyMeasurable_const
      (Bh := B_Ψ) (fun _ ↦ by rw [abs_of_nonneg hBΨ_nn])
    calc |∫ W, wilsonBoltzmann4D s_t 1 W * Ψ W ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ W, wilsonBoltzmann4D s_t 1 W * B_Ψ ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun W ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
              exact mul_le_mul_of_nonneg_left (hΨ_b W) (hw_pos W).le)
      _ = B_Ψ * wilsonPartition4D G_sc s_t 1 (cube4 M) := by
          rw [integral_mul_const, mul_comm]; rfl
  have hΨ_2 : ∀ W, |Ψ W - mΨ| ≤ 2 * B_Ψ := fun W ↦ by
    calc |Ψ W - mΨ| ≤ |Ψ W| + |mΨ| := abs_sub _ _
      _ ≤ B_Ψ + B_Ψ := add_le_add (hΨ_b W) hmΨ_b
      _ = 2 * B_Ψ := by ring
  have hexp_one : ymExpect4D G_sc s_t 1 (cube4 M) (fun _ ↦ (1 : ℝ) ^ 2) = 1 := by
    unfold ymExpect4D wilsonPartition4D
    simp only [one_pow, mul_one]
    exact div_self hZ_pos.ne'
  set S_Ψ := Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Ψ U - mΨ) ^ 2))
  set S_η := Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 M)
    (G_sp.indicator fun W ↦ (η_col W) ^ 2))
  let tailProb : ℝ := ymExpect4D G_sc s_t 1 (cube4 M) (G_spᶜ.indicator fun _ ↦ (1 : ℝ))
  have htail_nn : 0 ≤ tailProb :=
    div_nonneg (integral_nonneg fun W ↦
      mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)) hZ_pos.le
  -- Cauchy–Schwarz #1: `E_t[g_ind] ≤ S_η`
  have hcs_g : ymExpect4D G_sc s_t 1 (cube4 M) g_ind ≤ S_η := by
    have hcs := ymExpect4D_mul_le_sqrt_sq_of_nonneg_bdd hs_t_c 1
      aestronglyMeasurable_const hg_m
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hg_nn hg_b
    simpa only [one_mul, hexp_one, Real.sqrt_one, hg_sq] using hcs
  -- Cauchy–Schwarz #2: `E_t[|Ψ - mΨ| * g_ind] ≤ S_Ψ * S_η`
  have hcs_Ψg : ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ| * g_ind W) ≤
      S_Ψ * S_η := by
    have hcs := ymExpect4D_mul_le_sqrt_sq_of_nonneg_bdd hs_t_c 1
      hΨm_c.abs.aestronglyMeasurable hg_m
      (fun _ ↦ abs_nonneg _) hΨ_2 hg_nn hg_b
    simpa only [sq_abs, hg_sq] using hcs
  -- Cauchy–Schwarz #3: `E_t[|Ψ - mΨ|] ≤ S_Ψ` and `S_Ψ ≤ 2 * B_Ψ`
  have hcs_Ψ1 : ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ|) ≤ S_Ψ := by
    have hcs := ymExpect4D_mul_le_sqrt_sq_of_nonneg_bdd hs_t_c 1
      hΨm_c.abs.aestronglyMeasurable aestronglyMeasurable_const
      (fun _ ↦ abs_nonneg _) hΨ_2 (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simpa only [mul_one, sq_abs, hexp_one, Real.sqrt_one] using hcs
  have hSΨ_le : S_Ψ ≤ 2 * B_Ψ := by
    have hsq_le : ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Ψ U - mΨ) ^ 2) ≤
        (2 * B_Ψ) ^ 2 := by
      unfold ymExpect4D
      rw [div_le_iff₀ hZ_pos]
      have hi1 := hint_wt (fun U ↦ (Ψ U - mΨ) ^ 2)
        (hΨm_c.pow 2).aestronglyMeasurable (Bh := (2 * B_Ψ) ^ 2) fun W ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_2 W) 2
      have hi2 := hint_wt (fun _ ↦ (2 * B_Ψ) ^ 2) aestronglyMeasurable_const
        (Bh := (2 * B_Ψ) ^ 2) fun _ ↦ by rw [abs_of_nonneg (sq_nonneg _)]
      calc ∫ W, wilsonBoltzmann4D s_t 1 W * (Ψ W - mΨ) ^ 2 ∂(linkHaar4D G_sc (cube4 M))
          ≤ ∫ W, wilsonBoltzmann4D s_t 1 W * (2 * B_Ψ) ^ 2 ∂(linkHaar4D G_sc (cube4 M)) :=
            integral_mono hi1 hi2 fun W ↦ by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_2 W) 2
        _ = (2 * B_Ψ) ^ 2 * wilsonPartition4D G_sc s_t 1 (cube4 M) := by
            rw [integral_mul_const, mul_comm]; rfl
    calc S_Ψ ≤ Real.sqrt ((2 * B_Ψ) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 2 * B_Ψ := Real.sqrt_sq (by positivity)
  -- Bound `|mY - κ₀| ≤ K_R * S_η + 2 * B_Y * tailProb`
  have hmY_shift : |mY - κ₀| ≤ K_R * S_η + 2 * B_Y * tailProb := by
    have hκ0_c : Continuous (fun W : Link4D (cube4 M) → G_sc ↦ κ_Y W - κ₀) :=
      hκ_cont.sub continuous_const
    have hmean_sub : mY - κ₀ = ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ κ_Y W - κ₀) := by
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_t_c 1 (cube4 M)
          (F := κ_Y) (F' := fun _ ↦ κ₀) hκ_cont continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_t_c 1 (cube4 M) κ₀,
        ← hmY_eq_κ]
    rw [hmean_sub]
    have hi_sub := hint_wt (fun W ↦ κ_Y W - κ₀) hκ0_c.aestronglyMeasurable hΔ_all_b
    have hi_g := hint_wt g_ind hg_m (Bh := η_col W_η) fun W ↦ by
      rw [abs_of_nonneg (hg_nn W)]; exact hg_b W
    have hi_c := hint_wt (G_spᶜ.indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator hG_meas.compl) (Bh := 1) fun W ↦ by
        rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) W)]
        by_cases hW : W ∈ G_spᶜ <;> simp [hW]
    have hpt_κ : ∀ W, |κ_Y W - κ₀| ≤
        K_R * g_ind W + (2 * B_Y) * G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) W := fun W ↦ by
      by_cases hW : W ∈ G_sp
      · have hnc : W ∉ G_spᶜ := fun hc ↦ hc hW
        simp only [g_ind, Set.indicator_of_mem hW, Set.indicator_of_notMem hnc, mul_zero, add_zero]
        exact hΔ_good_b W hW
      · have hc : W ∈ G_spᶜ := hW
        simp only [g_ind, Set.indicator_of_notMem hW, Set.indicator_of_mem hc, mul_zero, zero_add,
          mul_one]
        exact hΔ_all_b W
    have hexp_le : |ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ κ_Y W - κ₀)| ≤
        K_R * ymExpect4D G_sc s_t 1 (cube4 M) g_ind + 2 * B_Y * tailProb := by
      dsimp only [tailProb]
      unfold ymExpect4D
      dsimp only
      rw [abs_div, abs_of_pos hZ_pos]
      have hi_sum1 : Integrable (fun W ↦ K_R * (wilsonBoltzmann4D s_t 1 W * g_ind W) +
          (2 * B_Y) * (wilsonBoltzmann4D s_t 1 W * G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) W))
          (linkHaar4D G_sc (cube4 M)) :=
        (hi_g.const_mul K_R).add (hi_c.const_mul (2 * B_Y))
      have hnum := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        (integral_mono hi_sub.norm hi_sum1 fun W ↦ by
          change ‖wilsonBoltzmann4D s_t 1 W * (κ_Y W - κ₀)‖ ≤
            K_R * (wilsonBoltzmann4D s_t 1 W * g_ind W) +
              (2 * B_Y) * (wilsonBoltzmann4D s_t 1 W *
                G_spᶜ.indicator (fun _ ↦ (1 : ℝ)) W)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
          have hm := mul_le_mul_of_nonneg_left (hpt_κ W) (hw_pos W).le
          linarith)
      have hdiv := div_le_div_of_nonneg_right hnum hZ_pos.le
      rw [integral_add (hi_g.const_mul K_R) (hi_c.const_mul (2 * B_Y)),
        integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc] at hdiv
      exact hdiv
    exact hexp_le.trans (add_le_add (mul_le_mul_of_nonneg_left hcs_g hKR_nn) le_rfl)
  -- Pointwise majorant on `G_sp.indicator (Ψ - mΨ) * (κ_Y - mY)`
  have hpt_major : ∀ W : Link4D (cube4 M) → G_sc,
      |G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
          ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W| ≤
        K_R * (|Ψ W - mΨ| * g_ind W) + |mY - κ₀| * |Ψ W - mΨ| := by
    intro W
    rw [hκ_sub W]
    by_cases hW : W ∈ G_sp
    · simp only [g_ind, Set.indicator_of_mem hW, abs_mul]
      have hsplit_κ : |κ_Y W - mY| ≤ K_R * η_col W + |mY - κ₀| := by
        have heq : κ_Y W - mY = (κ_Y W - κ₀) - (mY - κ₀) := by ring
        rw [heq]
        exact (abs_sub _ _).trans (add_le_add (hΔ_good_b W hW) le_rfl)
      calc |Ψ W - mΨ| * |κ_Y W - mY|
          ≤ |Ψ W - mΨ| * (K_R * η_col W + |mY - κ₀|) :=
            mul_le_mul_of_nonneg_left hsplit_κ (abs_nonneg _)
        _ = K_R * (|Ψ W - mΨ| * η_col W) + |mY - κ₀| * |Ψ W - mΨ| := by ring
    · simp only [g_ind, Set.indicator_of_notMem hW, zero_mul, abs_zero]
      positivity
  have hi_lhs : Integrable (fun W ↦ wilsonBoltzmann4D s_t 1 W *
        (G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
          ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W))
      (linkHaar4D G_sc (cube4 M)) :=
    hint_wt _ ((hΨm_c.aestronglyMeasurable.indicator hG_meas).mul
      (continuous_ballCondExpect G_sc hs_t_c 1 M R p.1 hYm_c).2.aestronglyMeasurable)
      (Bh := (2 * B_Ψ) * (2 * B_Y)) fun W ↦ by
        rw [hκ_sub W, abs_mul]
        have h1 : |G_sp.indicator (fun V ↦ Ψ V - mΨ) W| ≤ 2 * B_Ψ := by
          by_cases hW : W ∈ G_sp
          · rw [Set.indicator_of_mem hW]; exact hΨ_2 W
          · rw [Set.indicator_of_notMem hW, abs_zero]; positivity
        have h2 : |κ_Y W - mY| ≤ 2 * B_Y := by
          have hmY_b : |mY| ≤ B_Y := by
            rw [hmY_eq_κ]
            unfold ymExpect4D
            rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
            have hi_k1 := hint_wt κ_Y hκ_cont.aestronglyMeasurable hκ_b
            have hi_k2 := hint_wt (fun _ ↦ B_Y) aestronglyMeasurable_const (Bh := B_Y)
              fun _ ↦ by rw [abs_of_nonneg hBY_nn]
            calc |∫ U, wilsonBoltzmann4D s_t 1 U * κ_Y U ∂(linkHaar4D G_sc (cube4 M))|
                ≤ ∫ U, wilsonBoltzmann4D s_t 1 U * B_Y ∂(linkHaar4D G_sc (cube4 M)) :=
                  ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
                    (integral_mono hi_k1.norm hi_k2 fun U ↦ by
                      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]
                      exact mul_le_mul_of_nonneg_left (hκ_b U) (hw_pos U).le)
              _ = B_Y * wilsonPartition4D G_sc s_t 1 (cube4 M) := by
                  rw [integral_mul_const, mul_comm]; rfl
          calc |κ_Y W - mY| ≤ |κ_Y W| + |mY| := abs_sub _ _
            _ ≤ B_Y + B_Y := add_le_add (hκ_b W) hmY_b
            _ = 2 * B_Y := by ring
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hi_Ψg := hint_wt (fun W ↦ |Ψ W - mΨ| * g_ind W)
    (hΨm_c.abs.aestronglyMeasurable.mul hg_m)
    (Bh := (2 * B_Ψ) * η_col W_η) fun W ↦ by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn W))]
      exact mul_le_mul (hΨ_2 W) (hg_b W) (hg_nn W) (by positivity)
  have hi_Ψ1 := hint_wt (fun W ↦ |Ψ W - mΨ|)
    hΨm_c.abs.aestronglyMeasurable (Bh := 2 * B_Ψ) fun W ↦ by
      rw [abs_abs]; exact hΨ_2 W
  have hexp_lhs : |ymExpect4D G_sc s_t 1 (cube4 M)
        (fun W ↦ G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
          ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W)| ≤
      K_R * ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ| * g_ind W) +
        |mY - κ₀| * ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ|) := by
    unfold ymExpect4D
    dsimp only
    rw [abs_div, abs_of_pos hZ_pos]
    have hi_sum2 : Integrable
        (fun W ↦ K_R * (wilsonBoltzmann4D s_t 1 W * (|Ψ W - mΨ| * g_ind W)) +
          |mY - κ₀| * (wilsonBoltzmann4D s_t 1 W * |Ψ W - mΨ|))
        (linkHaar4D G_sc (cube4 M)) :=
      (hi_Ψg.const_mul K_R).add (hi_Ψ1.const_mul |mY - κ₀|)
    have hnum := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (integral_mono hi_lhs.norm hi_sum2 fun W ↦ by
        change ‖wilsonBoltzmann4D s_t 1 W * _‖ ≤
          K_R * (wilsonBoltzmann4D s_t 1 W * (|Ψ W - mΨ| * g_ind W)) +
            |mY - κ₀| * (wilsonBoltzmann4D s_t 1 W * |Ψ W - mΨ|)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos W)]
        have hm := mul_le_mul_of_nonneg_left (hpt_major W) (hw_pos W).le
        linarith)
    have hdiv := div_le_div_of_nonneg_right hnum hZ_pos.le
    rw [integral_add (hi_Ψg.const_mul K_R) (hi_Ψ1.const_mul |mY - κ₀|),
      integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc] at hdiv
    exact hdiv
  have hSΨ_nn : 0 ≤ S_Ψ := Real.sqrt_nonneg _
  have hSη_nn : 0 ≤ S_η := Real.sqrt_nonneg _
  have hΨ1_nn : 0 ≤ ymExpect4D G_sc s_t 1 (cube4 M) (fun W ↦ |Ψ W - mΨ|) :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hZ_pos.le
  calc |ymExpect4D G_sc s_t 1 (cube4 M)
          (fun W ↦ G_sp.indicator (fun V ↦ Ψ V - mΨ) W *
            ballCondExpect G_sc s_t 1 M R p.1 (fun U ↦ Y U - mY) W)|
      ≤ K_R * (S_Ψ * S_η) + (K_R * S_η + 2 * B_Y * tailProb) * S_Ψ :=
        hexp_lhs.trans (add_le_add (mul_le_mul_of_nonneg_left hcs_Ψg hKR_nn)
          (mul_le_mul hmY_shift hcs_Ψ1 hΨ1_nn (by positivity)))
    _ = 2 * S_Ψ * (K_R * S_η) + (2 * B_Y * tailProb) * S_Ψ := by ring
    _ ≤ 2 * S_Ψ * (K_R * S_η) + (2 * B_Y * tailProb) * (2 * B_Ψ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hSΨ_le (by positivity))
    _ = 2 * S_Ψ * (K_R * S_η) + 4 * B_Ψ * B_Y * tailProb := by ring

/-- Whenever `R + 2 ≤ plaqMinSiteDist M x_y p`, any product `∏ i, φ (x_y i) U` of site-local
    `plaqCubeCellField` observables is **100% exterior** to `ballLinkPred M R p.1`. -/
lemma prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
    {G_sc : Type} [Group G_sc] {s : G_sc → ℝ} (Z_G m_val : ℝ)
    {M R n : ℕ} [NeZero M] {x_y : Fin n → Site4D (cube4 M)}
    {p : Plaquette4D (cube4 M)} (hdist : R + 2 ≤ plaqMinSiteDist M x_y p)
    (U₁ U₂ : Link4D (cube4 M) → G_sc)
    (hU : ∀ e : Link4D (cube4 M), ¬ ballLinkPred M R p.1 e → U₁ e = U₂ e) :
    (∏ i : Fin n, aff Z_G m_val (plaqCubeCellField s) (x_y i) U₁) =
      ∏ i : Fin n, aff Z_G m_val (plaqCubeCellField s) (x_y i) U₂ := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    unfold aff
    congr 2
    refine plaqCubeCellField_congr_ballLinkPred s (le_rfl : 1 ≤ 1) (x_y i) fun e he_in ↦ ?_
    have hi_ge : R + 2 ≤ torusInfDist M (x_y i) p.1 := by
      unfold plaqMinSiteDist at hdist
      simp only [hn_pos, ↓reduceDIte] at hdist
      exact hdist.trans
        (Finset.inf'_le (fun j : Fin n ↦ torusInfDist M (x_y j) p.1) (Finset.mem_univ i))
    rw [torusInfDist_symm] at hi_ge
    have hnot_ball : ¬ ballLinkPred M R p.1 e := by
      unfold ballLinkPred at he_in ⊢
      rw [torusInfDist_symm] at he_in
      have htr := torusInfDist_triangle p.1 e.1 (x_y i)
      omega
    exact hU e hnot_ball

/-!
## Section 3 (`B2DC3`): Collar-Duhamel Layer-3A Hypothesis & All-20-Family Welds into `J2` / `CC4a`
-/

/-- **Collar-Duhamel Layer-3A Hypothesis (`CollarDuhamelLayer3AHyp`, `§9BK.4`-compliant
    `W`-integrated collar form):**
    Reduces `MinimalLayer3AGoodEventHyp` on arbitrary `(F_sc, L, π_G)` to:
    1. Gated Bridge-I collar (`(∃ z : π_G.ker, z ≠ 1) →`, vacuous on all `10` simply-connected
       families);
    2. **Single-plaquette** quartic Casimir defect variance `plaqQuarticDefectVar → 0` at
       `originPlaq4D N_m = (0, (0, 1))`;
    3. **`(2 * R + 1)`-ball interior collar Duhamel `L²`-integrated covariance decay (`R = d / 2`
       for `4 ≤ d = plaqMinSiteDist`) on `shiftedSpanningCutSetGoodEvent4D`:** a **`W`-dependent**
       continuous nonnegative collar majorant `η_col` bounding each of the `≤ 768 * (R + 2)^3`
       collar plaquettes across `τ ∈ [0, 1]` with `E_t[G_span.indicator (η_col^2)] ≤
       (ε_col m / (d + 1)^9)^2` (never asking pointwise uniformity over `U_unif ∈ G_span`!), plus
       `O(1)` `L²` fluctuation bound `M_L2^2`, near-insertion `d < 4` covariance `ε_near m → 0`,
       interpolated `G_spanᶜ` tail `ε_tail m / (d + 1)^6`, and `O(1)` `L²` hybrid spectator bound
       `M_spec^2`. -/
def CollarDuhamelLayer3AHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (_hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) : Prop :=
  ∃ ε₀ : ℝ,
    ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      Tendsto (fun m : ℕ ↦
        plaqQuarticDefectVar F_sc L π_G
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m)) atTop (𝓝 0) ∧
      (∃ (ε_col1 ε_near1 ε_tail1 : ℕ → ℝ) (M_L2_1 : ℝ),
        (∀ m : ℕ, 0 ≤ ε_col1 m) ∧ (∀ m : ℕ, 0 ≤ ε_near1 m) ∧ (∀ m : ℕ, 0 ≤ ε_tail1 m) ∧
        Tendsto ε_col1 atTop (𝓝 0) ∧ Tendsto ε_near1 atTop (𝓝 0) ∧ Tendsto ε_tail1 atTop (𝓝 0) ∧
        0 ≤ M_L2_1 ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
              (wilsonAction4D
                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m))
              (fun U ↦
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                    plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun V ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                      plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 V) t) ^ 2) t ≤
              M_L2_1 ^ 2) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
            4 ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p →
            ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
              Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
              (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                  (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2 + 2) p.1,
                ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                  (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2) p.1,
                  |duhamelActionCovPair
                    (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                      (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                        (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2)
                      p.1)
                    (fun u_in ↦
                      ballBulkAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2)
                        p.1 u_in +
                      ballCollarAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2)
                        p.1 (fun _ ↦ 1) u_in)
                    (fun u_in ↦
                      ballBulkAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2)
                        p.1 u_in +
                      ballCollarAction
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t)
                        1 (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2)
                        p.1 W u_in)
                    (fun u_in ↦
                      @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D
                          (patchBallLinks (twoLoopTorusSide M₁ K m)
                            (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                                2)
                            p.1 u_in (fun _ ↦ 1)) p))
                    (fun u_in ↦ 1 *
                      (duhamelBridgePlaq F_sc.wilsonPlaq
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (twoLoopBetaSchedule G L β_cross δβ m) t
                        (plaquetteHolonomy4D
                          (patchBallLinks (twoLoopTorusSide M₁ K m)
                            (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                                2)
                            p.1 u_in W) q) -
                      duhamelBridgePlaq F_sc.wilsonPlaq
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (twoLoopBetaSchedule G L β_cross δβ m) t
                        (plaquetteHolonomy4D
                          (patchBallLinks (twoLoopTorusSide M₁ K m)
                            (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p /
                                2)
                            p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
              duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2 + 2)
                    p.1).indicator (fun W ↦ (η_col W) ^ 2)) t ≤
                (ε_col1 m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p + 1 : ℕ) :
                    ℝ) ^ 9) ^ 2) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
            plaqMinSiteDist (twoLoopTorusSide M₁ K m)
              (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p < 4 →
            |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
              (wilsonAction4D
                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m))
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2 + 2)
                  p.1).indicator (fun U ↦
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                    plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun V ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m *
                      plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 V) t) *
                (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                    (plaquetteHolonomy4D U p) -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                      hπG_ker_fin.fintype L.carrier.wilsonPlaq
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D V p)) t))) t| ≤ ε_near1 m) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
            4 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| *
              bridgeIIPlaqSupBound d_sc L.repDim (@Fintype.card π_G.ker hπG_ker_fin.fintype)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (superAlphaSchedule
                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                  (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) *
              duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2 + 2)
                    p.1)ᶜ.indicator (fun _ ↦ 1)) t ≤
              ε_tail1 m /
                ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                  (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p + 1 : ℕ) :
                  ℝ) ^ 6)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (ε_col ε_near ε_tail : ℕ → ℝ) (M_L2 M_spec : ℝ),
          (∀ m : ℕ, 0 ≤ ε_col m) ∧ (∀ m : ℕ, 0 ≤ ε_near m) ∧ (∀ m : ℕ, 0 ≤ ε_tail m) ∧
          Tendsto ε_col atTop (𝓝 0) ∧ Tendsto ε_near atTop (𝓝 0) ∧ Tendsto ε_tail atTop (𝓝 0) ∧
          0 ≤ M_L2 ∧ 0 ≤ M_spec ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) ^ 2) t ≤
                M_L2 ^ 2) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              4 ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p →
              ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 + 2) p.1,
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1,
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 W u_in)
                      (fun u_in ↦
                        @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m)
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) p))
                      (fun u_in ↦ 1 *
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in W) q) -
                        duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
                duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                  (wilsonAction4D F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                  (wilsonAction4D
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m))
                  ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                      (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                        (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 + 2)
                      p.1).indicator (fun W ↦ (η_col W) ^ 2)) t ≤
                  (ε_col m /
                    ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 9) ^ 2) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < 4 →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 + 2)
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤ ε_near m) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              4 * (2 * |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m|) ^ n *
                bridgeIIPlaqSupBound d_sc L.repDim (@Fintype.card π_G.ker hπG_ker_fin.fintype)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) *
                duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                  (wilsonAction4D F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                  (wilsonAction4D
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m))
                  ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                      (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                        (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 + 2)
                      p.1)ᶜ.indicator (fun _ ↦ 1)) t ≤
                ε_tail m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6) ∧
            (∀ j : Fin n,
              ymExpect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ (∏ i ∈ Finset.univ.erase j,
                  (if i.1 < j.1 then
                    aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U
                   else
                    faithfulRescaledCubeField F_sc
                      (killingAmplitudeRatio F_sc L *
                        canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)) ^ 2) ≤
                M_spec ^ 2)

private lemma collar_cube_div_pow9_le_div_pow6 {d : ℕ} (hd4 : 4 ≤ d) {η : ℝ} (hη : 0 ≤ η) :
    768 * ((d / 2 + 2 : ℕ) : ℝ) ^ 3 * (η / ((d + 1 : ℕ) : ℝ) ^ 9) ≤
      (768 * η) / ((d + 1 : ℕ) : ℝ) ^ 6 := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hle_nat : d / 2 + 2 ≤ d + 1 := by omega
  have hle_real : ((d / 2 + 2 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
  have hcube_le : ((d / 2 + 2 : ℕ) : ℝ) ^ 3 ≤ ((d + 1 : ℕ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hle_real 3
  calc 768 * ((d / 2 + 2 : ℕ) : ℝ) ^ 3 * (η / ((d + 1 : ℕ) : ℝ) ^ 9)
      ≤ 768 * ((d + 1 : ℕ) : ℝ) ^ 3 * (η / ((d + 1 : ℕ) : ℝ) ^ 9) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcube_le (by norm_num))
          (div_nonneg hη (by positivity))
    _ = ((d + 1 : ℕ) : ℝ) ^ 3 * (768 * η) /
          (((d + 1 : ℕ) : ℝ) ^ 3 * ((d + 1 : ℕ) : ℝ) ^ 6) := by
        ring
    _ = (768 * η) / ((d + 1 : ℕ) : ℝ) ^ 6 :=
        mul_div_mul_left (768 * η) (((d + 1 : ℕ) : ℝ) ^ 6) (pow_ne_zero 3 hd1_pos.ne')

private lemma near_le_div_pow6 {d : ℕ} (hd_lt : d < 4) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ (4096 * ε) / ((d + 1 : ℕ) : ℝ) ^ 6 := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hd_le4 : ((d + 1 : ℕ) : ℝ) ≤ 4 := by
    have hnat : d + 1 ≤ 4 := by omega
    exact_mod_cast hnat
  have hpow_le : ((d + 1 : ℕ) : ℝ) ^ 6 ≤ 4096 := by
    calc ((d + 1 : ℕ) : ℝ) ^ 6 ≤ (4 : ℝ) ^ 6 := pow_le_pow_left₀ hd1_pos.le hd_le4 6
      _ = 4096 := by norm_num
  rw [le_div_iff₀ (pow_pos hd1_pos 6)]
  exact mul_le_mul_of_nonneg_left hpow_le hε |> fun h ↦ by linarith

/-- **`B2DC3a` (`minimalLayer3A_of_collarDuhamel`):**
    Proves `CollarDuhamelLayer3AHyp → MinimalLayer3AGoodEventHyp` on arbitrary `(F_sc, L, π_G)` by
    combining `B2DC2a-1` (`cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar`) with `B2DC2d`
    (`shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split`) at collar ball radius
    `R = plaqMinSiteDist / 2` (`4 ≤ plaqMinSiteDist`, where `1 ≤ R`, `R + 2 ≤ plaqMinSiteDist`, and
    `768 * (R + 2)^3 * (d + 1)⁻⁹ ≤ 768 * (d + 1)⁻⁶`). -/
theorem minimalLayer3A_of_collarDuhamel
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ)
    (hcol_hyp : CollarDuhamelLayer3AHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf) :
    MinimalLayer3AGoodEventHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf := by
  obtain ⟨ε₀, hcol_all⟩ := hcol_hyp
  intro M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold_sc
  have : NeZero M₁ := iM₁
  let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
  let _ : Fintype π_G.ker := iFinKerG
  let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let δ_Z := centralKernelPlaqGap F_sc π_G
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
  obtain ⟨hbI, hplaq_var0,
    ⟨ε_c1, ε_nr1, ε_tl1, M_L2_1, hc1_nn, hnr1_nn, htl1_nn, hc1_z, hnr1_z, htl1_z, hML2_1_nn,
      h1_ev⟩,
    hn_all⟩ := hcol_all hβc hδ_lo hδ_zero K hK_top hcold_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hcube_var0 : Tendsto (fun m : ℕ ↦
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ (cubeQuarticDefectField F_sc L π_G (a_lat m) 0 U -
          fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (cubeQuarticDefectField F_sc L π_G (a_lat m))) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hplaq_var0
      (fun m ↦ ?_) (fun m ↦ ?_)
    · have hZ := wilsonPartition4D_pos G_sc hsF_cont (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        hZ.le
    · exact (cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar F_sc L π_G hπG_cont
        (β_sc m) (twoLoopTorusSide M₁ K m) (a_lat m)).2.2
  let G_good1 : ∀ m : ℕ, Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)) →
      Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) :=
    fun m p ↦ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
      (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
        (fun _ : Fin 1 ↦ (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) p / 2 + 2) p.1
  let ε_good1 : ℕ → ℝ := fun m ↦ 2 * M_L2_1 * (768 * ε_c1 m) + 4096 * ε_nr1 m + ε_tl1 m
  have hε_g1_nn : ∀ m : ℕ, 0 ≤ ε_good1 m := fun m ↦ by
    dsimp only [ε_good1]
    have := hc1_nn m; have := hnr1_nn m; have := htl1_nn m
    positivity
  have hε_g1_z : Tendsto ε_good1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ 2 * M_L2_1 * (768 * ε_c1 m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hc1_z.const_mul 768).const_mul (2 * M_L2_1)
    have h2 : Tendsto (fun m ↦ 4096 * ε_nr1 m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hnr1_z.const_mul 4096
    simpa only [add_zero] using (h1.add h2).add htl1_z
  have hG1_meas : ∀ (m : ℕ) (p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m))),
      MeasurableSet (G_good1 m p) := fun m p ↦
    ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀
      (M := twoLoopTorusSide M₁ K m)).1 _ p.1).2.1
  refine ⟨hbI, ⟨ε_good1, ε_tl1, G_good1, hε_g1_nn, htl1_nn, hε_g1_z, htl1_z, hG1_meas, ?_,
    hcube_var0⟩, ?_⟩
  · filter_upwards [h1_ev] with m hm
    obtain ⟨hL2_b, hcol1_b, hnr1_b, htl1_b⟩ := hm
    let N_m := twoLoopTorusSide M₁ K m
    let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
    let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
    let B_Ym := bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
      (β_G m) (α_seq m) (β_sc m)
    have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
      (β_G m) (α_seq m) (β_sc m) Z_Gm (M := N_m)
    have hs_tamed_c : Continuous s_tamed := hbds.2.1
    have hBY_nn : 0 ≤ B_Ym := hbds.1
    refine ⟨fun t ht p ↦ ?_, htl1_b⟩
    set d_p := plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p
    by_cases hd4 : 4 ≤ d_p
    · have hR1 : 1 ≤ d_p / 2 := by omega
      have hdist_R : d_p / 2 + 2 ≤ d_p := by omega
      obtain ⟨η_col, hη_c, hη_nn, hcol_pt, hcol_l2⟩ := hcol1_b t ht p hd4
      have hΨ1_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U) :=
        continuous_const.mul (continuous_plaqCubeCellField hsP_cont 0)
      have hY_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U p)) := by
        have hdiff_c : Continuous
            (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)) := by
          unfold bridgeIIPlaqActionDiff
          exact (continuous_const.mul hs_tamed_c).sub (continuous_const.mul hsF_cont)
        exact hdiff_c.comp (continuous_plaquetteHolonomy4D G_sc p)
      have hΨ1_ext : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ¬ ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U₁ =
            Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U₂ := by
        intro U₁ U₂ hU
        have hp1 := prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
          (s := L.carrier.wilsonPlaq ∘ π_G) Z_Gm 0 hdist_R U₁ U₂ hU
        simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, aff,
          sub_zero] using hp1
      have hY_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₁ p) =
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₂ p) :=
        fun U₁ U₂ hU ↦ congrArg _ ((plaq_holonomy_local_in_ballLinkPred hR1 p).2 U₁ U₂ hU)
      have hsplit := (shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split
        F_sc ε₀ (M := N_m)).2.2 hsF_cont hs_tamed_c (β_sc m) (β_G m) t hR1 p hΨ1_c hY_c
        hΨ1_ext hY_loc (abs_nonneg Z_Gm) hBY_nn
        hbds.2.2.2.2.2.2.2.2.2.1
        (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
        hη_c hη_nn hcol_pt
      have hsqrt_Ψ : Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (fun U ↦ (Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U -
              duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
                (fun V ↦ Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 V) t) ^ 2) t) ≤
          M_L2_1 :=
        (Real.sqrt_le_sqrt (hL2_b t ht)).trans_eq (Real.sqrt_sq hML2_1_nn)
      have hsqrt_η : Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            ((G_good1 m p).indicator fun W ↦ (η_col W) ^ 2) t) ≤
          ε_c1 m / ((d_p + 1 : ℕ) : ℝ) ^ 9 :=
        (Real.sqrt_le_sqrt hcol_l2).trans_eq
          (Real.sqrt_sq (div_nonneg (hc1_nn m) (by positivity)))
      have hcube_b := collar_cube_div_pow9_le_div_pow6 hd4 (hc1_nn m)
      have hterm1 : 2 * Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (fun U ↦ (Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U -
              duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
                (fun V ↦ Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 V) t) ^ 2) t) *
          (768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              ((G_good1 m p).indicator fun W ↦ (η_col W) ^ 2) t)) ≤
          (2 * M_L2_1 * (768 * ε_c1 m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
        have hcol_step : 768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              ((G_good1 m p).indicator fun W ↦ (η_col W) ^ 2) t) ≤
            (768 * ε_c1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
          (mul_le_mul_of_nonneg_left hsqrt_η (by positivity)).trans hcube_b
        calc 2 * _ * _
            ≤ (2 * M_L2_1) * ((768 * ε_c1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_Ψ zero_le_two) hcol_step
                (by positivity) (by positivity)
          _ = (2 * M_L2_1 * (768 * ε_c1 m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by ring
      have hnr_nn : 0 ≤ (4096 * ε_nr1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (mul_nonneg (by norm_num) (hnr1_nn m)) (by positivity)
      calc _ ≤ (2 * M_L2_1 * (768 * ε_c1 m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
              ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
            hsplit.trans (add_le_add hterm1 (htl1_b t ht p))
        _ ≤ ε_good1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good1]
            rw [add_div, add_div]
            linarith
    · have hd_lt : d_p < 4 := Nat.lt_of_not_ge hd4
      have hnr_le := near_le_div_pow6 hd_lt (hnr1_nn m)
      have hc_nn : 0 ≤ (2 * M_L2_1 * (768 * ε_c1 m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (by have := hc1_nn m; positivity) (by positivity)
      have htl_div_nn : 0 ≤ ε_tl1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (htl1_nn m) (by positivity)
      calc _ ≤ ε_nr1 m := hnr1_b t ht p hd_lt
        _ ≤ (4096 * ε_nr1 m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := hnr_le
        _ ≤ ε_good1 m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good1]
            rw [add_div, add_div]
            linarith
  · intro n hn δ hδ
    obtain ⟨ε_c, ε_nr, ε_tl, M_L2, M_sp, hc_nn, hnr_nn, htl_nn, hc_z, hnr_z, htl_z,
      hML2_nn, hMsp_nn, hn_ev⟩ := hn_all hn hδ
    let ε_good : ℕ → ℝ := fun m ↦ 2 * M_L2 * (768 * ε_c m) + 4096 * ε_nr m + ε_tl m
    have hε_g_nn : ∀ m : ℕ, 0 ≤ ε_good m := fun m ↦ by
      dsimp only [ε_good]
      have := hc_nn m; have := hnr_nn m; have := htl_nn m
      positivity
    have hε_g_z : Tendsto ε_good atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ 2 * M_L2 * (768 * ε_c m)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hc_z.const_mul 768).const_mul (2 * M_L2)
      have h2 : Tendsto (fun m ↦ 4096 * ε_nr m) atTop (𝓝 0) := by
        simpa only [mul_zero] using hnr_z.const_mul 4096
      simpa only [add_zero] using (h1.add h2).add htl_z
    refine ⟨ε_good, ε_tl, M_sp, hε_g_nn, htl_nn, hε_g_z, htl_z, hMsp_nn, ?_⟩
    filter_upwards [hn_ev] with m hm y hy_sh hy_bl
    obtain ⟨hL2_b, hcol_b, hnr_b, htl_b, hspec_b⟩ := hm y hy_sh hy_bl
    let N_m := twoLoopTorusSide M₁ K m
    let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
    let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
    let B_Ym := bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
      (β_G m) (α_seq m) (β_sc m)
    let x_y : Fin n → Site4D (cube4 N_m) :=
      fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) n y i)
    let G_gn : Plaquette4D (cube4 N_m) → Set (Link4D (cube4 N_m) → G_sc) :=
      fun p ↦ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m
        (plaqMinSiteDist N_m x_y p / 2 + 2) p.1
    have hGn_m : ∀ p : Plaquette4D (cube4 N_m), MeasurableSet (G_gn p) := fun p ↦
      ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀
        (M := N_m)).1 _ p.1).2.1
    have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
      (β_G m) (α_seq m) (β_sc m) Z_Gm (M := N_m)
    have hs_tamed_c : Continuous s_tamed := hbds.2.1
    have hBY_nn : 0 ≤ B_Ym := hbds.1
    refine ⟨⟨G_gn, hGn_m, fun t ht p ↦ ?_, htl_b⟩, hspec_b⟩
    set d_p := plaqMinSiteDist N_m x_y p
    by_cases hd4 : 4 ≤ d_p
    · have hR1 : 1 ≤ d_p / 2 := by omega
      have hdist_R : d_p / 2 + 2 ≤ d_p := by omega
      obtain ⟨η_col, hη_c, hη_nn, hcol_pt, hcol_l2⟩ := hcol_b t ht p hd4
      have hΨ_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          ∏ i : Fin n, aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U) :=
        continuous_finsetProd Finset.univ fun i _ ↦
          continuous_const.mul ((continuous_plaqCubeCellField hsP_cont (x_y i)).sub
            continuous_const)
      have hY_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U p)) := by
        have hdiff_c : Continuous
            (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)) := by
          unfold bridgeIIPlaqActionDiff
          exact (continuous_const.mul hs_tamed_c).sub (continuous_const.mul hsF_cont)
        exact hdiff_c.comp (continuous_plaquetteHolonomy4D G_sc p)
      have hΨ_ext := prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
        (s := L.carrier.wilsonPlaq ∘ π_G) Z_Gm
        (fieldMean s_tamed (β_G m) (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        hdist_R
      have hY_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₁ p) =
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₂ p) :=
        fun U₁ U₂ hU ↦ congrArg _ ((plaq_holonomy_local_in_ballLinkPred hR1 p).2 U₁ U₂ hU)
      have hsplit := (shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split
        F_sc ε₀ (M := N_m)).2.2 hsF_cont hs_tamed_c (β_sc m) (β_G m) t hR1 p hΨ_c hY_c
        hΨ_ext hY_loc (by positivity) hBY_nn
        (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2
        (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
        hη_c hη_nn hcol_pt
      have hsqrt_Ψ : Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (fun U ↦ ((∏ i : Fin n, aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U) -
              duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
                (fun V ↦ ∏ i : Fin n, aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) V) t) ^ 2) t) ≤
          M_L2 :=
        (Real.sqrt_le_sqrt (hL2_b t ht)).trans_eq (Real.sqrt_sq hML2_nn)
      have hsqrt_η : Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            ((G_gn p).indicator fun W ↦ (η_col W) ^ 2) t) ≤
          ε_c m / ((d_p + 1 : ℕ) : ℝ) ^ 9 :=
        (Real.sqrt_le_sqrt hcol_l2).trans_eq
          (Real.sqrt_sq (div_nonneg (hc_nn m) (by positivity)))
      have hcube_b := collar_cube_div_pow9_le_div_pow6 hd4 (hc_nn m)
      have hterm1 : 2 * Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (fun U ↦ ((∏ i : Fin n, aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U) -
              duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
                (fun V ↦ ∏ i : Fin n, aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) V) t) ^ 2) t) *
          (768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              ((G_gn p).indicator fun W ↦ (η_col W) ^ 2) t)) ≤
          (2 * M_L2 * (768 * ε_c m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
        have hcol_step : 768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              ((G_gn p).indicator fun W ↦ (η_col W) ^ 2) t) ≤
            (768 * ε_c m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
          (mul_le_mul_of_nonneg_left hsqrt_η (by positivity)).trans hcube_b
        calc 2 * _ * _
            ≤ (2 * M_L2) * ((768 * ε_c m) / ((d_p + 1 : ℕ) : ℝ) ^ 6) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_Ψ zero_le_two) hcol_step
                (by positivity) (by positivity)
          _ = (2 * M_L2 * (768 * ε_c m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by ring
      have hnr_nn_d : 0 ≤ (4096 * ε_nr m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (mul_nonneg (by norm_num) (hnr_nn m)) (by positivity)
      calc _ ≤ (2 * M_L2 * (768 * ε_c m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
              ε_tl m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
            hsplit.trans (add_le_add hterm1 (htl_b t ht p))
        _ ≤ ε_good m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good]
            rw [add_div, add_div]
            linarith
    · have hd_lt : d_p < 4 := Nat.lt_of_not_ge hd4
      have hnr_le := near_le_div_pow6 hd_lt (hnr_nn m)
      have hc_nn_d : 0 ≤ (2 * M_L2 * (768 * ε_c m)) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (by have := hc_nn m; positivity) (by positivity)
      have htl_div_nn : 0 ≤ ε_tl m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (htl_nn m) (by positivity)
      calc _ ≤ ε_nr m := hnr_b t ht p hd_lt
        _ ≤ (4096 * ε_nr m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := hnr_le
        _ ≤ ε_good m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good]
            rw [add_div, add_div]
            linarith

/-- **`B2DC3b` (`hlayer3A_transfer_of_collarDuhamel`):**
    Discharges `J2`'s exact `hlayer3A_transfer` at
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin` from
    `CollarDuhamelLayer3AHyp`. -/
theorem hlayer3A_transfer_of_collarDuhamel
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hcol_hyp : CollarDuhamelLayer3AHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_minimal_goodEvent_hyp F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hℓ
    (minimalLayer3A_of_collarDuhamel F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf hcol_hyp)
    hβc hδ_lo hδ_zero K hK_top hcold_sc

/-- **`B2DC3c` (`spanningCutSet_fourLayer_clayComplete4D_of_collarDuhamel`):**
    Welds `B2DC3a` directly into `L3AM2a` (`J2`) at explicit
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem spanningCutSet_fourLayer_clayComplete4D_of_collarDuhamel
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hcol_3A : CollarDuhamelLayer3AHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A L_sc F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span
    (minimalLayer3A_of_collarDuhamel F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf hcol_3A)
    hlayer3B

/-- **`B2DC3d` (`centralCover_clusterFree_clayComplete4D_of_collarDuhamel`):**
    Welds `B2DC3a` directly into `L3AM2b` (`CC4a`) at explicit
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem centralCover_clusterFree_clayComplete4D_of_collarDuhamel
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hcol_3A : CollarDuhamelLayer3AHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  centralCover_clusterFree_clayComplete4D_of_minimal_layer3A L_sc F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span
    (minimalLayer3A_of_collarDuhamel F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf hcol_3A)
    hlayer3B_cf

/-- Specialized `Spin(4k)` (`2 ≤ k`) Bridge-II-only collar-Duhamel hypothesis along
    `π_G = MonoidHom.id (Spin4kGroup k)` (`r_K = 1 / 2`, Bridge-I premise vacuous). -/
def PureSpin4kCollarDuhamelHyp (k : ℕ) (hk : 2 ≤ k) (ℓ_conf : ℝ) : Prop :=
  CollarDuhamelLayer3AHyp (spin4kDiracFaithfulCarrier k hk)
    (spin4kIsCompactConnectedSimpleLieGroup k hk)
    (MonoidHom.id (Spin4kGroup k))
    (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup k hk))
    continuous_id
    (carrierOntoCont (spin4kIsCompactConnectedSimpleLieGroup k hk))
    (carrierOntoSurj (spin4kIsCompactConnectedSimpleLieGroup k hk))
    (identityKerFin (Spin4kGroup k))
    (carrierOntoKerFin (spin4kIsCompactConnectedSimpleLieGroup k hk))
    ℓ_conf

/-- **`B2DC3e` (`all20_collarDuhamel_layer3A_master_weld`):**
    Complete `9 + 1 + 10 = 20` collar-Duhamel Layer-3A synthesis across **every** constructor
    `F : CompactSimpleGaugeFamily`:
    1. **All `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`):**
       Unconditional (`0` open Layer-3A hypotheses) `J2.hlayer3A_transfer` at `Δβ_1loop = 0`;
    2. **`Spin(4k)` (`F = .spinDeven k hk`, `2 ≤ k`):**
       `r_K = 1 / 2 ≠ 1`, Bridge-I / monopole-sheet / center-coset `= 0` identically, and
       `PureSpin4kCollarDuhamelHyp k hk ℓ_conf → PureRepChangeBridgeIIHyp → J2.hlayer3A_transfer`;
    3. **All `10` non-simply-connected quotient families (`2 ≤ F.pi1Order`):**
       `¬ SimplyConnectedSpace G_F`, `∃ z : π_G.ker, z ≠ 1`, single-plaquette quartic Casimir
       defect variance dominates 24-face `cubeQuarticDefectField` variance (`≤ 1 * Var`), and
       `CollarDuhamelLayer3AHyp → J2.hlayer3A_transfer` at explicit `hasenfratzOneLoopShift`. -/
theorem all20_collarDuhamel_layer3A_master_weld (F : CompactSimpleGaugeFamily) :
    (isCyclicSCTag20 F.tag = true ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        identityHasenfratzShift (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 0 ∧
        (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D G_F (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
              (killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L_F.carrier
                      (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) k y -
                  siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
                    (killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                      twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith)
                      (killingAmplitudeRatio
                          (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                        canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio
                          (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                        twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
                      (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k), F = .spinDeven k hk ∧
      killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        PureSpin4kCollarDuhamelHyp k hk ℓ_conf →
        PureRepChangeBridgeIIHyp (spin4kDiracFaithfulCarrier k hk)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ℓ_conf ∧
        ∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ},
          2 * oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
          ∀ {δβ : ℕ → ℝ},
          (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                      (canonicalCubeScale
                        (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                      (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                        canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                        twoLoopBetaSchedule (Spin4kGroup k)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                        identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m)) ∨
    (2 ≤ F.pi1Order ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
        (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
        (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
        (_ : SimplyConnectedSpace G_sc)
        (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
        (hπG_cont : Continuous π_G)
        (_hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G_F)
        (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
        (hπG_fin : (π_G.ker : Set G_sc).Finite)
        (hπ_fin : (π.ker : Set G_sc).Finite)
        (_hcompat : ∀ u : G_sc, π u = carrierOnto L_F (π_G u)),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F ∧
        (∃ z : π_G.ker, z ≠ 1) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          CollarDuhamelLayer3AHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj hπG_fin hπ_fin
            ℓ_conf →
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
              ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                  y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                  |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L_F.carrier
                        (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                        (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y -
                    siteCorr F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc
                        (killingAmplitudeRatio F_sc L_F *
                          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L_F *
                            twoLoopBetaSchedule G_F L_F β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) := by
  have hpart := (card_all20_three_way_layer3A_partition.2.2.2.2.2 F).2.2.2.2
  rcases hpart with hcyc | ⟨k, hk, rfl⟩ | hquot
  · refine Or.inl ⟨hcyc, ?_⟩
    obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, honto_c, honto_s, honto_f,
      hq, hrK, hamp, hsh0, h3A⟩ := nineCyclicSC_families_layer3A_unconditional F hcyc
    let _ := i1; let _ := i2; let _ := i3; let _ := i4
    let _ := i5; let _ := i6; let _ := i7; let _ := i8
    have _ := honto_c; have _ := honto_s; have _ := honto_f
    have hsh_id : identityHasenfratzShift
        (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 0 := by
      unfold identityHasenfratzShift
      exact hsh0
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, hq, hrK, hamp, hsh_id, h3A⟩
  · refine Or.inr (Or.inl ⟨k, hk, rfl, (spin4k_pureRepChangeBridgeII_and_layer3A_transfer k hk).1,
      fun {ℓ_c} hℓ hpure_col ↦ ?_⟩)
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
    have hpure : PureRepChangeBridgeIIHyp (spin4kDiracFaithfulCarrier k hk) L_sp ℓ_c :=
      minimalLayer3A_implies_pureRepChangeBridgeII
        (spin4kDiracFaithfulCarrier k hk) L_sp ℓ_c
        (minimalLayer3A_of_collarDuhamel
          (spin4kDiracFaithfulCarrier k hk) L_sp
          (MonoidHom.id (Spin4kGroup k)) (carrierOnto L_sp)
          continuous_id (carrierOntoCont L_sp) (carrierOntoSurj L_sp)
          (identityKerFin (Spin4kGroup k)) (carrierOntoKerFin L_sp) ℓ_c hpure_col)
    refine ⟨hpure, fun {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦ ?_⟩
    have : NeZero M₁ := iM₁
    exact hlayer3A_transfer_of_pureRepChangeBridgeII
      (spin4kDiracFaithfulCarrier k hk) L_sp
      hℓ hpure (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold
  · refine Or.inr (Or.inr ⟨hquot, ?_⟩)
    obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, _,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, _, iFinG, iFinC,
      hq, hnot_sc, hπG_cont, _, _, hπG_haar,
      hπ_cont, hπ_surj, hcompat, hex_z, _, _, _, _, _, _⟩ :=
      tenQuotientFamilies_universalCover_monopole_and_tamed_rates F hquot
    let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
    let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
    let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
    let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
    let _ := iFinG; let _ := iFinC
    have hπG_fin : (π_G.ker : Set G_sc).Finite := Set.toFinite _
    have hπ_fin : (π.ker : Set G_sc).Finite := Set.toFinite _
    refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπG_haar, hπ_cont, hπ_surj, hπG_fin, hπ_fin, hcompat,
      hq, hnot_sc, hex_z,
      fun {_ℓ_conf} hℓ hcol {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦ ?_⟩
    have : NeZero M₁ := iM₁
    exact hlayer3A_transfer_of_collarDuhamel F_sc L_F π_G π hπG_cont hπG_haar
      hπ_cont hπ_surj hπG_fin hπ_fin hcompat hℓ hcol (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold

/-!
## Section 4 (`B2DC4`): Concrete `Spin(8)` & `SU(2) → SO(3)` Collar-Duhamel Instantiations
-/

/-- **`B2DC4a` (`spin8_bridgeII_collarDuhamel_and_clayComplete4D_weld`):**
    Concrete `Spin(8)` (`Spin4kGroup 2`) instantiation of `B2DC1`–`B2DC3`:
    - `SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))`,
      `killingCouplingRatio = 1 / 2 ≠ 1`, and `killingAmplitudeRatio = 1 / 2 ≠ 1`;
    - Bridge-I / monopole-sheet / center-coset `siteCorr` differences vanish identically (`= 0`);
    - `(ballCollarPlaqFinset M R z).card ≤ 768 * (R + 2) ^ 3` and single-plaquette quartic defect
      variance dominates 24-face `cubeQuarticDefectField` variance (`≤ 1 * Var`);
    - `PureSpin4kCollarDuhamelHyp 2 le_rfl ℓ_conf` implies `PureRepChangeBridgeIIHyp` (without any
      `SimplyConnectedSpace` premise on `Spin4kGroup 2`) and, given
      `[SimplyConnectedSpace (Spin4kGroup 2)]`, welds into `GroundedYangMills4D` and
      `ClayCompleteYangMills4D` on `Spin4kGroup 2`. -/
theorem spin8_bridgeII_collarDuhamel_and_clayComplete4D_weld :
    SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≠ 1 ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    (∀ (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)),
      (ballCollarPlaqFinset M R z).card ≤ 768 * (R + 2) ^ 3) ∧
    (∀ (β_sc : ℝ) (M : ℕ) [NeZero M] (a : ℝ),
      ymExpect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (cubeQuarticDefectField (spin4kDiracFaithfulCarrier 2 le_rfl)
              (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
              (MonoidHom.id (Spin4kGroup 2)) a 0 U -
            fieldMean (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq β_sc (cube4 M)
              (cubeQuarticDefectField (spin4kDiracFaithfulCarrier 2 le_rfl)
                (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
                (MonoidHom.id (Spin4kGroup 2)) a)) ^ 2) ≤
        plaqQuarticDefectVar (spin4kDiracFaithfulCarrier 2 le_rfl)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2)) β_sc M a) ∧
    (∀ (ℓ_conf : ℝ),
      PureSpin4kCollarDuhamelHyp 2 le_rfl ℓ_conf →
      PureRepChangeBridgeIIHyp (spin4kDiracFaithfulCarrier 2 le_rfl)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf) ∧
    (∀ [SimplyConnectedSpace (Spin4kGroup 2)] {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
        2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc₀ →
        ∀ {δβ_sc : ℕ → ℝ},
        (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ δβ_sc m) →
        Tendsto δβ_sc atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₀ δβ_sc m)
            (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
                (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₁ δβ_sc₁ m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
              (spin4kDiracFaithfulCarrier 2 le_rfl) ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₁ δβ_sc₁)) →
        PureSpin4kCollarDuhamelHyp 2 le_rfl ℓ_conf →
        Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
          (iFinKerG := (identityKerFin (Spin4kGroup 2)).fintype)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (spin4kDiracFaithfulCarrier 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2))
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf
          (identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) →
        Nonempty (GroundedYangMills4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
        Nonempty (ClayCompleteYangMills4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))) := by
  have hsp := spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl
  refine ⟨inferInstance, hsp.1, hsp.2.1, hsp.2.2.1,
    fun M R _ z ↦ (ballCollarPlaqFinset_shell_and_card_le_768_cube M R z).2,
    fun β_sc M _ a ↦ (cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar
      (spin4kDiracFaithfulCarrier 2 le_rfl) (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (MonoidHom.id (Spin4kGroup 2)) continuous_id β_sc M a).2.2,
    fun ℓ_conf hcol ↦
      minimalLayer3A_implies_pureRepChangeBridgeII
        (spin4kDiracFaithfulCarrier 2 le_rfl)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf
        (minimalLayer3A_of_collarDuhamel
          (spin4kDiracFaithfulCarrier 2 le_rfl)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2))
          (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
          continuous_id (carrierOntoCont _) (carrierOntoSurj _)
          (identityKerFin (Spin4kGroup 2)) (carrierOntoKerFin _) ℓ_conf hcol),
    fun _ {_ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_sc_lo hδ_sc_zero hcold h2A hcol h3B ↦ ?_⟩
  have hw := centralCover_clusterFree_clayComplete4D_of_collarDuhamel
    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
    (spin4kDiracFaithfulCarrier 2 le_rfl)
    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
    (MonoidHom.id (Spin4kGroup 2))
    (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
    continuous_id Measure.map_id
    (carrierOntoCont _) (carrierOntoSurj _)
    (identityKerFin (Spin4kGroup 2)) (carrierOntoKerFin _)
    (fun _ ↦ rfl) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A hcol h3B
  exact ⟨hw.1, hw.2.1⟩

/-- Canonical finiteness witness for `sun2ToSO3Group.ker`. -/
lemma sun2ToSO3GroupKerFin : (sun2ToSO3Group.ker : Set (SUNGroup 2)).Finite := by
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  refine L₂.hCenter_finite.subset ?_
  have hcl : IsClosed (sun2ToSO3Group.ker : Set (SUNGroup 2)) :=
    isClosed_eq hpG.1 continuous_const
  rcases L₂.hClosedNormal_dichotomy sun2ToSO3Group.ker
    (MonoidHom.normal_ker _) hcl with htop | hle
  · exfalso
    refine L₃.carrier.not_mul_comm fun a b ↦ ?_
    obtain ⟨ua, rfl⟩ := hpG.2.1 a
    obtain ⟨ub, rfl⟩ := hpG.2.1 b
    have ha1 : sun2ToSO3Group ua = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ua)
    have hb1 : sun2ToSO3Group ub = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ub)
    rw [ha1, hb1]
  · exact hle

/-- **`B2DC4b` (`su2_so3_collarDuhamel_and_clayComplete4D_weld`):**
    Concrete `SU(2) → SO(3)` (`SUNGroup 2 →* SONGroup 3`) instantiation of `B2DC2`–`B2DC3`:
    - `¬ SimplyConnectedSpace (SONGroup 3)`, `killingCouplingRatio = 4`,
      `killingAmplitudeRatio = 32 / 3`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`, and
      `@sheetWeight ... sun2ToSO3Group ... 0 1 ≤ 1 / 2` (`≠ 1`, contrasting `Spin(8)`'s `= 1`);
    - Single-plaquette `plaqQuarticDefectVar` dominates 24-face `cubeQuarticDefectField` variance on
      `SUNGroup 2`;
    - `CollarDuhamelLayer3AHyp` welds into `GroundedYangMills4D (SONGroup 3)` and
      `ClayCompleteYangMills4D (SONGroup 3)` at `-5 / 8`. -/
theorem su2_so3_collarDuhamel_and_clayComplete4D_weld :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 4 ∧
    killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
      sun2ToSO3Carrier_continuous_surjective_finiteKer.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
      sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
    @sheetWeight (SUNGroup 2) (SONGroup 3) _ _ _ 2
      (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group sun2ToSO3GroupKerFin.fintype 0 1 ≤
        1 / 2 ∧
    (∀ (β_sc : ℝ) (M : ℕ) [NeZero M] (a : ℝ),
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (cubeQuarticDefectField (sunFaithfulGaugeCarrier 2 le_rfl)
              so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group a 0 U -
            fieldMean (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β_sc (cube4 M)
              (cubeQuarticDefectField (sunFaithfulGaugeCarrier 2 le_rfl)
                so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group a)) ^ 2) ≤
        plaqQuarticDefectVar (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group β_sc M a) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
        2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀ →
        ∀ {δβ_sc : ℕ → ℝ},
        (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m) →
        Tendsto δβ_sc atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
            (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
                (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁ δβ_sc₁ m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
              (sunFaithfulGaugeCarrier 2 le_rfl) ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁ δβ_sc₁)) →
        CollarDuhamelLayer3AHyp (sunFaithfulGaugeCarrier 2 le_rfl)
          so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group sun2ToSO3Carrier
          sun2ToSO3Group_continuous_surjective_compat.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.1
          sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
          sun2ToSO3GroupKerFin sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ℓ_conf →
        Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := sun2ToSO3GroupKerFin.fintype)
          (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group so3IsCompactConnectedSimpleLieGroup
          ℓ_conf
          (hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) →
        Nonempty (GroundedYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup) ∧
        Nonempty (ClayCompleteYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup)) := by
  let _ : Fintype sun2ToSO3Group.ker := sun2ToSO3GroupKerFin.fintype
  have hd := su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hhaar : Measure.map sun2ToSO3Group (probHaar (SUNGroup 2)) = probHaar (SONGroup 3) :=
    probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  have hcard_ge2 : 2 ≤ Fintype.card sun2ToSO3Group.ker :=
    (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0}
      so3_not_simplyConnectedSpace_and_guard_refusal.1 sun2ToSO3Group hpG.1 hpG.2.1).2.1
  have hsw_le_half : sheetWeight (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group 0 1 ≤ 1 / 2 := by
    unfold sheetWeight
    simp only [zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc_real : (2 : ℝ) ≤ (Fintype.card sun2ToSO3Group.ker : ℝ) := by exact_mod_cast hcard_ge2
    exact one_div_le_one_div_of_le zero_lt_two hc_real
  refine ⟨hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hsw_le_half,
    fun β_sc M _ a ↦ (cubeQuarticDefect_var_le_singlePlaqQuarticDefectVar
      (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group hpG.1 β_sc M a).2.2,
    fun {_ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_sc_lo hδ_sc_zero hcold h2A hcol h3B ↦ ?_⟩
  have hw := centralCover_clusterFree_clayComplete4D_of_collarDuhamel
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
    (sunFaithfulGaugeCarrier 2 le_rfl) so3IsCompactConnectedSimpleLieGroup
    sun2ToSO3Group sun2ToSO3Carrier hpG.1 hhaar hpC.1 hpC.2.1
    sun2ToSO3GroupKerFin hpC.2.2 hpG.2.2 hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A hcol h3B
  exact ⟨hw.1, hw.2.1⟩

end

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
