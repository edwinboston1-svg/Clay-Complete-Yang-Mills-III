/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralCoverClusterAndBridgeDischarge4D
import Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

/-!
# All-20-Family Universal-Cover Layer-3A Master Dichotomy, Minimal Good-Event Reduction,
# and Direct `J2` / `CC4a` Welds (`Aperanton.All20FamiliesLayer3ATransferMasterWeld4D`,
# `L3AM1`–`L3AM2`)

Unifies the simply-connected faithful pullback discharge (`IC2`, `CC6c-2`), the `Spin(4k)` chiral
versus Dirac ratio anatomy (`FTS2b`, `QCCD1a`), and the non-simply-connected (`2 ≤ F.pi1Order`)
center-sheet-tamed collar + `(d + 1)⁻⁶` good-event Duhamel + 24-face quartic defect bridge
(`NTCB1`–`NTCB5`) directly at the exact `hlayer3A_transfer` binder signature of
`SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D.spanningCutSet_fourLayer_clayComplete4D`
(`J2`) and `CentralCoverClusterAndBridgeDischarge4D` (`CC4a`) across all `20` Cartan–quotient
compact simple Lie families.

## Attribution (`W = 0`)

- Path-homotopy universal covering groups, Peter–Weyl faithful representations, center-sheet
  partitions of unity (Mack–Petkova 1979; Tomboulis 1981; de Forcrand–Jahn 2003), and
  Makeenko–Polikarpov / Hasenfratz–Hasenfratz 1-loop shifts carry classical credit `W = 0`.
- No proof holes, no added postulates, no kernel-bypass evaluators, no direct `Mathlib.*` import,
  `set_option autoImplicit false`, and zero linter suppressions.

## What this file proves

1. **`L3AM1a` (`isCyclicSCTag20`, `card_all20_three_way_layer3A_partition` — zero open
   hypotheses):**
   Certifies the mutually-exclusive `9 + 1 + 10 = 20` Layer-3A partition of
   `CompactSimpleFamilyTag20` and `CompactSimpleGaugeFamily`:
   - `9` cyclic-center simply-connected families (`isCyclicSCTag20 t = true`: `SU(r+1)`,
     `Spin(2r+1)`, `Sp(r)`, `Spin(4k+2)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`, `pi1Order = 1`);
   - `1` non-cyclic simply-connected family (`t = .spinDeven`, `Spin(4k)`, `Z ≅ ℤ₂ × ℤ₂`,
     `pi1Order = 1`, `centerOrder = 4`);
   - `10` non-simply-connected central-quotient families (`isQuotientTag20 t = true`,
     `2 ≤ pi1Order`).
2. **`L3AM1b` (`pullbackFaithfulCarrierOfBijective`,
   `simplyConnected_faithful_layer3A_unconditional`,
   `nineCyclicSC_families_layer3A_unconditional`,
   `spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero` — zero open hypotheses):**
   - Transports any `FaithfulGaugeCarrier G d` across any continuous bijective `π_G : G_sc →* G`
     to `FaithfulGaugeCarrier G_sc d` preserving `c_R` and `wilsonPlaq ∘ π_G`;
   - Proves for every `[SimplyConnectedSpace G]` with `Function.Injective L.carrier.rep.ρ` that
     `J2`'s `hlayer3A_transfer` holds **unconditionally (`0` open hypotheses)** at `Δβ_1loop = 0`
     with `r_UV_3A = 1`, `ε_seq = fun _ ↦ 0` both at `MonoidHom.id G` and on `UnivCover L`;
   - Instantiates all `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`)
     with `killingCouplingRatio = 1`, `killingAmplitudeRatio = 1`, `hasenfratzOneLoopShift = 0`,
     and unconditional `J2` `hlayer3A_transfer` (`r_UV_3A = 1`, `ε_seq = fun _ ↦ 0`);
   - Proves on `Spin(4k)` (`2 ≤ k`) that `killingCouplingRatio F_dir L_sp = 1 / 2 ≠ 1` and
     `killingAmplitudeRatio F_dir L_sp = 1 / 2 ≠ 1` (refuting naive unit ratios on `Spin(4k)`),
     while `(MonoidHom.id _).ker = ⊥` kills Bridge I identically (`0 = 0`).
3. **`L3AM1c` (`bridgeIIPlaqSupBound`, `sheetTamed_and_bridgeII_measurable_and_sup_bounds`,
   `MinimalLayer3AGoodEventHyp`, `hlayer3A_transfer_of_minimal_goodEvent_hyp`):**
   - Proves unconditional `AEStronglyMeasurable` and explicit closed-form compact sup-norm bounds
     for `wilsonAction4D`, `Z_G * plaqCubeCellField s_pull 0`, `∏ i, φ_tamed (x_y i)`, and
     `bridgeIIPlaqActionDiff` (`≤ bridgeIIPlaqSupBound`);
   - Isolates `MinimalLayer3AGoodEventHyp` along `superAlphaSchedule` and proves `J2`'s exact
     `hlayer3A_transfer` (`r_UV_3A = 1`) at the **explicit** concrete shift
     `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`.
4. **`L3AM1d` (`all20_universalCover_layer3A_master_dichotomy`):**
   Packages the complete `9 + 1 + 10 = 20` universal-cover Layer-3A dichotomy across every
   constructor `F : CompactSimpleGaugeFamily`.
5. **`L3AM2` (`spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A`,
   `centralCover_clusterFree_clayComplete4D_of_minimal_layer3A`,
   `su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld`):**
   Welds `L3AM1c` directly into `J2` (`spanningCutSet_fourLayer_clayComplete4D`) and `CC4a`
   (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`) at
   `Δβ_1loop = hasenfratzOneLoopShift`, and certifies the concrete `SU(2)` (`Δβ_1loop = 0`,
   `ε_seq = 0` unconditional) versus `SU(2) → SO(3)` (`r_K = 4`, `ρ = 32 / 3`,
   `Δβ_1loop = -5 / 8 ≠ 0`, `J2` weld) dichotomy.

## What this file does not prove

- `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box at
  positive coupling (`swapDefect4D ≤ 1 / 80`) is proved.
- On `Spin(4k)` (comparing chiral `S_+` against Dirac `S_+ ⊕ S_-`) and on the `10`
  non-simply-connected central-quotient families (`2 ≤ F.pi1Order`), `MinimalLayer3AGoodEventHyp`
  (gated interior `s_tamed` collar decay on non-trivial kernels, `(d + 1)⁻⁶` good-event Duhamel
  covariance + bad-event tails, centered `cubeQuarticDefectField` variance `→ 0`, and `O(1)`
  `L^2` spectator moments) remains an explicit hypothesis, and `hlayer2A_span` / `hlayer3B` remain
  explicit hypotheses in `L3AM2a`–`L3AM2c`.
- Topological `[SimplyConnectedSpace]` for spin and exceptional groups in `HEAD` is supplied via
  `UnivCover L_F`; the four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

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

noncomputable section

/-!
## Section 1 (`L3AM1a`): Exact `9 + 1 + 10 = 20` Three-Way Layer-3A Partition of All 20 Families
-/

/-- Exact classifier of the `9` cyclic-center simply-connected family tags inside
    `CompactSimpleFamilyTag20` (`SU(r+1)`, `Spin(2r+1)`, `Sp(r)`, `Spin(4k+2)`, `G₂`, `F₄`,
    `E₆`, `E₇`, `E₈`), every one of whose irreducible `L_F.carrier` representations is faithful
    (`Function.Injective L_F.carrier.rep.ρ`). -/
def isCyclicSCTag20 : CompactSimpleFamilyTag20 → Bool
  | .suSC => true
  | .suQuot => false
  | .spinOdd => true
  | .soOdd => false
  | .sp => true
  | .psp => false
  | .spinDodd => true
  | .soDodd => false
  | .psoDodd => false
  | .spinDeven => false
  | .soDeven => false
  | .ssDeven => false
  | .psoDeven => false
  | .g2 => true
  | .f4 => true
  | .e6Sc => true
  | .e6Ad => false
  | .e7Sc => true
  | .e7Ad => false
  | .e8 => true

/-- **`L3AM1a` (`card_all20_three_way_layer3A_partition` — zero open hypotheses):**
    Certifies the exact mutually-exclusive `9 + 1 + 10 = 20` partition of
    `CompactSimpleFamilyTag20` and `CompactSimpleGaugeFamily`:
    1. `9` cyclic-center simply-connected tags (`isCyclicSCTag20 t = true`, `pi1Order = 1`);
    2. `1` non-cyclic simply-connected tag (`isCyclicSCTag20 t = false ∧ isQuotientTag20 t = false`,
       characterized by `t = .spinDeven` with `pi1Order = 1` and `centerOrder = 4`);
    3. `10` non-simply-connected quotient tags (`isQuotientTag20 t = true`, `2 ≤ pi1Order`). -/
theorem card_all20_three_way_layer3A_partition :
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦ isCyclicSCTag20 t = true)).card = 9 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isCyclicSCTag20 t = false ∧ isQuotientTag20 t = false)).card = 1 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦
      isQuotientTag20 t = true)).card = 10 ∧
    (∀ t : CompactSimpleFamilyTag20,
      (isCyclicSCTag20 t = false ∧ isQuotientTag20 t = false) ↔ t = .spinDeven) ∧
    (∀ t : CompactSimpleFamilyTag20,
      ¬ (isCyclicSCTag20 t = true ∧ isQuotientTag20 t = true)) ∧
    (∀ F : CompactSimpleGaugeFamily,
      (isCyclicSCTag20 F.tag = true → F.pi1Order = 1) ∧
      ((∃ k hk, F = .spinDeven k hk) ↔ F.tag = .spinDeven) ∧
      (F.tag = .spinDeven → F.pi1Order = 1 ∧ F.centerOrder = 4) ∧
      (isQuotientTag20 F.tag = true ↔ 2 ≤ F.pi1Order) ∧
      (isCyclicSCTag20 F.tag = true ∨ (∃ k hk, F = .spinDeven k hk) ∨ 2 ≤ F.pi1Order)) := by
  have hquot := card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two
  refine ⟨(by decide), (by decide), hquot.1, (fun t ↦ by cases t <;> decide),
    (fun t ↦ by cases t <;> decide), fun F ↦ ?_⟩
  have hqF := hquot.2.2 F
  cases F with
  | suSC _ _ =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | suQuot _ m _ hm2 _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr hm2)⟩
  | spinOdd _ _ =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | soOdd _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | sp _ _ =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | psp _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | spinDodd _ _ =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | soDodd _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | psoDodd _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | spinDeven k hk =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun _ ↦ rfl), (fun _ ↦ ⟨k, hk, rfl⟩)⟩,
        (fun _ ↦ ⟨rfl, rfl⟩), hqF, Or.inr (Or.inl ⟨k, hk, rfl⟩)⟩
  | soDeven _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | ssDeven _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | psoDeven _ _ =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (hqF.mp rfl))⟩
  | g2 =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | f4 =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | e6Sc =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | e6Ad =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (by decide))⟩
  | e7Sc =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩
  | e7Ad =>
      exact ⟨(fun h ↦ by cases h), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inr (Or.inr (by decide))⟩
  | e8 =>
      exact ⟨(fun _ ↦ rfl), ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩,
        (fun h ↦ by cases h), hqF, Or.inl rfl⟩

/-!
## Section 2 (`L3AM1b`): Bijective Cover Pullback of `FaithfulGaugeCarrier`, Unconditional
`hlayer3A_transfer` on Simply-Connected Faithful & All 9 Cyclic-Center Families, and `Spin(4k)`
-/

/-- Pulls back a CP-9 `FaithfulGaugeCarrier G d` across any continuous bijective group homomorphism
    `π_G : G_sc →* G` (specifically `univProjOntoGroup L : UnivCover L →* G` when
    `[SimplyConnectedSpace G]` holds), preserving `lieAlg`, `c_R`, and `wilsonPlaq ∘ π_G`
    definitionally. Injectivity in `hπG_bij` is essential: a non-injective central cover has
    `1 ≠ z ∈ π_G.ker` mapped to `I_d`, violating `faithful`. -/
def pullbackFaithfulCarrierOfBijective
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_bij : Function.Bijective π_G) :
    FaithfulGaugeCarrier G_sc d where
  rep := pullbackContUnitaryRep π_G hπG_cont F.rep
  two_le_dim := F.two_le_dim
  faithful := F.faithful.comp hπG_bij.1
  not_mul_comm := fun hcomm ↦ F.not_mul_comm fun a b ↦ by
    obtain ⟨ua, rfl⟩ := hπG_bij.2 a
    obtain ⟨ub, rfl⟩ := hπG_bij.2 b
    rw [← map_mul, hcomm ua ub, map_mul]
  invForm := F.invForm
  hForm_pos := F.hForm_pos
  hForm_inv := fun g u v ↦ F.hForm_inv (π_G g) u v
  lieAlg := F.lieAlg
  hLie_skew := F.hLie_skew
  hLie_brack := F.hLie_brack
  hLie_exp := fun X hX t ↦ by
    obtain ⟨g, hg⟩ := F.hLie_exp X hX t
    obtain ⟨u, rfl⟩ := hπG_bij.2 g
    exact ⟨u, hg⟩
  hLie_maximal := fun X hX hexp ↦ F.hLie_maximal X hX fun t ↦ by
    obtain ⟨u, hu⟩ := hexp t
    exact ⟨π_G u, hu⟩
  hLie_dim := F.hLie_dim
  c_R := F.c_R
  hc_R_pos := F.hc_R_pos
  hKilling_prop := F.hKilling_prop

/-- Exact definitional identities for `pullbackFaithfulCarrierOfBijective`. -/
theorem pullbackFaithfulCarrierOfBijective_laws
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_bij : Function.Bijective π_G) :
    let F_sc := pullbackFaithfulCarrierOfBijective F π_G hπG_cont hπG_bij
    (∀ u : G_sc, F_sc.rep.ρ u = F.rep.ρ (π_G u)) ∧
    (∀ u : G_sc, F_sc.wilsonPlaq u = F.wilsonPlaq (π_G u)) ∧
    F_sc.c_R = F.c_R := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ ?_, rfl⟩
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rfl

/-- **`L3AM1b-1` (`simplyConnected_faithful_layer3A_unconditional` — zero open hypotheses):**
    For **every** `[SimplyConnectedSpace G]` compact connected simple Lie group `(G, L)` whose
    carrier representation is faithful (`hfaith : Function.Injective L.carrier.rep.ρ`, holding
    unconditionally in `HEAD` for `SU2Group`, `SUNGroup N` for all `N ≥ 2`, and `SpGroup 1`):
    1. `(univProjOntoGroup L).ker = ⊥` and `Function.Bijective (univProjOntoGroup L)`;
    2. Both at `π_G = MonoidHom.id G` (`F_id = FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith`)
       and on the universal cover `(UnivCover L, univProjOntoGroup L)` (`F_univ`),
       `killingCouplingRatio = 1`, `killingAmplitudeRatio = 1`, `hasenfratzOneLoopShift = 0`, and
       `J2`'s `hlayer3A_transfer` at `Δβ_1loop = 0` holds **unconditionally** (`0` open hypotheses)
       with `r_UV_3A = 1` and `ε_seq = fun _ ↦ 0`. -/
theorem simplyConnected_faithful_layer3A_unconditional
    {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    let F_id := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
    let honto_c : Continuous (carrierOnto L) :=
      Continuous.subtype_mk (continuous_repToUnitaryHom L.carrier.rep) _
    let honto_s : Function.Surjective (carrierOnto L) :=
      (repToUnitaryHom L.carrier.rep).rangeRestrict_surjective
    let honto_f : ((carrierOnto L).ker : Set G).Finite := by
      have hbot : (carrierOnto L).ker = ⊥ := by
        rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
        exact hfaith (by
          have h1 : ((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 1 :=
            congrArg (fun x : carrierRange L ↦ (x.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
              (MonoidHom.mem_ker.mp hg)
          exact h1.trans L.carrier.rep.ρ_one.symm)
      rw [hbot]; exact Set.finite_singleton 1
    (univProjOntoGroup L).ker = ⊥ ∧
    ∃ hbij : Function.Bijective (univProjOntoGroup L),
      let F_univ := pullbackFaithfulCarrierOfBijective F_id (univProjOntoGroup L)
        (continuous_univProjOntoGroup L) hbij
      killingCouplingRatio F_id L = 1 ∧
      killingAmplitudeRatio F_id L = 1 ∧
      hasenfratzOneLoopShift F_id L (carrierOnto L) honto_c honto_s honto_f = 0 ∧
      killingCouplingRatio F_univ L = 1 ∧
      killingAmplitudeRatio F_univ L = 1 ∧
      hasenfratzOneLoopShift F_univ L (univProj L) (continuous_univProj L)
        (surjective_univProj L) (finite_univProj_ker L) = 0 ∧
      (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G F_id.wilsonPlaq
            (killingCouplingRatio F_id L * twoLoopBetaSchedule G L β_cross δβ m + 0)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G L β_cross δβ m
              let β_sc := killingCouplingRatio F_id L * β_G + 0
              let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_id L *
                canonicalCubeScale F_id.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_id.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_id Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
      (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D (UnivCover L) F_univ.wilsonPlaq
            (killingCouplingRatio F_univ L * twoLoopBetaSchedule G L β_cross δβ m + 0)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G L β_cross δβ m
              let β_sc := killingCouplingRatio F_univ L * β_G + 0
              let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_univ L *
                canonicalCubeScale F_univ.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_univ.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_univ Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) := by
  intro F_id honto_c honto_s honto_f
  have hbot : (univProjOntoGroup L).ker = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_bot]
    by_contra hzne
    have hnot := not_simplyConnectedSpace_of_nontrivial_centralCover
      (univCoverIsCompactConnectedSimpleLieGroup L) (univProjOntoGroup L)
      (continuous_univProjOntoGroup L) (surjective_univProjOntoGroup L)
      (univProjOntoGroup_ker_le_center L) ⟨z, hzne, MonoidHom.mem_ker.mp hz⟩
    exact hnot ‹SimplyConnectedSpace G›
  have hinj : Function.Injective (univProjOntoGroup L) := fun a b hab ↦
    mul_inv_eq_one.mp (Subgroup.mem_bot.mp
      (hbot ▸ MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hab, mul_inv_cancel])))
  have hbij : Function.Bijective (univProjOntoGroup L) := ⟨hinj, surjective_univProjOntoGroup L⟩
  refine ⟨hbot, hbij, ?_⟩
  let F_univ := pullbackFaithfulCarrierOfBijective F_id (univProjOntoGroup L)
    (continuous_univProjOntoGroup L) hbij
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hrK_id : killingCouplingRatio F_id L = 1 := by
    unfold killingCouplingRatio
    exact div_self hk_pos.ne'
  have hamp_id : killingAmplitudeRatio F_id L = 1 := by
    unfold killingAmplitudeRatio
    exact div_self (mul_pos hd_pos (pow_pos hk_pos 2)).ne'
  have hshift_id : hasenfratzOneLoopShift F_id L (carrierOnto L) honto_c honto_s honto_f = 0 :=
    (hasenfratzOneLoopShift_eq_zero_of_self_pullback L F_id (carrierOnto L)
      honto_c honto_s honto_f (fun _ ↦ rfl)).2
  have hlaws_u := pullbackFaithfulCarrierOfBijective_laws F_id (univProjOntoGroup L)
    (continuous_univProjOntoGroup L) hbij
  have hrK_u : killingCouplingRatio F_univ L = 1 := by
    unfold killingCouplingRatio
    rw [hlaws_u.2.2]
    exact div_self hk_pos.ne'
  have hamp_u : killingAmplitudeRatio F_univ L = 1 := by
    unfold killingAmplitudeRatio
    rw [hlaws_u.2.2]
    exact div_self (mul_pos hd_pos (pow_pos hk_pos 2)).ne'
  have hshift_u : hasenfratzOneLoopShift F_univ L (univProj L) (continuous_univProj L)
      (surjective_univProj L) (finite_univProj_ker L) = 0 := by
    refine (hasenfratzOneLoopShift_eq_zero_of_self_pullback L F_univ (univProj L)
      (continuous_univProj L) (surjective_univProj L) (finite_univProj_ker L) fun u ↦ ?_).2
    have hcomp := (DFunLike.congr_fun (carrierOnto_comp_univProjOntoGroup L) u).symm
    rw [hcomp]
    exact hlaws_u.1 u
  refine ⟨hrK_id, hamp_id, hshift_id, hrK_u, hamp_u, hshift_u, ?_, ?_⟩
  · intro ℓ_conf M₁ _ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold
    exact hlayer3A_transfer_of_faithful_pullback_unconditional L F_id (MonoidHom.id G)
      continuous_id Function.surjective_id (fun _ ↦ rfl) rfl
      ℓ_conf hβc hδ_lo hδ_zero K hK_top hcold
  · intro ℓ_conf M₁ _ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold
    exact hlayer3A_transfer_of_faithful_pullback_unconditional L F_univ (univProjOntoGroup L)
      (continuous_univProjOntoGroup L) (surjective_univProjOntoGroup L)
      hlaws_u.2.1 hlaws_u.2.2 ℓ_conf hβc hδ_lo hδ_zero K hK_top hcold

private lemma exists_faithful_realization_of_cyclicSCTag20
    (F : CompactSimpleGaugeFamily) (hcyc : isCyclicSCTag20 F.tag = true) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      Function.Injective L_F.carrier.rep.ρ := by
  cases F with
  | suSC r hr =>
      exact ⟨SUNGroup (r + 1), inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        sunIsCompactConnectedSimpleLieGroup (r + 1) (by omega),
        (by simp [sunIsCompactConnectedSimpleLieGroup, sunCentralQuotientDatum,
          CompactSimpleGaugeFamily.toCentralQuotientDatum, CompactSimpleGaugeFamily.rootType,
          CompactSimpleGaugeFamily.pi1Order, CompactSimpleGaugeFamily.centerOrder]),
        (sunFaithfulGaugeCarrier (r + 1) (by omega)).faithful⟩
  | spinOdd r hr =>
      exact ⟨SpinOddGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spinOddIsCompactConnectedSimpleLieGroup r hr, rfl,
        (spinOddFaithfulGaugeCarrier r hr).faithful⟩
  | sp r hr =>
      exact ⟨SpGroup r, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spIsCompactConnectedSimpleLieGroup r hr, rfl,
        (spFaithfulGaugeCarrier r hr).faithful⟩
  | spinDodd k hk =>
      exact ⟨Spin4k2Group k, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        spin4k2IsCompactConnectedSimpleLieGroup k hk, rfl,
        (spin4k2FaithfulGaugeCarrier k hk).faithful⟩
  | g2 =>
      exact ⟨Aperanton.AdjointCompactSimpleGroup4D.G2CompactGroup,
        inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        g2IsCompactConnectedSimpleLieGroup, rfl, g2FaithfulGaugeCarrier.faithful⟩
  | f4 =>
      exact ⟨Aperanton.AdjointCompactSimpleGroup4D.F4CompactGroup,
        inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        f4IsCompactConnectedSimpleLieGroup, rfl, f4FaithfulGaugeCarrier.faithful⟩
  | e6Sc =>
      exact ⟨E6ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        e6ScIsCompactConnectedSimpleLieGroup, rfl, e6ScFaithfulGaugeCarrier.faithful⟩
  | e7Sc =>
      exact ⟨E7ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        e7ScIsCompactConnectedSimpleLieGroup, rfl, e7ScFaithfulGaugeCarrier.faithful⟩
  | e8 =>
      exact ⟨E8CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance,
        e8IsCompactConnectedSimpleLieGroup, rfl, e8FaithfulGaugeCarrier.faithful⟩
  | suQuot _ _ _ _ _ => cases hcyc
  | soOdd _ _ => cases hcyc
  | psp _ _ => cases hcyc
  | soDodd _ _ => cases hcyc
  | psoDodd _ _ => cases hcyc
  | spinDeven _ _ => cases hcyc
  | soDeven _ _ => cases hcyc
  | ssDeven _ _ => cases hcyc
  | psoDeven _ _ => cases hcyc
  | e6Ad => cases hcyc
  | e7Ad => cases hcyc

/-- **`L3AM1b-2` (`nineCyclicSC_families_layer3A_unconditional` — zero open hypotheses):**
    Across **every** one of the `9` cyclic-center simply-connected families
    `F : CompactSimpleGaugeFamily` (`isCyclicSCTag20 F.tag = true`: `SU(r+1)`, `Spin(2r+1)`,
    `Sp(r)`, `Spin(4k+2)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`), realizes `(G_F, L_F)` with faithful
    `F_sc = FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith` (`d_sc = L_F.repDim`) and proves:
    1. `killingCouplingRatio F_sc L_F = 1`, `killingAmplitudeRatio F_sc L_F = 1`, and
       `hasenfratzOneLoopShift = 0`;
    2. `J2`'s exact `hlayer3A_transfer` at `π_G = MonoidHom.id G_F`, `Δβ_1loop = 0` holds
       **unconditionally (`0` open hypotheses)** with `r_UV_3A = 1` and `ε_seq = fun _ ↦ 0`. -/
theorem nineCyclicSC_families_layer3A_unconditional
    (F : CompactSimpleGaugeFamily) (hcyc : isCyclicSCTag20 F.tag = true) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (hfaith : Function.Injective L_F.carrier.rep.ρ)
      (honto_c : Continuous (carrierOnto L_F))
      (honto_s : Function.Surjective (carrierOnto L_F))
      (honto_f : ((carrierOnto L_F).ker : Set G_F).Finite),
      let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      killingCouplingRatio F_sc L_F = 1 ∧
      killingAmplitudeRatio F_sc L_F = 1 ∧
      hasenfratzOneLoopShift F_sc L_F (carrierOnto L_F) honto_c honto_s honto_f = 0 ∧
      (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_F F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G_F L_F β_cross δβ m
              let β_sc := killingCouplingRatio F_sc L_F * β_G + 0
              let Z_G := canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_sc L_F *
                canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L_F.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L_F.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hq, hfaith⟩ :=
    exists_faithful_realization_of_cyclicSCTag20 F hcyc
  let _ := i1; let _ := i2; let _ := i3; let _ := i4
  let _ := i5; let _ := i6; let _ := i7; let _ := i8
  let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith
  have honto_c : Continuous (carrierOnto L_F) :=
    Continuous.subtype_mk (continuous_repToUnitaryHom L_F.carrier.rep) _
  have honto_s : Function.Surjective (carrierOnto L_F) :=
    (repToUnitaryHom L_F.carrier.rep).rangeRestrict_surjective
  have honto_f : ((carrierOnto L_F).ker : Set G_F).Finite := by
    have hbot : (carrierOnto L_F).ker = ⊥ := by
      rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
      exact hfaith (by
        have h1 : ((carrierOnto L_F g).1 : Matrix (Fin L_F.repDim) (Fin L_F.repDim) ℂ) = 1 :=
          congrArg (fun x : carrierRange L_F ↦ (x.1 : Matrix (Fin L_F.repDim) (Fin L_F.repDim) ℂ))
            (MonoidHom.mem_ker.mp hg)
        exact h1.trans L_F.carrier.rep.ρ_one.symm)
    rw [hbot]; exact Set.finite_singleton 1
  have hk_pos : 0 < killingRatio L_F := killingRatio_pos L_F
  have hd_pos : (0 : ℝ) < (L_F.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L_F.hrepDim)
  have hrK : killingCouplingRatio F_sc L_F = 1 := by
    unfold killingCouplingRatio
    exact div_self hk_pos.ne'
  have hamp : killingAmplitudeRatio F_sc L_F = 1 := by
    unfold killingAmplitudeRatio
    exact div_self (mul_pos hd_pos (pow_pos hk_pos 2)).ne'
  have hshift : hasenfratzOneLoopShift F_sc L_F (carrierOnto L_F) honto_c honto_s honto_f = 0 :=
    (hasenfratzOneLoopShift_eq_zero_of_self_pullback L_F F_sc (carrierOnto L_F)
      honto_c honto_s honto_f (fun _ ↦ rfl)).2
  refine ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, honto_c, honto_s, honto_f,
    hq, hrK, hamp, hshift, fun ℓ_conf {M₁} _ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_faithful_pullback_unconditional L_F F_sc (MonoidHom.id G_F)
        continuous_id Function.surjective_id (fun _ ↦ rfl) rfl
        ℓ_conf hβc hδ_lo hδ_zero K hK_top hcold⟩

/-- **`L3AM1b-3` (`spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero` — zero open hypotheses):**
    On the `10`th simply-connected family `Spin(4k)` (`2 ≤ k`, `Z(Spin(4k)) ≅ ℤ₂ × ℤ₂`,
    `L_sp = spin4kIsCompactConnectedSimpleLieGroup k hk` chiral `S_+` of dimension `2^(2k-1)`,
    `F_dir = spin4kDiracFaithfulCarrier k hk` faithful Dirac `S_+ ⊕ S_-` of dimension `2^(2k)`):
    1. `killingRatio L_sp = 2 * F_dir.c_R`, `killingCouplingRatio F_dir L_sp = 1 / 2 ≠ 1`, and
       `killingAmplitudeRatio F_dir L_sp = 1 / 2 ≠ 1` (proving why unit ratios fail on `Spin(4k)`
       against `L_sp.carrier`);
    2. `(MonoidHom.id (Spin4kGroup k)).ker = ⊥`, `sheetTamedCoverPlaq = L_sp.carrier.wilsonPlaq`,
       and Bridge I vanishes identically (`0 = 0`) at every `(β, α, Z_G, M, a, n, y)`, while
       `F_dir` has exact self-identity `|siteCorr F_dir - siteCorr F_dir| = 0`. -/
theorem spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero (k : ℕ) (hk : 2 ≤ k) :
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
    let F_dir := spin4kDiracFaithfulCarrier k hk
    let idSp := MonoidHom.id (Spin4kGroup k)
    let iFinId : Fintype idSp.ker :=
      (Set.Finite.subset (s := (idSp.ker : Set (Spin4kGroup k)))
        (Set.finite_singleton 1) fun _ hz ↦ Set.mem_singleton_iff.mpr hz).fintype
    killingRatio L_sp = 2 * F_dir.c_R ∧
    killingCouplingRatio F_dir L_sp = 1 / 2 ∧
    killingCouplingRatio F_dir L_sp ≠ 1 ∧
    killingAmplitudeRatio F_dir L_sp = 1 / 2 ∧
    killingAmplitudeRatio F_dir L_sp ≠ 1 ∧
    idSp.ker = ⊥ ∧
    (∀ (β α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      let s_tamed := @sheetTamedCoverPlaq (Spin4kGroup k) (Spin4kGroup k) _ _ _ (2 ^ (2 * k))
        F_dir idSp iFinId L_sp.carrier.wilsonPlaq β α
      let φ_tamed : Site4D (cube4 M) → (Link4D (cube4 M) → Spin4kGroup k) → ℝ :=
        aff Z_G (fieldMean s_tamed β (cube4 M) (plaqCubeCellField L_sp.carrier.wilsonPlaq))
          (plaqCubeCellField L_sp.carrier.wilsonPlaq)
      |siteCorr L_sp.carrier.wilsonPlaq β (cube4 M) a
          (rescaledCubeField L_sp.carrier Z_G β (cube4 M)) n y -
        siteCorr s_tamed β (cube4 M) a φ_tamed n y| = 0 ∧
      |siteCorr F_dir.wilsonPlaq β (cube4 M) a
          (faithfulRescaledCubeField F_dir Z_G β (cube4 M)) n y -
        siteCorr F_dir.wilsonPlaq β (cube4 M) a
          (faithfulRescaledCubeField F_dir Z_G β (cube4 M)) n y| = 0) := by
  intro L_sp F_dir idSp iFinId
  have hfts := spin4k_killingRatio_eq_two_mul_dirac_and_slope_half k hk
  have hk_eq : killingRatio L_sp = 2 * F_dir.c_R := hfts.1
  have hrK_half : killingCouplingRatio F_dir L_sp = 1 / 2 := hfts.2.1
  have hamp_half : killingAmplitudeRatio F_dir L_sp = 1 / 2 := by
    have hcR_pos : 0 < F_dir.c_R := F_dir.hc_R_pos
    have hrep_eq : L_sp.repDim = 2 ^ (2 * k - 1) := rfl
    have hpow : ((2 ^ (2 * k) : ℕ) : ℝ) = 2 * ((2 ^ (2 * k - 1) : ℕ) : ℝ) := by
      have hk_split : 2 * k = (2 * k - 1) + 1 := by omega
      rw [hk_split, pow_succ']
      push_cast
      ring
    have hd_pos : (0 : ℝ) < ((2 ^ (2 * k - 1) : ℕ) : ℝ) := by positivity
    unfold killingAmplitudeRatio
    rw [hrep_eq, hk_eq, hpow]
    field_simp [hcR_pos.ne', hd_pos.ne']
  have hker_bot : idSp.ker = ⊥ := MonoidHom.ker_id
  have htriv : ∀ z : idSp.ker, z = 1 := fun z ↦
    Subtype.ext (Subgroup.mem_bot.mp (hker_bot ▸ z.2))
  have hzero := @piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero (Spin4kGroup k) (Spin4kGroup k)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2 ^ (2 * k)) F_dir L_sp idSp
    continuous_id Measure.map_id iFinId htriv
  refine ⟨hk_eq, hrK_half, (by rw [hrK_half]; norm_num),
    hamp_half, (by rw [hamp_half]; norm_num), hker_bot,
    fun β α Z_G M iM a n y ↦ ?_⟩
  have : NeZero M := iM
  refine ⟨?_, (by rw [sub_self, abs_zero])⟩
  have heq := hzero.2.2 β α Z_G M a n y
  dsimp only at heq ⊢
  have hcomp_id : L_sp.carrier.wilsonPlaq ∘ idSp = L_sp.carrier.wilsonPlaq := rfl
  rw [hcomp_id] at heq
  rw [heq, sub_self, abs_zero]

/-!
## Section 3 (`L3AM1c`): Unconditional Measurability & Closed-Form Sup-Norms, Minimal Good-Event
Bundle `MinimalLayer3AGoodEventHyp`, and Explicit `hasenfratzOneLoopShift` `hlayer3A_transfer` Weld
-/

/-- Explicit closed-form compact-group sup-norm bound on `bridgeIIPlaqActionDiff`:
    `|β_G| * repDim + 2 * |α| * d_sc + |ker π_G| + |β_sc| * d_sc ≥ 0` across all couplings and
    center-sheet stiffnesses `(β_G, α, β_sc : ℝ)`. -/
def bridgeIIPlaqSupBound (d_sc repDim cardKer : ℕ) (β_G α β_sc : ℝ) : ℝ :=
  |β_G| * (repDim : ℝ) + 2 * |α| * (d_sc : ℝ) + (cardKer : ℝ) + |β_sc| * (d_sc : ℝ)

/-- **`L3AM1c-1` (`sheetTamed_and_bridgeII_measurable_and_sup_bounds` — zero open hypotheses):**
    Discharges all measurability (`AEStronglyMeasurable`) and sup-norm (`|·| ≤ B`) preconditions of
    `QCCD3c` (`goodEvent_duhamelActionCovPair_split_le`) and `NTCB3b`
    (`duhamelCov_shell_of_goodEvent_and_badTail`) unconditionally on `cube4 M`:
    1. `Continuous s_tamed` and
       `|Real.log (sheetWeight F_sc π_G α u)| ≤ 2 * |α| * d_sc + |π_G.ker|`;
    2. `|bridgeIIPlaqActionDiff ... u| ≤ bridgeIIPlaqSupBound d_sc L.repDim |π_G.ker| β_G α β_sc`;
    3. `|Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U| ≤ |Z_G|`;
    4. `|∏ i : Fin n, φ_tamed (x_y i) U| ≤ (2 * |Z_G|) ^ n`, together with `AEStronglyMeasurable`
       and explicit action sup-norm bounds for `wilsonAction4D F_sc.wilsonPlaq β_sc` and
       `wilsonAction4D s_tamed β_G`. -/
theorem sheetTamed_and_bridgeII_measurable_and_sup_bounds
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) [Fintype π_G.ker]
    (β_G α β_sc Z_G : ℝ) {M : ℕ} [NeZero M] :
    let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
    let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
    let φ_tamed : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
      aff Z_G (fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull))
        (plaqCubeCellField s_pull)
    let B_Y : ℝ := bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_G α β_sc
    let B₀ : ℝ := (Fintype.card (Plaquette4D (cube4 M)) : ℝ) * (|β_sc| * (d_sc : ℝ))
    let B₁ : ℝ := (Fintype.card (Plaquette4D (cube4 M)) : ℝ) *
      (|β_G| * (L.repDim : ℝ) + (|β_G|⁻¹ + 1) *
        (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)))
    0 ≤ B_Y ∧
    Continuous s_tamed ∧
    (∀ u : G_sc, |Real.log (sheetWeight F_sc π_G α u)| ≤
      2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) ∧
    (∀ u : G_sc,
      |bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u| ≤ B_Y) ∧
    AEStronglyMeasurable (wilsonAction4D F_sc.wilsonPlaq β_sc) (linkHaar4D G_sc (cube4 M)) ∧
    AEStronglyMeasurable (wilsonAction4D s_tamed β_G) (linkHaar4D G_sc (cube4 M)) ∧
    (∀ U : Link4D (cube4 M) → G_sc, |wilsonAction4D F_sc.wilsonPlaq β_sc U| ≤ B₀) ∧
    (∀ U : Link4D (cube4 M) → G_sc, |wilsonAction4D s_tamed β_G U| ≤ B₁) ∧
    AEStronglyMeasurable (fun U : Link4D (cube4 M) → G_sc ↦ Z_G * plaqCubeCellField s_pull 0 U)
      (linkHaar4D G_sc (cube4 M)) ∧
    (∀ U : Link4D (cube4 M) → G_sc, |Z_G * plaqCubeCellField s_pull 0 U| ≤ |Z_G|) ∧
    (∀ p : Plaquette4D (cube4 M),
      AEStronglyMeasurable (fun U : Link4D (cube4 M) → G_sc ↦
        bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
          (plaquetteHolonomy4D U p)) (linkHaar4D G_sc (cube4 M))) ∧
    (∀ {n : ℕ} (x_y : Fin n → Site4D (cube4 M)),
      AEStronglyMeasurable (fun U : Link4D (cube4 M) → G_sc ↦ ∏ i : Fin n, φ_tamed (x_y i) U)
        (linkHaar4D G_sc (cube4 M)) ∧
      ∀ U : Link4D (cube4 M) → G_sc,
        |∏ i : Fin n, φ_tamed (x_y i) U| ≤ (2 * |Z_G|) ^ n) := by
  intro s_pull s_tamed φ_tamed B_Y B₀ B₁
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsF_abs : ∀ v : G_sc, |F_sc.wilsonPlaq v| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1
  have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hsG_1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) :=
    Aperanton.Peristrophe.wilsonPlaq_one L.carrier
  have hsP_abs : ∀ v : G_sc, |s_pull v| ≤ (L.repDim : ℝ) := fun v ↦ by
    dsimp only [s_pull, Function.comp_apply]
    rw [← hsG_1]
    exact abs_wilsonPlaq_le L.carrier (π_G v)
  have hBY_nn : 0 ≤ B_Y := by
    dsimp only [B_Y, bridgeIIPlaqSupBound]
    positivity
  have hsw_pos : ∀ u : G_sc, 0 < sheetWeight F_sc π_G α u := fun u ↦
    div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩)
  have hsw_cont : Continuous (sheetWeight F_sc π_G α) := by
    have hnum : Continuous (fun u : G_sc ↦ Real.exp (α * F_sc.wilsonPlaq u)) :=
      Real.continuous_exp.comp (continuous_const.mul hsF_cont)
    have hden : Continuous (fun u : G_sc ↦
        ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u))) :=
      continuous_finsetSum Finset.univ fun z' _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (hsF_cont.comp (continuous_const.mul continuous_id)))
    exact hnum.div hden fun _ ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π_G.ker), Finset.mem_univ 1⟩).ne'
  have hlog_cont : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π_G α u)) :=
    Real.continuousOn_log.comp_continuous hsw_cont fun u ↦ (hsw_pos u).ne'
  have hs_tamed_cont : Continuous s_tamed := by
    dsimp only [s_tamed]
    unfold sheetTamedCoverPlaq
    exact hsP_cont.add (continuous_const.mul hlog_cont)
  have hlog_le : ∀ u : G_sc, |Real.log (sheetWeight F_sc π_G α u)| ≤
      2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ) := fun u ↦ by
    have hmul_abs : ∀ v : G_sc, |α * F_sc.wilsonPlaq v| ≤ |α| * (d_sc : ℝ) := fun v ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hsF_abs v) (abs_nonneg α)
    set N_u := Real.exp (α * F_sc.wilsonPlaq u)
    set D_u := ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u))
    have hNu_pos : 0 < N_u := Real.exp_pos _
    have hNu_le_Du : N_u ≤ D_u := by
      have h1 := Finset.single_le_sum (f := fun z' : π_G.ker ↦
        Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (1 : π_G.ker))
      simpa only [Subgroup.coe_one, inv_one, one_mul] using h1
    have hDu_pos : 0 < D_u := lt_of_lt_of_le hNu_pos hNu_le_Du
    have hsw_le1 : sheetWeight F_sc π_G α u ≤ 1 := (div_le_one hDu_pos).mpr hNu_le_Du
    have hlog_np : Real.log (sheetWeight F_sc π_G α u) ≤ 0 :=
      Real.log_nonpos (hsw_pos u).le hsw_le1
    have hNu_ge : Real.exp (-(|α| * (d_sc : ℝ))) ≤ N_u :=
      Real.exp_le_exp.mpr (abs_le.mp (hmul_abs u)).1
    have hcard_exp : (Fintype.card π_G.ker : ℝ) ≤ Real.exp (Fintype.card π_G.ker : ℝ) :=
      le_trans (by linarith) (Real.add_one_le_exp (Fintype.card π_G.ker : ℝ))
    have hDu_le : D_u ≤ Real.exp ((Fintype.card π_G.ker : ℝ) + |α| * (d_sc : ℝ)) := by
      calc D_u ≤ ∑ _z' : π_G.ker, Real.exp (|α| * (d_sc : ℝ)) :=
            Finset.sum_le_sum fun z' _ ↦
              Real.exp_le_exp.mpr (abs_le.mp (hmul_abs (z'.1⁻¹ * u))).2
        _ = (Fintype.card π_G.ker : ℝ) * Real.exp (|α| * (d_sc : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Real.exp (Fintype.card π_G.ker : ℝ) * Real.exp (|α| * (d_sc : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
        _ = Real.exp ((Fintype.card π_G.ker : ℝ) + |α| * (d_sc : ℝ)) :=
            (Real.exp_add _ _).symm
    have hsw_ge : Real.exp (-(2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ))) ≤
        sheetWeight F_sc π_G α u := by
      have hexp_eq : Real.exp (-(2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ))) =
          Real.exp (-(|α| * (d_sc : ℝ))) /
            Real.exp ((Fintype.card π_G.ker : ℝ) + |α| * (d_sc : ℝ)) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [hexp_eq]
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hDu_pos hDu_le).trans
        (div_le_div_of_nonneg_right hNu_ge hDu_pos.le)
    have hlog_ge : -(2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) ≤
        Real.log (sheetWeight F_sc π_G α u) := by
      have h := Real.log_le_log (Real.exp_pos _) hsw_ge
      rwa [Real.log_exp] at h
    rw [abs_of_nonpos hlog_np]
    linarith
  have hβ_tamed_le : ∀ u : G_sc,
      |β_G * s_tamed u| ≤
        |β_G| * (L.repDim : ℝ) + 2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ) := fun u ↦ by
    have hmul_eq : β_G * s_tamed u =
        β_G * s_pull u + (β_G * β_G⁻¹) * Real.log (sheetWeight F_sc π_G α u) := by
      dsimp only [s_tamed, s_pull, Function.comp_apply]
      unfold sheetTamedCoverPlaq
      ring
    have hinv_le1 : |β_G * β_G⁻¹| ≤ 1 := by
      by_cases h0 : β_G = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0, abs_one]
    rw [hmul_eq]
    calc |β_G * s_pull u + (β_G * β_G⁻¹) * Real.log (sheetWeight F_sc π_G α u)|
        ≤ |β_G * s_pull u| + |(β_G * β_G⁻¹) * Real.log (sheetWeight F_sc π_G α u)| :=
          abs_add_le _ _
      _ = |β_G| * |s_pull u| + |β_G * β_G⁻¹| * |Real.log (sheetWeight F_sc π_G α u)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |β_G| * (L.repDim : ℝ) +
            1 * (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsP_abs u) (abs_nonneg β_G))
            (mul_le_mul hinv_le1 (hlog_le u) (abs_nonneg _) zero_le_one)
      _ = |β_G| * (L.repDim : ℝ) + 2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ) := by ring
  have hY_le : ∀ u : G_sc,
      |bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u| ≤ B_Y := fun u ↦ by
    unfold bridgeIIPlaqActionDiff
    calc |β_G * s_tamed u - β_sc * F_sc.wilsonPlaq u|
        ≤ |β_G * s_tamed u| + |β_sc * F_sc.wilsonPlaq u| := abs_sub _ _
      _ ≤ (|β_G| * (L.repDim : ℝ) + 2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) +
            |β_sc| * (d_sc : ℝ) := by
          refine add_le_add (hβ_tamed_le u) ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hsF_abs u) (abs_nonneg β_sc)
      _ = B_Y := rfl
  have hA₀_cont : Continuous (wilsonAction4D F_sc.wilsonPlaq β_sc :
      (Link4D (cube4 M) → G_sc) → ℝ) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc p))
  have hA₁_cont : Continuous (wilsonAction4D s_tamed β_G :
      (Link4D (cube4 M) → G_sc) → ℝ) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      hs_tamed_cont.comp (continuous_plaquetteHolonomy4D G_sc p))
  have hA₀_b : ∀ U : Link4D (cube4 M) → G_sc, |wilsonAction4D F_sc.wilsonPlaq β_sc U| ≤ B₀ :=
    fun U ↦ by
      unfold wilsonAction4D
      rw [abs_mul]
      calc |β_sc| * |∑ p : Plaquette4D (cube4 M), F_sc.wilsonPlaq (plaquetteHolonomy4D U p)|
          ≤ |β_sc| * ∑ p : Plaquette4D (cube4 M), |F_sc.wilsonPlaq (plaquetteHolonomy4D U p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β_sc)
        _ ≤ |β_sc| * ∑ _p : Plaquette4D (cube4 M), (d_sc : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hsF_abs _) (abs_nonneg β_sc)
        _ = B₀ := by
            dsimp only [B₀]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hA₁_b : ∀ U : Link4D (cube4 M) → G_sc, |wilsonAction4D s_tamed β_G U| ≤ B₁ := fun U ↦ by
    unfold wilsonAction4D
    have hpt_st : ∀ u : G_sc, |s_tamed u| ≤
        (L.repDim : ℝ) + |β_G|⁻¹ * (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) :=
      fun u ↦ by
        dsimp only [s_tamed]
        unfold sheetTamedCoverPlaq
        calc |s_pull u + β_G⁻¹ * Real.log (sheetWeight F_sc π_G α u)|
            ≤ |s_pull u| + |β_G⁻¹ * Real.log (sheetWeight F_sc π_G α u)| := abs_add_le _ _
          _ ≤ (L.repDim : ℝ) + |β_G|⁻¹ * (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) := by
              rw [abs_mul, abs_inv]
              exact add_le_add (hsP_abs u)
                (mul_le_mul_of_nonneg_left (hlog_le u) (inv_nonneg.mpr (abs_nonneg β_G)))
    have hβ_prod : |β_G| * ((L.repDim : ℝ) +
        |β_G|⁻¹ * (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ))) ≤
        |β_G| * (L.repDim : ℝ) + (|β_G|⁻¹ + 1) *
          (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)) := by
      have h1 : |β_G| * |β_G|⁻¹ ≤ 1 := by
        by_cases h0 : β_G = 0
        · simp [h0]
        · rw [mul_inv_cancel₀ (abs_ne_zero.mpr h0)]
      have hK_nn : 0 ≤ 2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ) := by positivity
      have hinv_nn : 0 ≤ |β_G|⁻¹ := inv_nonneg.mpr (abs_nonneg β_G)
      nlinarith
    rw [abs_mul]
    calc |β_G| * |∑ p : Plaquette4D (cube4 M), s_tamed (plaquetteHolonomy4D U p)|
        ≤ |β_G| * ∑ p : Plaquette4D (cube4 M), |s_tamed (plaquetteHolonomy4D U p)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β_G)
      _ ≤ |β_G| * ∑ _p : Plaquette4D (cube4 M),
            ((L.repDim : ℝ) +
              |β_G|⁻¹ * (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt_st _) (abs_nonneg β_G)
      _ = (Fintype.card (Plaquette4D (cube4 M)) : ℝ) * (|β_G| * ((L.repDim : ℝ) +
            |β_G|⁻¹ * (2 * |α| * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ B₁ := mul_le_mul_of_nonneg_left hβ_prod (Nat.cast_nonneg _)
  have hsP_le1 : ∀ v : G_sc, |s_pull v| ≤ s_pull 1 := fun v ↦ by
    dsimp only [s_pull, Function.comp_apply]
    rw [map_one]
    exact abs_wilsonPlaq_le L.carrier (π_G v)
  have hsP_1_pos : 0 < s_pull 1 := by
    dsimp only [s_pull, Function.comp_apply]
    rw [map_one]
    exact wilsonPlaq_one_pos L.carrier
  have hcell_le1 : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      |plaqCubeCellField s_pull z U| ≤ 1 :=
    fun z U ↦ abs_plaqCubeCellField_le s_pull hsP_le1 hsP_1_pos z U
  have hmean_le1 : |fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull)| ≤ 1 := by
    unfold fieldMean ymExpect4D
    have hZ_pos := wilsonPartition4D_pos G_sc hs_tamed_cont β_G (cube4 M)
    have hB_w := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_tamed_cont β_G
    have hc0 := continuous_plaqCubeCellField hsP_cont (0 : Site4D (cube4 M))
    have hi1 : Integrable (fun U ↦ wilsonBoltzmann4D s_tamed β_G U * plaqCubeCellField s_pull 0 U)
        (linkHaar4D G_sc (cube4 M)) :=
      (hB_w.mul hc0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (wilsonBoltzmann4D s_tamed β_G) (linkHaar4D G_sc (cube4 M)) :=
      hB_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    have hn := norm_integral_le_integral_norm
      (f := fun U ↦ wilsonBoltzmann4D s_tamed β_G U * plaqCubeCellField s_pull 0 U)
      (μ := linkHaar4D G_sc (cube4 M))
    rw [Real.norm_eq_abs] at hn
    exact hn.trans (integral_mono hi1.norm hi2 fun U ↦ by
      have hw : 0 < wilsonBoltzmann4D s_tamed β_G U := Real.exp_pos _
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left (hcell_le1 0 U) hw.le).trans_eq (mul_one _))
  have hφ_cont : ∀ z : Site4D (cube4 M), Continuous (φ_tamed z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsP_cont z).sub continuous_const)
  have hφ_le : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      |φ_tamed z U| ≤ 2 * |Z_G| := fun z U ↦ by
    dsimp only [φ_tamed]
    unfold aff
    rw [abs_mul]
    have hsub : |plaqCubeCellField s_pull z U -
        fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull)| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (hcell_le1 z U) hmean_le1).trans_eq (by norm_num))
    calc |Z_G| * |plaqCubeCellField s_pull z U -
          fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull)|
        ≤ |Z_G| * 2 := mul_le_mul_of_nonneg_left hsub (abs_nonneg Z_G)
      _ = 2 * |Z_G| := mul_comm _ _
  refine ⟨hBY_nn, hs_tamed_cont, hlog_le, hY_le,
    hA₀_cont.aestronglyMeasurable, hA₁_cont.aestronglyMeasurable, hA₀_b, hA₁_b,
    (continuous_const.mul (continuous_plaqCubeCellField hsP_cont 0)).aestronglyMeasurable,
    (fun U ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hcell_le1 0 U) (abs_nonneg Z_G)).trans_eq (mul_one _)),
    fun p ↦ ?_, fun {n} x_y ↦ ⟨?_, fun U ↦ ?_⟩⟩
  · have hdiff_cont : Continuous (fun u : G_sc ↦
        bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u) := by
      unfold bridgeIIPlaqActionDiff
      exact (continuous_const.mul hs_tamed_cont).sub (continuous_const.mul hsF_cont)
    exact (hdiff_cont.comp (continuous_plaquetteHolonomy4D G_sc p)).aestronglyMeasurable
  · exact (continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (x_y i)).aestronglyMeasurable
  · rw [Finset.abs_prod]
    calc (∏ i : Fin n, |φ_tamed (x_y i) U|)
        ≤ ∏ _i : Fin n, (2 * |Z_G|) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hφ_le (x_y i) U
      _ = (2 * |Z_G|) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Minimal Layer-3A Good-Event & Quartic-Variance Hypothesis (`MinimalLayer3AGoodEventHyp`):**
    Isolates the pure small-field / good-event analytical core along `superAlphaSchedule` and
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`, with all
    measurability, compact sup-norm, distance-shell `p`-series summability, and monopole-sheet
    decay wrappers already stripped away:
    1. **Gated Bridge-I interior collar (`(∃ z : π_G.ker, z ≠ 1) →`):** `L_box : ℕ` and
       `ε_col → 0` (vacuous on all `10` simply-connected families where `π_G.ker = ⊥`);
    2. **Bridge-II `n = 1` good-event + bad-tail + quartic defect variance:** measurable
       `G_good1 m p` with `(d + 1)⁻⁶` good-event covariance `ε_good1 → 0` and `(d + 1)⁻⁶`
       bad-event tail `ε_tail1 → 0` (weighted by `4 * |Z_G| * bridgeIIPlaqSupBound`), plus
       `E_{β_sc}[(D_cube 0 - E[D_cube 0])^2] → 0`;
    3. **Bridge-II `n`-point (`2 ≤ n`) good-event + bad-tail + `O(1)` `L^2` spectator moments:**
       measurable `G_good m p` with `(d + 1)⁻⁶` good-event covariance `ε_good → 0` and `(d + 1)⁻⁶`
       bad-event tail `ε_tail → 0` (weighted by `4 * (2 * |Z_G|) ^ n * bridgeIIPlaqSupBound`),
       plus `O(1)` `L^2` hybrid spectator bound `M_spec^2` under `(G_sc, F_sc.wilsonPlaq, β_sc)`. -/
def MinimalLayer3AGoodEventHyp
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
  let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
  let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG
  ∀ {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
    ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
    Tendsto δβ atTop (𝓝 0) →
    ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
        (dyadicConfBase M₁ m) ≤ 1 / 80) →
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let α_seq := superAlphaSchedule δ_Z a_lat
    let β_G := twoLoopBetaSchedule G L β_cross δβ
    let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
    ((∃ z : π_G.ker, z ≠ 1) →
      ∃ L_box : ℕ,
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
              let N_m := twoLoopTorusSide M₁ K m
              let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                L.carrier.wilsonPlaq (β_G m) (α_seq m)
              let Z_G := canonicalCubeScale (killingRatio L) a_lat m
              |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 N_m) (a_lat m)
                  (rescaledCubeField L.carrier Z_G (β_G m) (cube4 N_m)) n y -
                siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m)
                  (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                  |Z_G| ^ n * (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinKerG : ℝ) *
                    Real.exp (-(α_seq m * (δ_Z / 2))))) ∧
    (∃ (ε_good1 ε_tail1 : ℕ → ℝ)
      (G_good1 : ∀ m : ℕ, Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)) →
        Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)),
      (∀ m : ℕ, 0 ≤ ε_good1 m) ∧ (∀ m : ℕ, 0 ≤ ε_tail1 m) ∧
      Tendsto ε_good1 atTop (𝓝 0) ∧ Tendsto ε_tail1 atTop (𝓝 0) ∧
      (∀ (m : ℕ) (p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m))),
        MeasurableSet (G_good1 m p)) ∧
      (∀ᶠ m : ℕ in atTop,
        let N_m := twoLoopTorusSide M₁ K m
        let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
          L.carrier.wilsonPlaq (β_G m) (α_seq m)
        let Z_G := canonicalCubeScale (killingRatio L) a_lat m
        let B_Y := bridgeIIPlaqSupBound d_sc L.repDim (@Fintype.card π_G.ker iFinKerG)
          (β_G m) (α_seq m) (β_sc m)
        let Ψ1 : (Link4D (cube4 N_m) → G_sc) → ℝ :=
          fun U ↦ Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U
        let Y_p : Plaquette4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
          fun p U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
            L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)
        have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
          |duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
            (wilsonAction4D s_tamed (β_G m))
            ((G_good1 m p).indicator (fun U ↦
              (Ψ1 U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                (wilsonAction4D s_tamed (β_G m)) Ψ1 t) *
              (Y_p p U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                (wilsonAction4D s_tamed (β_G m)) (Y_p p) t))) t| ≤
            ε_good1 m /
              ((plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p + 1 : ℕ) :
                ℝ) ^ 6) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
          4 * |Z_G| * B_Y * duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
              (wilsonAction4D s_tamed (β_G m))
              ((G_good1 m p)ᶜ.indicator (fun _ ↦ 1)) t ≤
            ε_tail1 m /
              ((plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p + 1 : ℕ) :
                ℝ) ^ 6)) ∧
      Tendsto (fun m : ℕ ↦
        let N_m := twoLoopTorusSide M₁ K m
        have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (fun U ↦ (cubeQuarticDefectField F_sc L π_G (a_lat m) 0 U -
            fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
              (cubeQuarticDefectField F_sc L π_G (a_lat m))) ^ 2))
        atTop (𝓝 0)) ∧
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ (ε_good ε_tail : ℕ → ℝ) (M_spec : ℝ),
        (∀ m : ℕ, 0 ≤ ε_good m) ∧ (∀ m : ℕ, 0 ≤ ε_tail m) ∧
        Tendsto ε_good atTop (𝓝 0) ∧ Tendsto ε_tail atTop (𝓝 0) ∧ 0 ≤ M_spec ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
          let N_m := twoLoopTorusSide M₁ K m
          let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
            L.carrier.wilsonPlaq (β_G m) (α_seq m)
          let Z_G := canonicalCubeScale (killingRatio L) a_lat m
          let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
          let B_Y := bridgeIIPlaqSupBound d_sc L.repDim (@Fintype.card π_G.ker iFinKerG)
            (β_G m) (α_seq m) (β_sc m)
          let φ_tamed := aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
          let φ_sc := faithfulRescaledCubeField F_sc Z_sc (β_sc m) (cube4 N_m)
          let x_y : Fin n → Site4D (cube4 N_m) :=
            fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) n y i)
          let Ψ_y : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U
          let Y_p : Plaquette4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
            fun p U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
              L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)
          have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          (∃ G_good : Plaquette4D (cube4 N_m) → Set (Link4D (cube4 N_m) → G_sc),
            (∀ p : Plaquette4D (cube4 N_m), MeasurableSet (G_good p)) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
              |duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                (wilsonAction4D s_tamed (β_G m))
                ((G_good p).indicator (fun U ↦
                  (Ψ_y U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                    (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                    (wilsonAction4D s_tamed (β_G m)) Ψ_y t) *
                  (Y_p p U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                    (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                    (wilsonAction4D s_tamed (β_G m)) (Y_p p) t))) t| ≤
                ε_good m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
              4 * (2 * |Z_G|) ^ n * B_Y * duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
                  (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                  (wilsonAction4D s_tamed (β_G m))
                  ((G_good p)ᶜ.indicator (fun _ ↦ 1)) t ≤
                ε_tail m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6)) ∧
          (∀ j : Fin n,
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
              (fun U ↦ (∏ i ∈ Finset.univ.erase j,
                (if i.1 < j.1 then φ_tamed (x_y i) U else φ_sc (x_y i) U)) ^ 2) ≤
              M_spec ^ 2))

/-- **`L3AM1c-2` (`hlayer3A_transfer_of_minimal_goodEvent_hyp`):**
    Welds `L3AM1c-1` (`sheetTamed_and_bridgeII_measurable_and_sup_bounds`), `NTCB2a`
    (`superAlphaSchedule_beats_all_freeAlpha_and_poly`), `QCCD1a` (`0 = 0` Bridge I when
    `∀ z : π_G.ker, z = 1`), `QCCD3c` + `NTCB3b` (`(d + 1)⁻⁶` good-event + bad-tail Duhamel shell
    sums), and `NTCB4b` (`operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2`) into `J2`'s
    **exact** `hlayer3A_transfer` binder signature (`r_UV_3A = 1`) at the **explicit** 1-loop shift
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin` (not merely
    `∃ Δβ_1loop`), enabling direct same-`Δβ_1loop` pairing with `hlayer3B` in `J2` and `CC4a`. -/
theorem hlayer3A_transfer_of_minimal_goodEvent_hyp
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
    (hmin : MinimalLayer3AGoodEventHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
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
    let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          let β_G := twoLoopBetaSchedule G L β_cross δβ m
          let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
          let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let Z_sc := killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
          |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc Z_sc β_sc
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  intro Δβ_1loop
  let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
  let _ : Fintype π_G.ker := iFinKerG
  let δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
  let a_lat := twoLoopSpacing ℓ_conf M₁
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
  obtain ⟨hbI_cond,
    ⟨ε_good1, ε_tail1, G_good1, hg1_nn, ht1_nn, hg1_zero, ht1_zero, hG1_meas, h1_ev, hvar_zero⟩,
    hbII_n⟩ := hmin hβc hδ_lo hδ_zero K hK_top hcold_sc
  refine ⟨1, one_pos, fun {k} hk {δ} hδ _hδ1 ↦ ?_⟩
  -- Step 1: Bridge I (`ε₁ → 0`)
  have hBridgeI : ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
        let N_m := twoLoopTorusSide M₁ K m
        let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
          L.carrier.wilsonPlaq (β_G m) (α_seq m)
        let Z_G := canonicalCubeScale (killingRatio L) a_lat m
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 N_m) (a_lat m)
            (rescaledCubeField L.carrier Z_G (β_G m) (cube4 N_m)) k y -
          siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m)
            (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) k y| ≤ ε₁ m := by
    by_cases hex : ∃ z : π_G.ker, z ≠ 1
    · obtain ⟨L_box, hcol_all⟩ := hbI_cond hex
      obtain ⟨ε_col, hε_col0, hcol_ev⟩ := hcol_all hk hδ
      have hsup_poly :=
        (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).2.2
      let C_mon_k : ℝ := ((killingRatio L)⁻¹) ^ k *
        (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinKerG : ℝ))
      let ε₁ : ℕ → ℝ := fun m ↦
        48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
          C_mon_k * ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2))))
      have hε₁_zero : Tendsto ε₁ atTop (𝓝 0) := by
        have hc1 : Tendsto (fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m) atTop (𝓝 0) := by
          simpa only [mul_zero] using hε_col0.const_mul (48 * ((L_box + 1 : ℕ) : ℝ) ^ 3)
        have hc2 : Tendsto (fun m ↦ C_mon_k *
            ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2)))))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using (hsup_poly (4 * k)).const_mul C_mon_k
        simpa only [add_zero] using hc1.add hc2
      refine ⟨ε₁, hε₁_zero, ?_⟩
      filter_upwards [hcol_ev] with m hm y hy_sh hy_bl
      have hZG_pow : |canonicalCubeScale (killingRatio L) a_lat m| ^ k =
          ((killingRatio L)⁻¹) ^ k * (a_lat m) ^ (-((4 * k : ℕ) : ℤ)) := by
        have hZG_pos : 0 < canonicalCubeScale (killingRatio L) a_lat m :=
          mul_pos (inv_pos.mpr (killingRatio_pos L)) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
        rw [abs_of_pos hZG_pos]
        unfold canonicalCubeScale
        rw [mul_pow, _root_.zpow_neg, zpow_natCast, inv_pow, pow_mul, inv_pow, inv_pow]
      refine (hm y hy_sh hy_bl).trans_eq ?_
      dsimp only [ε₁, C_mon_k]
      rw [hZG_pow]
      ring
    · have htriv : ∀ z : π_G.ker, z = 1 := fun z ↦ by
        by_contra hzne; exact hex ⟨z, hzne⟩
      have hzero_bI := (@piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero G_sc G
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_sc F_sc L π_G hπG_cont hπG_haar iFinKerG htriv).2.2
      refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
      have hN_nz : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      have heq := @hzero_bI (β_G m) (α_seq m) (canonicalCubeScale (killingRatio L) a_lat m)
        (twoLoopTorusSide M₁ K m) hN_nz (a_lat m) k y
      dsimp only at heq ⊢
      rw [heq, sub_self, abs_zero]
  -- Step 2: Bridge II (`ε₂ → 0`)
  obtain ⟨ε_good, ε_tail, M_spec, hg_nn, ht_nn, hg_zero, ht_zero, hM_spec_nn, hn_ev⟩ :=
    hbII_n hk hδ
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  let varSeq : ℕ → ℝ := fun m ↦
    let N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (fun U ↦ (cubeQuarticDefectField F_sc L π_G (a_lat m) 0 U -
        fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (cubeQuarticDefectField F_sc L π_G (a_lat m))) ^ 2)
  let ε₂ : ℕ → ℝ := fun m ↦
    6 * (k : ℝ) * S_inf * (ε_good m + ε_tail m) +
      (k : ℝ) * M_spec * (6 * S_inf * (ε_good1 m + ε_tail1 m) + Real.sqrt (varSeq m))
  have hε₂_zero : Tendsto ε₂ atTop (𝓝 0) := by
    have hgt0 : Tendsto (fun m ↦ ε_good m + ε_tail m) atTop (𝓝 0) := by
      simpa only [add_zero] using hg_zero.add ht_zero
    have hduh_n0 : Tendsto (fun m ↦ 6 * (k : ℝ) * S_inf * (ε_good m + ε_tail m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hgt0.const_mul (6 * (k : ℝ) * S_inf)
    have hgt1_0 : Tendsto (fun m ↦ 6 * S_inf * (ε_good1 m + ε_tail1 m)) atTop (𝓝 0) := by
      have hs1 : Tendsto (fun m ↦ ε_good1 m + ε_tail1 m) atTop (𝓝 0) := by
        simpa only [add_zero] using hg1_zero.add ht1_zero
      simpa only [mul_zero] using hs1.const_mul (6 * S_inf)
    have hsqrt0 : Tendsto (fun m ↦ Real.sqrt (varSeq m)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hvar_zero
      rwa [Real.sqrt_zero] at hc
    have hop0 : Tendsto (fun m ↦ (k : ℝ) * M_spec *
        (6 * S_inf * (ε_good1 m + ε_tail1 m) + Real.sqrt (varSeq m))) atTop (𝓝 0) := by
      have hsum := hgt1_0.add hsqrt0
      rw [add_zero] at hsum
      simpa only [mul_zero] using hsum.const_mul ((k : ℝ) * M_spec)
    simpa only [add_zero] using hduh_n0.add hop0
  obtain ⟨ε₁, hε₁_zero, hev₁⟩ := hBridgeI
  refine ⟨fun m ↦ ε₁ m + ε₂ m, (by simpa only [add_zero] using hε₁_zero.add hε₂_zero), ?_⟩
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hk_pos : 0 < k := by omega
  filter_upwards [hev₁, h1_ev, hn_ev] with m hm₁ hm1_duh hmn y hy_sh hy_bl
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
  let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm (β_sc m) (cube4 N_m)
  let x_y : Fin k → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) k y i)
  have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
    (β_G m) (α_seq m) (β_sc m) (Z_G := Z_Gm) (M := N_m)
  -- `n = 1` covariance bound from `goodEvent_duhamelActionCovPair_split_le`
  have hcov1_shell : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
        (wilsonAction4D s_tamed (β_G m))
        (fun U ↦ Z_Gm * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U)
        (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
          (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p)) t| ≤
        (ε_good1 m + ε_tail1 m) /
          ((plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p + 1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    have hsp1 := goodEvent_duhamelActionCovPair_split_le
      (linkHaar4D G_sc (cube4 N_m))
      hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
      hbds.2.2.2.2.2.2.2.2.1 (hbds.2.2.2.2.2.2.2.2.2.2.1 p)
      hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
      hbds.2.2.2.2.2.2.2.2.2.1
      (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
      (hG1_meas m p) t
    exact (hsp1.trans (add_le_add (hm1_duh.1 t ht p) (hm1_duh.2 t ht p))).trans_eq
      (add_div _ _ _).symm
  -- `n = k` action shift via `ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov`
  -- + `duhamelCov_shell_of_goodEvent_and_badTail`
  obtain ⟨⟨G_good_n, hGn_meas, hGn_good, hGn_bad⟩, hspec_l2⟩ := hmn y hy_sh hy_bl
  have hΨ_cont : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦ ∏ i : Fin k, φ_tamed (x_y i) U) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_plaqCubeCellField hsP_cont (x_y i)).sub continuous_const)
  have hduh_eq := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    F_sc π_G hsP_cont (β_G m) (α_seq m) (β_sc m) (M := N_m) hΨ_cont
  have hduh_le : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y| ≤
      6 * (k : ℝ) * S_inf * (ε_good m + ε_tail m) := by
    unfold siteCorr siteCorrSites
    change |ymExpect4D G_sc s_tamed (β_G m) (cube4 N_m) (fun U ↦ ∏ i : Fin k, φ_tamed (x_y i) U) -
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (fun U ↦ ∏ i : Fin k, φ_tamed (x_y i) U)| ≤ _
    rw [hduh_eq]
    exact duhamelCov_shell_of_goodEvent_and_badTail
      (linkHaar4D G_sc (cube4 N_m))
      hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).1
      hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2
      hk_pos x_y
      (fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
        (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p))
      hbds.2.2.2.2.2.2.2.2.2.2.1
      (fun p U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
      G_good_n hGn_meas (hg_nn m) (ht_nn m) hGn_good hGn_bad
  -- `n = k` operator match via `operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2`
  have hop_le := operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2
    F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat
    a_lat m (β_G m) (α_seq m) (β_sc m) (M := N_m) (a_lat m) k y
    (add_nonneg (hg1_nn m) (ht1_nn m)) hM_spec_nn hcov1_shell hspec_l2
  have hb₂ : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤ ε₂ m :=
    (abs_sub_le _ (siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
      (add_le_add hduh_le hop_le)
  exact (abs_sub_le _ (siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
    (add_le_add (hm₁ y hy_sh hy_bl) hb₂)

/-!
## Section 4 (`L3AM1d`): Master Universal-Cover Layer-3A Dichotomy Across All 20 Families
-/

/-- **`L3AM1d` (`all20_universalCover_layer3A_master_dichotomy`):**
    Complete `9 + 1 + 10 = 20` Layer-3A master dichotomy across **every** constructor
    `F : CompactSimpleGaugeFamily`:
    1. **All `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`):**
       `killingCouplingRatio = 1`, `killingAmplitudeRatio = 1`, `hasenfratzOneLoopShift = 0`, and
       `J2`'s `hlayer3A_transfer` holds **unconditionally (`0` open hypotheses)** with `r_UV_3A = 1`
       and `ε_seq = fun _ ↦ 0`;
    2. **`Spin(4k)` (`F = .spinDeven k hk`, `2 ≤ k`):**
       `killingCouplingRatio F_dir L_sp = 1 / 2 ≠ 1` and `killingAmplitudeRatio F_dir L_sp = 1 / 2 ≠
       1` against chiral `S_+`, `(MonoidHom.id _).ker = ⊥` kills Bridge I identically (`0 = 0`),
       and `MinimalLayer3AGoodEventHyp` on `(Spin4kGroup k, F_dir, L_sp, MonoidHom.id _)` yields
       `J2`'s `hlayer3A_transfer` at explicit `hasenfratzOneLoopShift`;
    3. **All `10` non-simply-connected quotient families (`2 ≤ F.pi1Order`):**
       Realizes `[SimplyConnectedSpace G_sc]` `(G_sc, L_sc, F_sc, π_G, π)` with
       `¬ SimplyConnectedSpace G_F`, `∃ z : π_G.ker, z ≠ 1`, `2 ≤ Fintype.card π_G.ker`,
       `0 < centralKernelPlaqGap`, unconditional `NTCB2b` exterior boundary decay `→ 0` along
       `superAlphaSchedule`, and `MinimalLayer3AGoodEventHyp → J2.hlayer3A_transfer` at explicit
       `Δβ_1loop = hasenfratzOneLoopShift`. -/
theorem all20_universalCover_layer3A_master_dichotomy (F : CompactSimpleGaugeFamily) :
    (isCyclicSCTag20 F.tag = true ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio F_sc L_F = 1 ∧
        killingAmplitudeRatio F_sc L_F = 1 ∧
        ∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D G_F F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G_F L_F β_cross δβ m
                let β_sc := killingCouplingRatio F_sc L_F * β_G + 0
                let Z_G := canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m
                let Z_sc := killingAmplitudeRatio F_sc L_F *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr L_F.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L_F.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField F_sc Z_sc β_sc
                      (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k),
      F = .spinDeven k hk ∧
      let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
      let F_dir := spin4kDiracFaithfulCarrier k hk
      killingCouplingRatio F_dir L_sp = 1 / 2 ∧
      killingAmplitudeRatio F_dir L_sp = 1 / 2 ∧
      (MonoidHom.id (Spin4kGroup k)).ker = ⊥) ∨
    (2 ≤ F.pi1Order ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
        (hπG_cont : Continuous π_G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
        (hπG_fin : (π_G.ker : Set G_sc).Finite) (hπ_fin : (π.ker : Set G_sc).Finite),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F ∧
        (∃ z : π_G.ker, z ≠ 1) ∧
        (∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf),
          MinimalLayer3AGoodEventHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj hπG_fin hπ_fin
            ℓ_conf →
          let Δβ_1loop := hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                  Δβ_1loop)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
              ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                  y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                  let β_G := twoLoopBetaSchedule G_F L_F β_cross δβ m
                  let β_sc := killingCouplingRatio F_sc L_F * β_G + Δβ_1loop
                  let Z_G := canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m
                  let Z_sc := killingAmplitudeRatio F_sc L_F *
                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                  |siteCorr L_F.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                      (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L_F.carrier Z_G β_G
                        (cube4 (twoLoopTorusSide M₁ K m))) k y -
                    siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                      (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc Z_sc β_sc
                        (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) := by
  have hpart := (card_all20_three_way_layer3A_partition.2.2.2.2.2 F).2.2.2.2
  rcases hpart with hcyc | ⟨k, hk, rfl⟩ | hquot
  · left
    obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, _, _, _,
      hq, hrK, hamp, _, h3A⟩ := nineCyclicSC_families_layer3A_unconditional F hcyc
    exact ⟨hcyc, G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hfaith, hq, hrK, hamp, h3A⟩
  · right; left
    have hsp := spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero k hk
    exact ⟨k, hk, rfl, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1⟩
  · right; right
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
    refine ⟨hquot, G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπ_cont, hπ_surj, hπG_fin, hπ_fin,
      hq, hnot_sc, hex_z,
      fun {ℓ_conf} hℓ hmin {M₁} _ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦
        hlayer3A_transfer_of_minimal_goodEvent_hyp F_sc L_F π_G π hπG_cont hπG_haar
          hπ_cont hπ_surj hπG_fin hπ_fin hcompat hℓ hmin hβc hδ_lo hδ_zero K hK_top hcold⟩

/-!
## Section 5 (`L3AM2`): Direct Welds into `J2` & `CC4a` at Explicit `hasenfratzOneLoopShift` and
Concrete `SU(2) ↔ SO(3)` Layer-3A Dichotomy
-/

/-- **`L3AM2a` (`spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A`):**
    Welds `L3AM1c-2` (`hlayer3A_transfer_of_minimal_goodEvent_hyp`) directly into `J2`
    (`spanningCutSet_fourLayer_clayComplete4D` in
    `SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`)
    at the explicit 1-loop shift `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj
    hπ_ker_fin`, yielding `GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`, and
    `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A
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
    (hmin_3A : MinimalLayer3AGoodEventHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_minimal_goodEvent_hyp F_sc L π_G π hπG_cont hπG_haar
        hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hℓ hmin_3A hβc hδ_lo hδ_zero K hK_top
        hcold)
    hlayer3B

/-- **`L3AM2b` (`centralCover_clusterFree_clayComplete4D_of_minimal_layer3A`):**
    Welds `L3AM1c-2` directly into `CC4a`
    (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`), simultaneously
    discharging `hlf` (via `CoverSpanningCutSetLayer2AHyp`), all `5` multi-channel clustering
    conjuncts on `(G, L)` (via `CC3b` `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`), and
    Layer 3A (via `MinimalLayer3AGoodEventHyp`) at
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem centralCover_clusterFree_clayComplete4D_of_minimal_layer3A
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
    (hmin_3A : MinimalLayer3AGoodEventHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf
      (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
    L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_minimal_goodEvent_hyp F_sc L π_G π hπG_cont hπG_haar
        hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hℓ hmin_3A hβc hδ_lo hδ_zero K hK_top
        hcold)
    hlayer3B_cf

/-- **`L3AM2c` (`su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld`):**
    Concrete side-by-side certification of the simply-connected versus central-quotient Layer-3A
    regime on `SU(2)` (`SUNGroup 2`, `L₂ = sunIsCompactConnectedSimpleLieGroup 2 le_rfl`,
    `F₂ = sunFaithfulGaugeCarrier 2 le_rfl`) and `SU(2) → SO(3)` (`SONGroup 3`,
    `L₃ = so3IsCompactConnectedSimpleLieGroup`, `π_G = sun2ToSO3Group`, `π = sun2ToSO3Carrier`):
    1. On `SU(2)`: `SimplyConnectedSpace (SUNGroup 2)`, `killingCouplingRatio F₂ L₂ = 1`,
       `killingAmplitudeRatio F₂ L₂ = 1`, and `J2` requires **zero** `hlayer3A_transfer` hypothesis
       (`Δβ_1loop = 0`, `r_UV_3A = 1`, `ε_seq = fun _ ↦ 0` unconditional);
    2. On `SU(2) → SO(3)`: `¬ SimplyConnectedSpace (SONGroup 3)`, `killingCouplingRatio F₂ L₃ = 4`,
       `killingAmplitudeRatio F₂ L₃ = 32 / 3`, `hasenfratzOneLoopShift = -5 / 8 ≠ 0`, and `L3AM2b`
       welds `MinimalLayer3AGoodEventHyp` + `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp` at
       `Δβ_1loop = -5 / 8` directly into `ClayCompleteYangMills4D (SONGroup 3) L₃`. -/
theorem su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld :
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    let hpG := sun2ToSO3Group_continuous_surjective_compat
    let hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
    let hfinG : (sun2ToSO3Group.ker : Set (SUNGroup 2)).Finite := by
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
    SimplyConnectedSpace (SUNGroup 2) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    killingCouplingRatio F₂ L₂ = 1 ∧
    killingAmplitudeRatio F₂ L₂ = 1 ∧
    killingCouplingRatio F₂ L₃ = 4 ∧
    killingAmplitudeRatio F₂ L₃ = 32 / 3 ∧
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 = -5 / 8 ∧
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 ≠ 0 ∧
    (∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ} (_hβ_sc₀ : 2 * faithfulOneLoopSlope F₂ ≤ β_sc₀)
      {δβ_sc : ℕ → ℝ} (_hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F₂ ≤ δβ_sc m)
      (_hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0)),
      (∀ m : ℕ,
        swapDefect4D (SUNGroup 2) F₂.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F₂ β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F₂ ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F₂ ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D (SUNGroup 2) F₂.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F₂ β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L₂ F₂ ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F₂ β_sc₁ δβ_sc₁)) →
      Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
        (iFinKerG := (Set.Finite.subset (s := ((MonoidHom.id (SUNGroup 2)).ker : Set (SUNGroup 2)))
          (Set.finite_singleton 1) fun _ hz ↦ Set.mem_singleton_iff.mpr hz).fintype)
        L₂ F₂ (MonoidHom.id (SUNGroup 2)) L₂ ℓ_conf 0 →
      Nonempty (GroundedYangMills4D (SUNGroup 2) L₂) ∧
      Nonempty (ClayCompleteYangMills4D (SUNGroup 2) L₂)) ∧
    (∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
      {β_sc₀ : ℝ} (_hβ_sc₀ : 2 * faithfulOneLoopSlope F₂ ≤ β_sc₀)
      {δβ_sc : ℕ → ℝ} (_hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F₂ ≤ δβ_sc m)
      (_hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0)),
      (∀ m : ℕ,
        swapDefect4D (SUNGroup 2) F₂.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F₂ β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
      (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
        ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
          2 * faithfulOneLoopSlope F₂ ≤ β_sc₁ →
          (∀ m : ℕ, -faithfulOneLoopSlope F₂ ≤ δβ_sc₁ m) →
          Tendsto δβ_sc₁ atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D (SUNGroup 2) F₂.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F₂ β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          CoverSpanningCutSetLayer2AHyp L₂ F₂ ℓ_conf M₁ K
            (faithfulTwoLoopBetaSchedule F₂ β_sc₁ δβ_sc₁)) →
      MinimalLayer3AGoodEventHyp F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier hpG.1 hpC.1 hpC.2.1
        hfinG hpC.2.2 ℓ_conf →
      Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := hfinG.fintype)
        L₂ F₂ sun2ToSO3Group L₃ ℓ_conf
        (hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2) →
      Nonempty (GroundedYangMills4D (SONGroup 3) L₃) ∧
      Nonempty (ClayCompleteYangMills4D (SONGroup 3) L₃)) := by
  intro L₂ F₂ L₃ hpG hpC hfinG
  have hsc₂ := simplyConnected_faithful_layer3A_unconditional L₂ F₂.faithful
  obtain ⟨_, hbij₂, hrK₂, hamp₂, _, _, _, _, h3A_su2, _⟩ := hsc₂
  have _ := hbij₂
  have hso3_shift := coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths
  have hso3_amp := su2_so3_wrong_amplitudeRatio_quadratic_noncancel_foil
  have hid_fin : ((MonoidHom.id (SUNGroup 2)).ker : Set (SUNGroup 2)).Finite :=
    Set.Finite.subset (Set.finite_singleton (1 : SUNGroup 2)) fun _ hz ↦
      Set.mem_singleton_iff.mpr hz
  have hhaar_so3 : Measure.map sun2ToSO3Group (probHaar (SUNGroup 2)) = probHaar (SONGroup 3) :=
    probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  refine ⟨inferInstance, so3_not_simplyConnectedSpace_and_guard_refusal.1,
    hrK₂, hamp₂, hso3_shift.1, hso3_amp.1, hso3_shift.2.2.2.2.1, hso3_shift.2.2.2.2.2,
    fun {ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_sc_lo hδ_sc_zero hcold h2A h3B ↦ ?_,
    fun {_ℓ_conf} hℓ {_M₀} _ {_β_sc₀} hβ_sc₀ {_δβ_sc} hδ_sc_lo hδ_sc_zero hcold h2A hmin h3B ↦ ?_⟩
  · have hw := spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
      L₂ F₂ L₂ (MonoidHom.id (SUNGroup 2)) hid_fin hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A 0
      (h3A_su2 ℓ_conf) h3B
    exact ⟨hw.1, hw.2.1⟩
  · have hw := centralCover_clusterFree_clayComplete4D_of_minimal_layer3A
      L₂ F₂ L₃ sun2ToSO3Group sun2ToSO3Carrier hpG.1 hhaar_so3 hpC.1 hpC.2.1 hfinG hpC.2.2
      hpG.2.2 hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A hmin h3B
    exact ⟨hw.1, hw.2.1⟩

end

end Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
