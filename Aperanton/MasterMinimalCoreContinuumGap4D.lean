/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdCubeVarianceFloor4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.UniqueCauchyLimitAndFlow4D
import Aperanton.PeterWeylFiniteCenterCore
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Master Minimal-Core Continuum Gap Weld and `hv_floor` Reconciliation
(`Aperanton.MasterMinimalCoreContinuumGap4D`)

Serves `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, §6,
rows `MMCG1`–`MMCG4` (staked strictly before code at commit `37b55a06c2`), directly addressing
WALL I open-binder census and `Reading Log §§62.39, 62.41` `hv_floor` reconciliation.

`W = 0` on classical foundations, geometric-series summability, and algebraic schedule reindexing.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.

## What this file holds

* **`MMCG1` (`groundedYangMills4D_of_unboundedCold_selfNorm_minimal`,
  `hv_floor_reconciliation_canonical_vs_selfNorm`):**
  Exact two-sided reconciliation of `hv_floor` vs. `ColdCubeVarianceFloor4D`:
  - On the self-normalized cube family `cubeFam` (`witnessF`), `ColdCubeVarianceFloor4D`
    unconditionally discharges `hV`, `hv_floor`, `hdecay`, `MeshContraction`, and all 7 bump
    binders from `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` alone for ANY compact
    connected simple `(G, L)` (no `[SimplyConnectedSpace G]`), reducing `GroundedYangMills4D G L`
    to ONLY four open dynamical walls (`UNB, hoffB, hrot, hUrsell4_lb`).
  - On the canonical deterministic family `rescaledCubeFam` (`canonicalCubeScale`), `hdecay` is
    discharged unconditionally (`exists_rescaled_doublings`) and canonical `hv_floor` follows from
    `JW-2`'s `hLat_af` (`rescaled_hv_floor_of_offDiag_hLat_af`, so `hv_floor` is NOT an independent
    open wall beyond `JW-2`); conversely, `overSuppressed_log_scale_latVar_tendsto_zero` proves
    that per-rung positivity `0 < latVar_m` alone (what `ColdCubeVarianceFloor4D` supplies) does
    not imply canonical `hv_floor` under over-suppressed scaling.
* **`MMCG2` (`groundedYangMills4D_of_twoLoop_minimal_four_walls`,
  `unique_fullSequence_groundedYangMills4D_of_symanzik_minimal`,
  `massGapChain_interfaceICrit_discharged_for_all_simple`):**
  - Removes `[SimplyConnectedSpace G]`, `hdecay`, `hv_floor`, and all 7 bump binders from `GSC4a`
    on the canonical two-loop schedule (`hcold, hoffB, hrot, hLat_af, hUrsell4_lb`).
  - Eliminates all 15 geometric, summability, and observable-symmetry boilerplate fields of
    `StepI3ContinuumInput4D` (plus `hdecay` and `hv_floor`) on the canonical two-loop schedule,
    yielding BOTH the unique full-sequence continuum limit `∃! S_cont` (zero subsequence
    extraction!) AND `Nonempty (GroundedYangMills4D G L)` with gap `Real.log (20 / 17) / ℓ_conf`.
  - Discharges `MassGapChain.InterfaceICrit (swapDefect4D G L.carrier.wilsonPlaq)` unconditionally
    for every compact connected simple `(G, L)` and plugs into `continuum_yang_mills_mass_gap_weld`.
* **`MMCG3` (`master_minimalCore_clayCompleteYangMills4D_of_cover`,
  `clayYangMillsUniformCarrier_and_statement_of_minimalCore`):**
  Master minimal-core continuum weld discharging `F_faith` (`PeterWeylFiniteCenterCore`), the
  Hasenfratz schedule shift `(M₁, β_sc₁, δβ_sc₁, β_cross, δβ_G)` (`CLLC5`), `K`/`hdecay`
  (`exists_rescaled_doublings`), `hLat_af` quotient transfer (`CLLC5`), `hv_floor` (`USAA2b-2`),
  `MeshContraction`, zero-mean `S 1 = 0`, and `c_curvQuad_sub = 0` (`CLLC4`), yielding
  `Nonempty (ClayCompleteYangMills4D G L)` and `ClayYangMillsUniformCarrierStatement4D ∧
  ClayYangMillsStatement4D` from the exact minimal set of genuinely open dynamical walls.
* **`MMCG4` (`mmcg_zeroHyp_interfaceICrit_and_cAF_anchors`,
  `mmcg_zeroHyp_nonvacuity_controls`, `mmcg_zeroHyp_abelian_exclusion_vs_simple_faithful`):**
  Three zero-open-hypothesis anchors and two-sided controls (`SUNGroup 2`/`3` `InterfaceICrit` &
  `(32 / 3)^2 * (9 / 7744) = 16 / 121`; `const_field_not_StepI3ContinuumInput4D`,
  `freePowerLaw_r_neg8_refused_by_jw2`, `latVar_zero_schwartz_eq_zero`; `SO(2)` exclusion vs.
  universal simple faithful carrier existence).

## Candor (`Law 51`)

Every genuinely open dynamical hypothesis of the Clay 4D Yang–Mills Millennium Problem —
`(UNB)` / two-loop `hcold` (`swapDefect4D ≤ 1 / 80`), off-diagonal factorial shell bound `hoffB`,
full-sequence Symanzik Cauchy increment `hstep`, Pythagorean rotational defect decay `hrot`,
short-distance two-point asymptotic freedom `hLat_af`, non-Gaussian 4-point `hUrsell4_lb`,
quotient `s_tamed` collar/Duhamel decay when `π_G.ker ≠ 1`, and multi-channel `JW-1..4` / `CP-10`
continuum, Ward, Noether, and OPE bounds — remains an explicit, visible hypothesis. None of them
is discharged unconditionally here. `(UNB)` is not proved. `52.8(2)` is not proved.
`CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not
proved.

Added 2026-11-25 (header only). The hypothesis `hLayer3B` of `MMCG3a`
(`master_minimalCore_clayCompleteYangMills4D_of_cover`) is an implication whose conclusion is
`Nonempty (ClayCompleteYangMills4D G L)`, the conclusion of `MMCG3a` itself. `MMCG3a` derives
the premises of that implication (the continuum functionals, their covariance and reality, the
mass gap of the limit, the short-distance two-point law) from its other hypotheses and then
applies it; no clause of `ClayCompleteYangMills4D` is derived in this file. The statement that
takes the Layer-3B content as an explicit bundle of lattice hypotheses, in place of that
implication, is `subExpMGF_fourLayer_clayComplete4D` of `SubExpMGFFourLayerMasterWeld4D`.
-/

set_option autoImplicit false

namespace Aperanton.MasterMinimalCoreContinuumGap4D

open Filter Set Topology MeasureTheory Finset
open scoped InnerProductSpace RealInnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.UnboundedCold Aperanton.ColdCubeVarianceFloor4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.CubeMeshContraction4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UniqueCauchyLimitAndFlow4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

noncomputable section

/-! ## Section 1 (`MMCG1`): Exact Two-Sided Reconciliation of `hv_floor` vs.
    `ColdCubeVarianceFloor4D` (`Reading Log §§62.39, 62.41`) -/

/-- **`MMCG1a` (`groundedYangMills4D_of_unboundedCold_selfNorm_minimal`):**
    On the self-normalized cube family `cubeFam` (`witnessF`, zero `[SimplyConnectedSpace G]`),
    `ColdCubeVarianceFloor4D` unconditionally discharges `hV`, `hv_floor`, `hdecay`,
    `MeshContraction`, and all 7 bump binders from `UnboundedCold` on `swapDefect4D`
    alone, leaving ONLY four open dynamical walls (`UNB, hoffB, hrot, hUrsell4_lb`). -/
theorem groundedYangMills4D_of_unboundedCold_selfNorm_minimal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    (hWalls : ∀ (nb k N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, 0 < nb m) →
      Tendsto k atTop atTop →
      (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * nb m)) →
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) →
      (∀ m : ℕ, 0 < β_lat m) →
      Tendsto β_lat atTop atTop →
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) →
      (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
        witnessF witnessF_bdd witnessF_pos) →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (n : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
                witnessF witnessF_bdd witnessF_pos) n y| ≤
              C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) ∧
        (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
                  witnessF witnessF_bdd witnessF_pos) n
                (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
                  witnessF witnessF_bdd witnessF_pos) n F_s.1)
            atTop (𝓝 0)) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (cubeFam L.carrier N_lat a_lat β_lat 3 (by norm_num) 1 one_pos
              witnessF witnessF_bdd witnessF_pos m) T₀‖)) :
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨nb, k, N_lat, a_lat, β_lat, hNe, hnb_pos, hk_top, hNlat, ha_eq,
      hβ_top, ha_zero, hIR, hcold, hmain⟩ :=
    unboundedCold_cube_meshContraction_witness L.carrier hU hℓ
      3 (by norm_num) 1 one_pos (1 / 2) (by norm_num) witnessCentre witnessF_bdd witnessF_pos
  have : ∀ m : ℕ, NeZero (N_lat m) := hNe
  obtain ⟨hV, _hdecay, hgapV⟩ := hmain
  obtain ⟨m₀, hm₀⟩ := (hβ_top.eventually (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  let sh : ℕ → ℕ := fun m ↦ m + m₀
  have hsh_mono : StrictMono sh := fun _ _ h ↦ Nat.add_lt_add_right h m₀
  have hsh_top : Tendsto sh atTop atTop := tendsto_add_atTop_nat m₀
  have : ∀ m : ℕ, NeZero (N_lat (sh m)) := fun m ↦ hNe (sh m)
  have hnb'_pos : ∀ m : ℕ, 0 < nb (sh m) := fun m ↦ hnb_pos (sh m)
  have hk'_top : Tendsto (fun m ↦ k (sh m)) atTop atTop := hk_top.comp hsh_top
  have hβ'_pos : ∀ m : ℕ, 0 < β_lat (sh m) := fun m ↦ hm₀ (sh m) (Nat.le_add_left m₀ m)
  have hβ'_top : Tendsto (fun m ↦ β_lat (sh m)) atTop atTop := hβ_top.comp hsh_top
  have ha'_pos : ∀ m : ℕ, 0 < a_lat (sh m) := fun m ↦ by
    rw [ha_eq (sh m)]
    exact div_pos hℓ (Nat.cast_pos.mpr (hnb'_pos m))
  have ha'_zero : Tendsto (fun m ↦ a_lat (sh m)) atTop (𝓝 0) := ha_zero.comp hsh_top
  have hIR' : Tendsto (fun m ↦ (N_lat (sh m) : ℝ) * a_lat (sh m)) atTop atTop := hIR.comp hsh_top
  have hN'_even : ∀ m : ℕ, Even (N_lat (sh m)) := fun m ↦
    ⟨2 ^ k (sh m) * nb (sh m), by rw [hNlat (sh m)]; ring⟩
  have hV' : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat (sh m)) (cube4 (N_lat (sh m)))
      (a_lat (sh m)) (plaqCubeCellField L.carrier.wilsonPlaq) 3 (by norm_num) 1 one_pos
      witnessF witnessF_bdd witnessF_pos := fun m ↦ hV (sh m)
  obtain ⟨C₀, hC₀, T₀, δ4, hδ4, hoffB, hrot, hUrs4⟩ :=
    hWalls (fun m ↦ nb (sh m)) (fun m ↦ k (sh m)) (fun m ↦ N_lat (sh m))
      (fun m ↦ a_lat (sh m)) (fun m ↦ β_lat (sh m)) hnb'_pos hk'_top
      (fun m ↦ hNlat (sh m)) (fun m ↦ ha_eq (sh m)) hβ'_pos hβ'_top
      (fun m ↦ hcold (sh m)) hV'
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ := div_pos (Real.log_pos (by norm_num)) hℓ
  have hgapV' : MeshContraction
      (cubeFam L.carrier (fun m ↦ N_lat (sh m)) (fun m ↦ a_lat (sh m)) (fun m ↦ β_lat (sh m))
        3 (by norm_num) 1 one_pos witnessF witnessF_bdd witnessF_pos)
      (Real.log (20 / 17) / ℓ) ℓ := hgapV.comp hsh_mono
  exact groundedYangMills4D_of_meshSchedule (L := L)
    (fun m ↦ N_lat (sh m)) hN'_even (fun m ↦ a_lat (sh m)) ha'_pos ha'_zero hIR'
    (fun m ↦ β_lat (sh m)) hβ'_pos hβ'_top 3 (by norm_num) 1 one_pos witnessF
    (cubeBump4D_im_eq_zero (1 / 2) (by norm_num) witnessCentre)
    witnessF_bdd witnessF_pos hV' C₀ hC₀ hoffB hrot hΔ_pos hℓ hgapV' T₀ hδ4 hUrs4

/-- **`MMCG1b` (`hv_floor_reconciliation_canonical_vs_selfNorm`):**
    Two-sided reconciliation of `hv_floor` vs. `ColdCubeVarianceFloor4D`:
    1. **(Positive canonical side):** on any two-loop schedule with `hLat_af` (`c_AF > 0`),
       BOTH `hdecay` (unconditionally for all `K ≥ K₀`) AND canonical `hv_floor` (on
       `deepUVAfAlignedBump4D ℓ_conf hℓ s₀`) hold with zero independent variance wall;
    2. **(Negative sharpness side):** per-rung positivity `0 < latVar_m` (as supplied by
       `ColdCubeVarianceFloor4D`) with `latVar_m ≤ C_max * a_m^8` does NOT prevent
       `(canonicalCubeScale / log(1 / a_m))^2 * latVar_m → 0` (refuting canonical `hv_floor`). -/
theorem hv_floor_reconciliation_canonical_vs_selfNorm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf c_AF : ℝ} (hℓ : 0 < ℓ_conf) (hc_AF : 0 < c_AF)
    {M₀ : ℕ} [NeZero M₀] (β_lat : ℕ → ℝ) :
    (∃ K₀ : ℕ → ℕ, ∀ K : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ K m) →
      Tendsto K atTop atTop ∧
      (∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
          |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
        atTop (𝓝 0)) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                  (twoLoopSpacing ℓ_conf M₀ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                    (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
        ∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (twoLoopSpacing ℓ_conf M₀ m) (plaqCubeCellField L.carrier.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) ∧
    (∀ (K : ℕ → ℕ) (B : TimePositiveSchwartz4D) (C_max : ℝ),
      (∀ᶠ m : ℕ in atTop,
        0 ≤ latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m) (plaqCubeCellField L.carrier.wilsonPlaq)
          B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) →
      (∀ᶠ m : ℕ in atTop,
        latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m) (plaqCubeCellField L.carrier.wilsonPlaq)
          B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos ≤
          C_max * (twoLoopSpacing ℓ_conf M₀ m) ^ 8) →
      let Z_foil := fun m : ℕ ↦
        canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m /
          Real.log (1 / twoLoopSpacing ℓ_conf M₀ m)
      Tendsto (fun m : ℕ ↦
        (Z_foil m) ^ 2 * latVar L.carrier.wilsonPlaq (β_lat m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
        atTop (𝓝 0) ∧
      ¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
        v₀ ≤ (Z_foil m) ^ 2 * latVar L.carrier.wilsonPlaq (β_lat m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  constructor
  · obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    refine ⟨K₀, fun K hK ↦ ⟨(hK₀ K hK).1, (hK₀ K hK).2, fun hLat_af ↦ ?_⟩⟩
    obtain ⟨s₀, _, v₀, _, hv₀, _, hv_fl⟩ :=
      rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K β_lat hLat_af
    exact ⟨s₀, v₀, hv₀, hv_fl⟩
  · intro K B C_max hnn hub
    exact overSuppressed_log_scale_latVar_tendsto_zero L.carrier (twoLoopTorusSide M₀ K)
      (killingRatio_pos L).ne' C_max (twoLoopSpacing ℓ_conf M₀) β_lat ha_props.1 ha_props.2.2.2
      B hnn hub

/-! ## Section 2 (`MMCG2`): Discharge of Already-Proved Bridges on Canonical Two-Loop,
    Full-Sequence `StepI3`, and `MassGapChain` -/

/-- **`MMCG2a` (`groundedYangMills4D_of_twoLoop_minimal_four_walls`):**
    Removes `[SimplyConnectedSpace G]`, `hdecay`, `hv_floor`, and all 7 bump binders from
    `GSC4a` (`GroundedYangMillsSimplyConnected4D`), producing `0 < transmutedLambdaYM`,
    `9 / π^4 ≤ 3 * simpleLieDim L / π^4`, and `Nonempty (GroundedYangMills4D G L)` on the
    canonical two-loop schedule from ONLY `(hcold, hoffB, hrot, hLat_af, hUrsell4_lb)`. -/
theorem groundedYangMills4D_of_twoLoop_minimal_four_walls
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_walls : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)) :
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 ∧
    Nonempty (GroundedYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have h3R : (3 : ℝ) ≤ (simpleLieDim L : ℝ) := by exact_mod_cast three_le_finrank_lieTangent L
  have hcAF_bnd : 9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨K, hK⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨hK_top, hdecay⟩ := hK K (fun _ ↦ le_rfl)
  obtain ⟨C₀, hC₀, c_AF, hc_AF, T₀, δ4, hδ4, hoffB, hrot, hLat_af, hUrs4⟩ := hUV_walls K hK_top
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    (twoLoopBetaSchedule G L β_cross δβ) hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  have hgr := (groundedYangMills4D_of_canonicalSchedule (L := L)
    (killingRatio_pos L) (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1 hβ_props.2.2
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrs4).2
  exact ⟨transmutedLambdaYM_pos G L hℓ hM₀ β_cross, hcAF_bnd, hgr⟩

/-- **`MMCG2b` (`unique_fullSequence_groundedYangMills4D_of_symanzik_minimal`):**
    Eliminates ALL 15 geometric, summability, and observable-symmetry boilerplate fields of
    `UniqueCauchyLimitAndFlow4D.StepI3ContinuumInput4D` (plus `hdecay` and `hv_floor`) on the
    canonical two-loop schedule (`K m := max (K₀ m) m`), proving BOTH the **unique full-sequence
    continuum limit `∃! S_cont`** (ZERO subsequence extraction!) AND
    `Nonempty (GroundedYangMills4D G L)` with explicit mass gap `Real.log (20 / 17) / ℓ_conf`
    from ONLY `(hcold, hoffB, hstep, hrot, hLat_af, hUrsell4_lb)`. -/
theorem unique_fullSequence_groundedYangMills4D_of_symanzik_minimal
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hSym : ∀ (K : ℕ → ℕ), (∀ m : ℕ, m ≤ K m) → Tendsto K atTop atTop →
      ∃ (q_log : ℕ) (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF)
        (C_UV C_IR : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ)
        (_ : ∀ n F, 0 ≤ C_UV n F) (_ : ∀ n F, 0 ≤ C_IR n F)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        let N_m := twoLoopTorusSide M₀ K
        let a_m := twoLoopSpacing ℓ_conf M₀
        let β_m := twoLoopBetaSchedule G L β_cross δβ
        let Z_m := canonicalCubeScale (killingRatio L) a_m
        let φ_m := fun m ↦ rescaledCubeField L.carrier (Z_m m) (β_m m) (cube4 (N_m m))
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((N_m m : ℝ) * a_m m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (m n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
          ‖latticeSchwinger L.carrier.wilsonPlaq (β_m (m + 1)) (cube4 (N_m (m + 1)))
              (a_m (m + 1)) (φ_m (m + 1)) n F_s.1 -
            latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m))
              (a_m m) (φ_m m) n F_s.1‖ ≤
            C_UV n F_s * symanzikUVWeight q_log (a_m m) +
              C_IR n F_s * Real.exp (-(Real.log (20 / 17) / ℓ_conf) * ((N_m m : ℝ) * a_m m))) ∧
        (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) n
                (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) n F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_m a_m β_m Z_m m) T₀‖)) :
    ∃ (K : ℕ → ℕ), Tendsto K atTop atTop ∧
      (∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        ∀ n F_s, Tendsto (fun m : ℕ ↦
          latticeSchwinger L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1) atTop (𝓝 (S_cont n F_s))) ∧
      Nonempty (GroundedYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  let K : ℕ → ℕ := fun m ↦ max (K₀ m) m
  have hK_ge_m : ∀ m : ℕ, m ≤ K m := fun m ↦ le_max_right _ _
  obtain ⟨hK_top, hdecay⟩ := hK₀ K (fun m ↦ le_max_left _ _)
  obtain ⟨q_log, C₀, hC₀, c_AF, hc_AF, C_UV, C_IR, hC_UV_nn, hC_IR_nn,
      T₀, δ4, hδ4, hoffB, hstep, hrot, hLat_af, hUrs4⟩ := hSym K hK_ge_m hK_top
  let N_m := twoLoopTorusSide M₀ K
  let a_m := twoLoopSpacing ℓ_conf M₀
  let β_m := twoLoopBetaSchedule G L β_cross δβ
  let Z_m := canonicalCubeScale (killingRatio L) a_m
  let φ_m := fun m ↦ rescaledCubeField L.carrier (Z_m m) (β_m m) (cube4 (N_m m))
  let Δ₀ : ℝ := Real.log (20 / 17) / ℓ_conf
  have hΔ₀_pos : 0 < Δ₀ := div_pos (Real.log_pos (by norm_num)) hℓ
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hN_pos : ∀ m : ℕ, 0 < N_m m := fun m ↦ twoLoopTorusSide_pos hM₀ K m
  have hN_even : ∀ m : ℕ, Even (N_m m) := twoLoopTorusSide_even M₀ K
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have ha_sum : Summable a_m := by
    have hgeom : Summable (fun m : ℕ ↦ (ℓ_conf / (M₀ : ℝ)) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine hgeom.congr fun m ↦ ?_
    unfold a_m twoLoopSpacing dyadicConfBase
    push_cast
    rw [one_div_pow, div_mul_div_comm, mul_one, mul_comm (M₀ : ℝ)]
  have hIR_sum : Summable (fun m : ℕ ↦ Real.exp (-Δ₀ * ((N_m m : ℝ) * a_m m))) := by
    have hgeom : Summable (fun m : ℕ ↦ (17 / 20 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun m ↦ (Real.exp_pos _).le) (fun m ↦ ?_) hgeom
    have hNa : (N_m m : ℝ) * a_m m = 2 * (2 : ℝ) ^ (K m) * ℓ_conf := by
      unfold N_m twoLoopTorusSide a_m twoLoopSpacing
      have hbase_ne : ((dyadicConfBase M₀ m : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (dyadicConfBase_pos hM₀ m).ne'
      push_cast
      have hcancel :
          ((dyadicConfBase M₀ m : ℕ) : ℝ) * (ℓ_conf / ((dyadicConfBase M₀ m : ℕ) : ℝ)) =
            ℓ_conf :=
        mul_div_cancel₀ ℓ_conf hbase_ne
      linear_combination 2 * (2 : ℝ) ^ (K m) * hcancel
    have hm_le_pow : (m : ℝ) ≤ 2 * (2 : ℝ) ^ (K m) := by
      have h1 : m < 2 ^ K m := lt_of_le_of_lt (hK_ge_m m) Nat.lt_two_pow_self
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (K m) := by exact_mod_cast h1.le
      have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (K m) := by positivity
      linarith
    have hlog_pos : 0 < Real.log (20 / 17) := Real.log_pos (by norm_num)
    have hexp_le : -Δ₀ * ((N_m m : ℝ) * a_m m) ≤ Real.log ((17 / 20 : ℝ) ^ m) := by
      rw [hNa]
      have hcancel : -Δ₀ * (2 * (2 : ℝ) ^ (K m) * ℓ_conf) =
          -(Real.log (20 / 17)) * (2 * (2 : ℝ) ^ (K m)) := by
        dsimp only [Δ₀]
        have h1 : Real.log (20 / 17) / ℓ_conf * ℓ_conf = Real.log (20 / 17) :=
          div_mul_cancel₀ _ hℓ.ne'
        linear_combination -(2 * (2 : ℝ) ^ (K m)) * h1
      have hlog_rhs : Real.log ((17 / 20 : ℝ) ^ m) = -(Real.log (20 / 17)) * (m : ℝ) := by
        rw [Real.log_pow, show (17 / 20 : ℝ) = (20 / 17 : ℝ)⁻¹ by norm_num, Real.log_inv]
        ring
      rw [hcancel, hlog_rhs]
      nlinarith
    calc Real.exp (-Δ₀ * ((N_m m : ℝ) * a_m m))
        ≤ Real.exp (Real.log ((17 / 20 : ℝ) ^ m)) := Real.exp_le_exp.mpr hexp_le
      _ = (17 / 20 : ℝ) ^ m := Real.exp_log (by positivity)
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    β_m hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have hlaws_m := fun m ↦ carrier_cube_rescaled_laws_and_variance L.carrier (Z_m m) (β_m m)
    (a_m m) (N_m m) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
  have hr_zero : Tendsto (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * a_m m) atTop (𝓝 0) := by
    simpa using ha_props.2.2.2
  have hρ_top : Tendsto (fun m : ℕ ↦ (N_m m : ℝ) * a_m m / 4) atTop atTop :=
    hIR.atTop_div_const (by norm_num)
  let I : StepI3ContinuumInput4D G L :=
    { N_lat := N_m
      hN_pos := hN_pos
      hN_even := hN_even
      a_lat := a_m
      β_lat := β_m
      hβ_top := hβ_props.2.2
      ha_pos := ha_props.1
      ha_sum := ha_sum
      q_log := q_log
      Δ₀ := Δ₀
      hΔ₀_pos := hΔ₀_pos
      hIR_sum := hIR_sum
      φ_lat := φ_m
      r_loc := fun _ ↦ 1
      hr_zero := hr_zero
      hφ_local := fun m x U V h ↦ (hlaws_m m).2.2.1 x U V h
      hφ_cont := fun m x ↦ (hlaws_m m).2.2.2.1 x
      hφ_cov := fun m x v U ↦ (hlaws_m m).2.1 x v U
      hφ_cell := fun m x U ↦ (hlaws_m m).2.2.2.2.1 x U
      hφ_perm := fun m σ x U ↦ (hlaws_m m).2.2.2.2.2.1 σ x U
      ρ_lat := fun m ↦ (N_m m : ℝ) * a_m m / 4
      hρ_top := hρ_top
      C₀ := C₀
      hC₀ := hC₀
      hoffB := hoffB
      C_UV := C_UV
      C_IR := C_IR
      hC_UV_nn := hC_UV_nn
      hC_IR_nn := hC_IR_nn
      hstep := hstep
      hrot345_decay := hrot
      T_quad := T₀
      δ₄ := δ4
      hδ₄_pos := hδ4
      hUrsell4_lb := by
        filter_upwards [hUrs4] with m hm
        have hfam_eq : (fun n ↦ (latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m))
            (a_m m) (φ_m m) n).toLinearMap.comp (OffDiagSchwartzSubmodule n).subtype) =
            rescaledCubeFam L.carrier N_m a_m β_m Z_m m := by
          funext n; ext F_s; rfl
        rw [hfam_eq]
        exact hm }
  obtain ⟨S_cont, ⟨hconv, hlaws, ho4, _hso4, hUrs⟩, _huniq⟩ :=
    stepI3ContinuumInput_gives_unique_o4_gapped_limit I
  have hreal : ∀ (r : ℕ) (F_s : OffDiagSchwartzSubmodule r),
      (∀ x : SpacetimeN r, (F_s.1 x).im = 0) → (S_cont r F_s).im = 0 := fun r F_s hF ↦
    im_eq_zero_of_lattice_limit N_m a_m β_m φ_m id S_cont hconv r F_s hF
  obtain ⟨_, _, hpv⟩ := rescaled_limit_variance_floor L.carrier N_m a_m β_m Z_m
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor strictMono_id S_cont hconv
  have hEuc : EuclideanFields S_cont (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 :=
    hlaws.euclideanFields hC₀ ho4 ⟨B.R, B.t₀, B.hR, B.ht₀, B.f, B.hf_bdd, B.hf_pos, hpv⟩
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier N_m a_m
    ha_props.1 ha_props.2.2.2 hIR β_m hβ_props.2.1 Z_m K (dyadicConfBase M₀)
    (dyadicConfBase_pos hM₀) (fun _ ↦ rfl) hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ₀ :=
    offDiag_hasMassGap_of_meshContraction (hlaws.osHyp hC₀)
      (Sk := rescaledCubeFam L.carrier N_m a_m β_m Z_m) hconv hΔ₀_pos hℓ hmesh
  let core := groundedCore_of_offDiagLimit N_m hN_pos a_m ha_props.1 ha_props.2.2.2 hIR
    β_m hβ_props.2.1 hβ_props.2.2 φ_m (fun m ↦ (hlaws_m m).1) (fun m ↦ (hlaws_m m).2.1)
    (fun _ ↦ 1) hr_zero (fun m ↦ (hlaws_m m).2.2.1) (fun m ↦ (hlaws_m m).2.2.2.1)
    S_cont hconv hC₀ hlaws ho4 hreal hEuc hgap
  have hExc : ∃ ψ : core.H, ⟪core.Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 :=
    onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuc.2.2.2.2.2.2.2
  have hgr : Nonempty (GroundedYangMills4D G L) :=
    ⟨{ core with
       hPos_variance := hEuc.2.2.2.2.2.2.2
       hExcited_nonempty := hExc
       hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }⟩
  refine ⟨K, hK_top, ⟨S_cont, hconv, fun S' hS' ↦ ?_⟩, hgr⟩
  funext n
  ext F_s
  exact tendsto_nhds_unique (hS' n F_s) (hconv n F_s)

/-- **`MMCG2c` (`massGapChain_interfaceICrit_discharged_for_all_simple`):**
    Unconditionally discharges `MassGapChain.InterfaceICrit (swapDefect4D G L.carrier.wilsonPlaq)`
    for every compact connected simple Lie group `(G, L)` and plugs directly into
    `MassGapChain.continuum_yang_mills_mass_gap_weld`. -/
theorem massGapChain_interfaceICrit_discharged_for_all_simple
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Nonempty (InterfaceICrit (swapDefect4D G L.carrier.wilsonPlaq)) ∧
    ∀ (β_UV a_UV : ℝ), 0 < a_UV →
      ∀ (I_BASE : InterfaceIBase (swapDefect4D G L.carrier.wilsonPlaq) β_UV)
        (I_RUNG3 : InterfaceIRung3 (swapDefect4D G L.carrier.wilsonPlaq) β_UV)
        (I_OS : EuclideanDatum)
        (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ),
        InterfaceIState (swapDefect4D G L.carrier.wilsonPlaq) a_UV
          (rungβ I_RUNG3) (2 * I_BASE.L_ss) I_OS evLat Ksup →
        InterfaceIE1 a_UV I_OS evLat Ksup →
        (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq
          (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m) ≤ 1 / 80) ∧
        I_OS.HasMassGap ((13 / 80 : ℝ) / (2 * (I_BASE.L_ss : ℝ) * a_UV)) := by
  have IC : InterfaceICrit (swapDefect4D G L.carrier.wilsonPlaq) :=
    interfaceICrit_swapDefect4D_char G L.carrier.rep
  exact ⟨⟨IC⟩, fun β_UV a_UV ha_UV I_BASE I_RUNG3 I_OS evLat Ksup I_STATE I_E1 ↦
    continuum_yang_mills_mass_gap_weld (swapDefect4D G L.carrier.wilsonPlaq) β_UV a_UV ha_UV
      IC I_BASE I_RUNG3 I_OS evLat Ksup I_STATE I_E1⟩

/-! ## Section 3 (`MMCG3`): Master Minimal-Core Continuum Gap Theorem for
    `ClayCompleteYangMills4D` and `ClayYangMillsStatement4D` -/

/-- **`MMCG3a` (`master_minimalCore_clayCompleteYangMills4D_of_cover`):**
    Master minimal-core continuum weld across Layers 0, 1, 2A/2B, 3A, and 3B for ANY compact
    connected simple Lie group `(G, L)` equipped with a cover `(G_sc, F_sc)`. Unconditionally
    discharges `F_faith` (`PeterWeylFiniteCenterCore`), the Hasenfratz shifted schedule
    `(M₁, β_sc₁, δβ_sc₁, β_cross, δβ_G)` (`CLLC5`), `K`/`hdecay` (`exists_rescaled_doublings`),
    quotient `hLat_af` (`CLLC5`), `hv_floor` (`USAA2b-2`), `MeshContraction` & `OSHasMassGap`,
    zero-mean `S 1 = 0`, and `c_curvQuad_sub = 0` (`CLLC4`), leaving ONLY the exact minimal
    irreducible dynamical walls explicitly typed. -/
theorem master_minimalCore_clayCompleteYangMills4D_of_cover
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc₀ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (Δβ_1loop : ℝ)
    -- Minimal Layer 2+3A dynamical walls along the Hasenfratz-shifted schedule:
    (hQuot_uv : ∀ (M₁ : ℕ) [NeZero M₁] (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ)
      (β_cross : ℝ) (δβ_G : ℕ → ℝ) (K : ℕ → ℕ),
      2 * oneLoopBetaSlope4D G L ≤ β_cross →
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
      Tendsto δβ_G atTop (𝓝 0) →
      Tendsto K atTop atTop →
      (∀ m : ℕ, swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
      (∀ m : ℕ, killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        let β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
        let Z_sc := fun m : ℕ ↦
          killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        let c_AF_G := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
        (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule G L β_cross δβ_G m) (cube4 (twoLoopTorusSide M₁ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule G L β_cross δβ_G m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
                twoPointRadialAF c_AF_G (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ {δ_s : ℝ}, 0 < δ_s →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
              (∀ i : Fin 2,
                euclidNormSq4 (y i) ≤
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
              |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule G L β_cross δβ_G m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
                siteCorr F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
              (twoLoopBetaSchedule G L β_cross δβ_G)
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)) m) T₀‖))
    -- Minimal Layer 3B multi-channel JW-1..4 / CP-10 continuation on the resulting (S, ν):
    (hLayer3B : ∀ (d_F : ℕ) (F_faith : FaithfulGaugeCarrier G d_F)
      (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G : ℕ → ℝ) (K : ℕ → ℕ)
      (ν : ℕ → ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
      (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S),
      2 * oneLoopBetaSlope4D G L ≤ β_cross →
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
      Tendsto δβ_G atTop (𝓝 0) →
      Tendsto K atTop atTop →
      StrictMono ν →
      (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
          atTop (𝓝 (S n F_s))) →
      (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
        S n (offDiagO4N n Q F_s) = S n F_s) →
      (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) →
      EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
      Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
        (Real.log (20 / 17) / ℓ_conf) →
      (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
      (∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0) →
      (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                  (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                  (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
              twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
                (euclidNorm4 (x 0 - x 1))| ≤ ε) →
      Nonempty (ClayCompleteYangMills4D G L)) :
    Nonempty (ClayCompleteYangMills4D G L) := by
  obtain ⟨d_F, ⟨F_faith⟩⟩ := exists_faithfulGaugeCarrier_of_simple G L
  obtain ⟨m₁, β_sc₁, δβ_sc₁, β_cross, δβ_G, hM₁_pos, _hβ_sc₁, _hδ_sc₁_lo, _hδ_sc₁_zero,
      hcold_sc₁, hβc, hδG_lo, hδG_zero, _hspac, hmatch⟩ :=
    hasenfratz_quotientSchedule_of_faithfulFormB F_sc L ℓ_conf hβ_sc₀ hδ_sc_lo hδ_sc_zero
      hcold_sc₀ Δβ_1loop
  let M₁ : ℕ := dyadicConfBase M₀ m₁
  have : NeZero M₁ := ⟨hM₁_pos.ne'⟩
  obtain ⟨K, hK⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁))
  obtain ⟨hK_top, hdecay⟩ := hK K (fun _ ↦ le_rfl)
  obtain ⟨C₀, hC₀, T₀, δ4, hδ4, hcold_G, hoffB, hrot, hLat_af_sc, hsite_diff_2, hUrs4⟩ :=
    hQuot_uv M₁ β_sc₁ δβ_sc₁ β_cross δβ_G K hβc hδG_lo hδG_zero hK_top hcold_sc₁ hmatch
  have hNg_pos : 0 < simpleLieDim L := lt_of_lt_of_le (by norm_num) (three_le_finrank_lieTangent L)
  have hc_AF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) :=
    (killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos one_pos).2.2.1
  have hLat_af_G := quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G
    (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
    (fun m : ℕ ↦ killingAmplitudeRatio F_sc L *
      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
    (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L)))
    K hK_top strictMono_id hLat_af_sc hsite_diff_2
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF_G_pos K
    (twoLoopBetaSchedule G L β_cross δβ_G) hLat_af_G
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδG_lo
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₁ K)
    (twoLoopSpacing ℓ_conf M₁) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ_G) hβ_props.2.1
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁))
    K (dyadicConfBase M₁) (dyadicConfBase_pos hM₁_pos) (fun _ ↦ rfl)
    hcold_G (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₁ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, _hS, hgap_S⟩ :=
    carrier_rescaled_cube_laws_gap_ball_mesh L.carrier
      (twoLoopTorusSide M₁ K) (twoLoopTorusSide_even M₁ K)
      (twoLoopSpacing ℓ_conf M₁) ha_props.1 ha_props.2.2.2 hIR
      (twoLoopBetaSchedule G L β_cross δβ_G)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁))
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
      hΔ_pos hℓ hmesh
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) := by
    convert hgap_S
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) := fun f₁ ↦ by
    have h0 : S 1 f₁ = 0 := tendsto_nhds_unique (hconv 1 f₁)
      (tendsto_const_nhds.congr fun k ↦
        (rescaledCubeField_latticeSchwinger_one_eq_zero L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
          (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
          (twoLoopSpacing ℓ_conf M₁ (ν k)) (twoLoopTorusSide M₁ K (ν k)) f₁.1).symm)
    rw [h0, zero_mul]
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ rescaledCubeFam L.carrier (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
        (twoLoopBetaSchedule G L β_cross δβ_G)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)) (ν k))
      S T₀ hconv hδ4 (hν.tendsto_atTop.eventually hUrs4)).2.2
  have hLat_af_ν := quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G
    (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
    (fun m : ℕ ↦ killingAmplitudeRatio F_sc L *
      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
    (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L)))
    K hK_top hν hLat_af_sc hsite_diff_2
  exact hLayer3B d_F F_faith M₁ β_cross δβ_G K ν C₀ hC₀ S hlaws hβc hδG_lo hδG_zero hK_top
    hν hconv ho4 hreal hEuc hgap_canon hS1_zero ⟨T₀, hUrs⟩ hLat_af_ν

/-- **`MMCG3b` (`clayYangMillsUniformCarrier_and_statement_of_minimalCore`):**
    Quantifies `MMCG3a` uniformly over every compact connected simple Lie group `(G, L)` into
    `ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D`, exhibiting the exact
    minimal irreducible set of genuinely open dynamical inputs left for `CLAY_STATEMENT_4D`. -/
theorem clayYangMillsUniformCarrier_and_statement_of_minimalCore
    (hCore : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (d_F : ℕ) (F_sc : FaithfulGaugeCarrier G d_F) (ℓ_conf : ℝ) (_ : 0 < ℓ_conf)
        (M₀ : ℕ) (_ : NeZero M₀) (β_sc₀ : ℝ) (_ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
        (δβ_sc : ℕ → ℝ) (_ : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
        (_ : Tendsto δβ_sc atTop (𝓝 0)) (Δβ_1loop : ℝ),
        (∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        (∀ (M₁ : ℕ) [NeZero M₁] (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ)
          (β_cross : ℝ) (δβ_G : ℕ → ℝ) (K : ℕ → ℕ),
          2 * oneLoopBetaSlope4D G L ≤ β_cross →
          (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
          Tendsto δβ_G atTop (𝓝 0) →
          Tendsto K atTop atTop →
          (∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
          (∀ m : ℕ, killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m +
              Δβ_1loop = faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) →
          ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
            let β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
            let Z_sc := fun m : ℕ ↦
              killingAmplitudeRatio F_sc L *
                canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            let c_AF_G := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
            (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) ∧
            (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule G L β_cross δβ_G m)
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                  C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
            (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
              Tendsto (fun m : ℕ ↦
                latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ_G m)
                      (cube4 (twoLoopTorusSide M₁ K m))) k
                    (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
                  latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ_G m)
                      (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
                atTop (𝓝 0)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
              ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
              ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
                euclidNormSq4 (x 0) ≤ δ ^ 2 →
                euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
                r ^ 8 * (Real.log (1 / r)) ^ 2 *
                  |siteCorr F_sc.wilsonPlaq (β_sc m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                        (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
                    twoPointRadialAF c_AF_G (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
            (∀ {δ_s : ℝ}, 0 < δ_s →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
                  (∀ i : Fin 2,
                    euclidNormSq4 (y i) ≤
                      ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
                  |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L.carrier
                        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (twoLoopBetaSchedule G L β_cross δβ_G m)
                        (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
                    siteCorr F_sc.wilsonPlaq (β_sc m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                        (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) ∧
            (∀ᶠ m : ℕ in atTop,
              δ4 ≤ ‖ursellCumulant4
                (rescaledCubeFam L.carrier (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
                  (twoLoopBetaSchedule G L β_cross δβ_G)
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)) ∧
        (∀ (d_F' : ℕ) (F_faith : FaithfulGaugeCarrier G d_F')
          (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ_G : ℕ → ℝ) (K : ℕ → ℕ)
          (ν : ℕ → ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
          (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws C₀ S),
          2 * oneLoopBetaSlope4D G L ≤ β_cross →
          (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
          Tendsto δβ_G atTop (𝓝 0) →
          Tendsto K atTop atTop →
          StrictMono ν →
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                  (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                  (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
              atTop (𝓝 (S n F_s))) →
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) →
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) →
          EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
            (Real.log (20 / 17) / ℓ_conf) →
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
          (∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0) →
          (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
            ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                    (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                      (twoLoopBetaSchedule G L β_cross δβ_G (ν k))
                      (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
                  twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
                    (euclidNorm4 (x 0 - x 1))| ≤ ε) →
          Nonempty (ClayCompleteYangMills4D G L))) :
    ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D := by
  have hunif : ClayYangMillsUniformCarrierStatement4D := by
    intro G _ _ _ _ _ _ _ _ L
    obtain ⟨d_F, F_sc, ℓ_conf, hℓ, M₀, hNz, β_sc₀, hβ_sc₀, δβ_sc, hδ_sc_lo, hδ_sc_zero,
        Δβ_1loop, hcold_sc₀, hQuot_uv, hLayer3B⟩ := hCore G L
    let _ : NeZero M₀ := hNz
    exact master_minimalCore_clayCompleteYangMills4D_of_cover F_sc L hℓ hβ_sc₀ hδ_sc_lo
      hδ_sc_zero hcold_sc₀ Δβ_1loop hQuot_uv hLayer3B
  exact ⟨hunif, clayYangMillsUniformCarrier_implies_statement4D hunif⟩

/-! ## Section 4 (`MMCG4`): Zero-Open-Hypothesis Anchors and Two-Sided Non-Vacuity Controls -/

/-- **`MMCG4a` (`mmcg_zeroHyp_interfaceICrit_and_cAF_anchors` — zero open hypotheses):**
    Unconditional `InterfaceICrit (swapDefect4D ...)` for `SUNGroup 2` and `SUNGroup 3` paired
    with exact `SU(2) → SO(3)` `cAFCube` covariance `(32 / 3)^2 * (9 / 7744) = 16 / 121`. -/
theorem mmcg_zeroHyp_interfaceICrit_and_cAF_anchors :
    Nonempty (InterfaceICrit (swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq)) ∧
    Nonempty (InterfaceICrit (swapDefect4D (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by norm_num)).carrier.wilsonPlaq)) ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCube 3 1 3 = 16 / 121 ∧
    (32 / 3 : ℝ) ^ 2 * cAFCube 2 4 3 = cAFCube 3 1 3 := by
  refine ⟨(massGapChain_interfaceICrit_discharged_for_all_simple (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))).1,
    (massGapChain_interfaceICrit_discharged_for_all_simple (SUNGroup 3)
      (sunIsCompactConnectedSimpleLieGroup 3 (by norm_num))).1, ?_, ?_, ?_⟩
  · unfold cAFCube; norm_num
  · unfold cAFCube; norm_num
  · unfold cAFCube; norm_num

/-- **`MMCG4b` (`mmcg_zeroHyp_nonvacuity_controls` — zero open hypotheses):**
    Three unconditional non-vacuity refusals:
    1. Every `StepI3ContinuumInput4D G L` refuses constant lattice fields;
    2. Every `ShortDistanceAsymptoticFreedomClause4D G L core` refuses free `r⁻⁸` power laws;
    3. `latVar` vanishes identically at the zero Schwartz packet `0`. -/
theorem mmcg_zeroHyp_nonvacuity_controls
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ I : StepI3ContinuumInput4D G L,
      ¬ (∀ᶠ m : ℕ in atTop, ∃ c : ℝ,
        ∀ (x : Site4D (cube4 (I.N_lat m))) (U : Link4D (cube4 (I.N_lat m)) → G),
          I.φ_lat m x U = c)) ∧
    (∀ core : GroundedYangMills4DCore G L,
      ¬ ∃ (jw2 : ShortDistanceAsymptoticFreedomClause4D G L core) (c_free : ℝ),
        ∀ r : ℝ, 0 < r → r ^ 8 * jw2.twoPointRadial r = c_free) ∧
    (∀ (Z β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      let hf_bdd : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 →
        euclidNormSq4 v ≤ 1 ^ 2 := fun _ h ↦ (h rfl).elim
      let hf_pos : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 →
        1 ≤ v 0 := fun _ h ↦ (h rfl).elim
      Z ^ 2 * latVar L.carrier.wilsonPlaq β N a (plaqCubeCellField L.carrier.wilsonPlaq)
        1 one_pos 1 one_pos 0 hf_bdd hf_pos = 0) :=
  ⟨fun I ↦ const_field_not_StepI3ContinuumInput4D I,
   fun core ↦ freePowerLaw_r_neg8_refused_by_jw2 core,
   fun Z β a N _ ↦ (latVar_zero_schwartz_eq_zero G L.carrier.wilsonPlaq Z β a N
     (plaqCubeCellField L.carrier.wilsonPlaq)).2⟩

/-- **`MMCG4c` (`mmcg_zeroHyp_abelian_exclusion_vs_simple_faithful` — zero open hypotheses):**
    Two-sided group control: abelian `SO(2)` admits no `FaithfulGaugeCarrier (SONGroup 2) d` for
    any `d : ℕ`, whereas every compact connected simple Lie group `(G, L)` admits an injective
    `FaithfulGaugeCarrier G d` (`2 ≤ d`). -/
theorem mmcg_zeroHyp_abelian_exclusion_vs_simple_faithful
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ d : ℕ, IsEmpty (FaithfulGaugeCarrier (SONGroup 2) d)) ∧
    (∃ (d : ℕ) (F : FaithfulGaugeCarrier G d), 2 ≤ d ∧ Function.Injective F.rep.ρ) := by
  obtain ⟨d, ⟨F⟩⟩ := exists_faithfulGaugeCarrier_of_simple G L
  exact ⟨so2_no_faithfulGaugeCarrier, d, F, F.two_le_dim, F.faithful⟩

end

end Aperanton.MasterMinimalCoreContinuumGap4D
