/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Non-Simply-Connected (`π_G.ker ≠ ⊥`) Bridge-I `s_tamed` Collar Localization, `n`-Uniform
# `superAlphaSchedule`, and Bridge-II Duhamel `(d + 1)⁻⁶` Shell + Quartic Operator Matching
# Across All 10 Quotient Families (`Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D`,
# `NTCB1`–`NTCB5`)

Discharges and sharpens the non-simply-connected (`2 ≤ F.pi1Order`, `π_G.ker ≠ ⊥`) Bridge-I and
Bridge-II components noted in `Aperanton.QuotientCurvedCollarAndDuhamelClosure4D`
(`QCCD2b`–`QCCD4a`) across all `10` non-simply-connected compact simple Lie families
(`SU(r+1)/ℤ_m`, `SO(2r+1)`, `PSp(r)` incl. `SO(3)`, `SO(4k+2)`, `PSO(4k+2)`, `SO(4k)`, `Ss(4k)`,
`PSO(4k)`, `E₆/ℤ₃`, `E₇/ℤ₂`).

## Attribution (`W = 0`)

- Center-sheet partitions of unity (Mack–Petkova 1979; Tomboulis 1981; de Forcrand–Jahn 2003),
  Makeenko–Polikarpov / Hasenfratz–Hasenfratz 1-loop shifts, Cauchy–Schwarz inequalities, and
  `p`-series shell summability carry classical credit `W = 0`.
- No proof holes, no added postulates, no kernel-bypass evaluators, no direct `Mathlib.*` import,
  `set_option autoImplicit false`, and zero linter suppressions.

## What this file proves

1. **`NTCB1` (`isQuotientTag20`, `card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two`,
   `nontrivial_centralCover_ker_of_not_simplyConnected`,
   `tenQuotientFamilies_universalCover_monopole_and_tamed_rates` — zero open hypotheses):**
   Certifies the exact `10`-of-`20` quotient tag census (`2 ≤ F.pi1Order`), proves via
   `isOpenMap_of_continuous_surjective_hom` homotopy equivalence that every `[SimplyConnectedSpace
   G_sc]` compact cover of a `¬ SimplyConnectedSpace G` group satisfies `∃ z : π_G.ker, z ≠ 1`
   (`2 ≤ Fintype.card π_G.ker` and `2 ≤ Fintype.card π.ker`), and instantiates all `10` quotient
   families with `UnivCover L_F`, Peter–Weyl `F_sc`, `0 < centralKernelPlaqGap`, `QMTD2b` 3-cube
   monopole suppression, and `QCCD2b` even-torus `s_tamed` chessboard decay.
2. **`NTCB2` (`superAlphaSchedule`, `superAlphaSchedule_beats_all_freeAlpha_and_poly`,
   `relBoxExtBdryLFSet`, `evenTorus_hybrid_relBoxCondProbLF_split_le`,
   `sheetTamedCoverPlaq_pi_eq_piG_of_ker_eq` — zero open hypotheses):**
   Constructs a single `n`-independent `superAlphaSchedule` dominating
   `freeAlphaSchedule δ_Z a_lat q m + m` eventually for **every** `q : ℕ`; splits the hybrid
   conditional probability `relBoxCondProbLF` (`s_tamed` outside, `s_pull` inside) into
   `relBoxExtBdryLFSet.indicator 1` (whose `s_tamed` expectation on `cube4 (2 * n_half)` and on
   `twoLoopTorusSide M₁ K m` tends to `0` unconditionally via `QCCD2b`, resolving `QSIB1a`'s
   `≥ 1 / 2` `s_pull` floor) plus `relBoxExtBdryLFSetᶜ.indicator (relBoxQuotientCondProbLF ...)`.
3. **`NTCB3` (`bridgeIIPlaqActionDiff_smallField_and_quartic_laws`,
   `duhamelCov_shell_of_goodEvent_and_badTail` — zero open hypotheses):**
   Proves on the small-field Lie-exponential ball (`F_sc.rep.ρ u = exp X`, `‖X‖_F ≤ 1`,
   `d_sc - F_sc.wilsonPlaq u ≤ δ_Z / 4`) at `β_sc = killingCouplingRatio F_sc L * β_G + Δβ_1loop`
   (`0 < β_G`, `0 ≤ α`) that the quadratic `O(β_G ‖X‖_F^2)` term in `bridgeIIPlaqActionDiff`
   cancels identically, leaving `-(1 / 2) * Δβ_1loop * ‖X‖_F^2` (cancelled at 1 loop by `QDBD2b`)
   plus `O(β_G ‖X‖_F^4) + (|π_G.ker| - 1) * exp(-α δ_Z / 2)`; combines `QCCD3c` + `QCCD3a` into an
   `M^4`-free `(d + 1)⁻⁶` good-event + bad-tail Duhamel shell bound.
4. **`NTCB4` (`cubeQuarticDefectField`, `cubeQuarticDefectField_centering_and_quartic_bound`,
   `operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2` — zero open hypotheses):**
   Proves exact cancellation of `Z_G - Z_sc` under `(F_sc.wilsonPlaq, β_sc)` centering so
   `φ_pull_ctr - faithfulRescaledCubeField = cubeQuarticDefectField - E[cubeQuarticDefectField 0]`,
   proves the 24-face `O(a⁻⁴ ∑_f ‖X_f‖_F^4)` bound via `QCUv1a`, identifies `φ_tamed - φ_pull_ctr`
   with the `n = 1` `(d + 1)⁻⁶` Bridge-II Duhamel integral (`M^4`-free via `QCCD3a`), and reduces
   `n`-point `siteCorr` operator matching `ε_op → 0` via Cauchy–Schwarz telescoping to `n = 1`
   Duhamel shell decay + `O(1)` spectator `L^2` moments + centered `D_cube` variance `→ 0`.
5. **`NTCB5` (`nonTrivialCenter_layer3A_of_localized_collar_shell_and_quarticVar`,
   `tenQuotientFamilies_layer3A_localized_synthesis`,
   `su2_so3_wrong_amplitudeRatio_quadratic_noncancel_foil`):**
   Welds `NTCB1`–`NTCB4` + `superAlphaSchedule` into `QCCD4a` (`Layer3AQuotientTransferContract` at
   `Δβ_1loop = hasenfratzOneLoopShift`), instantiates all `10` non-simply-connected
   `CompactSimpleGaugeFamily` constructors (`2 ≤ F.pi1Order`), and proves on `SU(2) → SO(3)` that
   replacing `killingAmplitudeRatio = 32 / 3` by `1` leaves the exact non-zero quadratic Lie
   residual `(29 / 48) * frobNorm X.1 ^ 2 ≠ 0` on every `X ≠ 0` in `F₂.lieAlg`.

## What this file does not prove

- On non-simply-connected quotients (`2 ≤ F.pi1Order`), `NTCB5a` and `NTCB5b` remain conditional on:
  1. Cold boxes `swapDefect4D ≤ 1 / 80` along `r_K * β_G + hasenfratzOneLoopShift` on
     `(G_sc, F_sc)`;
  2. Boundary-aligned interior `relBoxQuotientCondProbLF` / `O(L_box^3)` Duhamel collar decay under
     rescaled `n`-point spectator observables;
  3. `(d + 1)⁻⁶` good-event connected Duhamel covariance + `(d + 1)⁻⁶` bad-event tail decay along
     `t ∈ [0, 1]`;
  4. Single-site variance `E[(D_cube 0 - E[D_cube 0])^2] → 0` and separated `O(1)` `L^2` spectator
     moments under `(G_sc, F_sc.wilsonPlaq, β_sc)`.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box at
  positive coupling is proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D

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
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D Cube4D torusD1 torusD2 wilsonProb4D)
open Aperanton.PathHomotopyUniversalCover4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

noncomputable section

/-!
## Section 1 (`NTCB1`): Exact 10-of-20 Non-Simply-Connected Quotient Family Census, Universal-Cover
Non-Trivial Central Kernel `2 ≤ |ker π_G|`, and Monopole / `s_tamed` Peierls Package
-/

/-- Exact classifier of the `10` non-simply-connected (`2 ≤ F.pi1Order`) quotient family tags inside
    `CompactSimpleFamilyTag20`: `SU(r+1)/ℤ_m`, `SO(2r+1)`, `PSp(r)` (incl. `SO(3)`), `SO(4k+2)`,
    `PSO(4k+2)`, `SO(4k)`, `Ss(4k)`, `PSO(4k)`, `E₆/ℤ₃`, and `E₇/ℤ₂`. -/
def isQuotientTag20 : CompactSimpleFamilyTag20 → Bool
  | .suQuot | .soOdd | .psp | .soDodd | .psoDodd
  | .soDeven | .ssDeven | .psoDeven | .e6Ad | .e7Ad => true
  | .suSC | .spinOdd | .sp | .spinDodd | .spinDeven
  | .g2 | .f4 | .e6Sc | .e7Sc | .e8 => false

/-- **`NTCB1a` (`card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two` — zero open hypotheses):**
    1. Exactly `10` of the `20` tags in `CompactSimpleFamilyTag20` satisfy `isQuotientTag20 = true`
       (and `10` satisfy `isQuotientTag20 = false`);
    2. Across **every** constructor `F : CompactSimpleGaugeFamily`,
       `isQuotientTag20 F.tag = true ↔ 2 ≤ F.pi1Order`. -/
theorem card_quotientTag20_eq_ten_and_iff_pi1Order_ge_two :
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦ isQuotientTag20 t = true)).card = 10 ∧
    (Finset.univ.filter (fun t : CompactSimpleFamilyTag20 ↦ isQuotientTag20 t = false)).card = 10 ∧
    (∀ F : CompactSimpleGaugeFamily, isQuotientTag20 F.tag = true ↔ 2 ≤ F.pi1Order) := by
  refine ⟨by decide, by decide, fun F ↦ ?_⟩
  cases F with
  | suQuot _ m _ hm2 _ =>
      change true = true ↔ 2 ≤ m
      exact ⟨fun _ ↦ hm2, fun _ ↦ rfl⟩
  | suSC _ _ => change false = true ↔ 2 ≤ 1; decide
  | spinOdd _ _ => change false = true ↔ 2 ≤ 1; decide
  | soOdd _ _ => change true = true ↔ 2 ≤ 2; decide
  | sp _ _ => change false = true ↔ 2 ≤ 1; decide
  | psp _ _ => change true = true ↔ 2 ≤ 2; decide
  | spinDodd _ _ => change false = true ↔ 2 ≤ 1; decide
  | soDodd _ _ => change true = true ↔ 2 ≤ 2; decide
  | psoDodd _ _ => change true = true ↔ 2 ≤ 4; decide
  | spinDeven _ _ => change false = true ↔ 2 ≤ 1; decide
  | soDeven _ _ => change true = true ↔ 2 ≤ 2; decide
  | ssDeven _ _ => change true = true ↔ 2 ≤ 2; decide
  | psoDeven _ _ => change true = true ↔ 2 ≤ 4; decide
  | g2 => change false = true ↔ 2 ≤ 1; decide
  | f4 => change false = true ↔ 2 ≤ 1; decide
  | e6Sc => change false = true ↔ 2 ≤ 1; decide
  | e6Ad => change true = true ↔ 2 ≤ 3; decide
  | e7Sc => change false = true ↔ 2 ≤ 1; decide
  | e7Ad => change true = true ↔ 2 ≤ 2; decide
  | e8 => change false = true ↔ 2 ≤ 1; decide

/-- **`NTCB1b` (`nontrivial_centralCover_ker_of_not_simplyConnected` — zero open hypotheses):**
    Whenever `[SimplyConnectedSpace G_sc]` compact `G_sc` covers a Hausdorff topological group `G`
    satisfying `¬ SimplyConnectedSpace G` via a continuous surjective homomorphism `π_G : G_sc →* G`
    (`[Fintype π_G.ker]`):
    1. `∃ z : π_G.ker, z ≠ 1` and `2 ≤ Fintype.card π_G.ker`;
    2. For any `π : G_sc →* H` through which `π_G` factors on `π_G.ker` (`π_G.ker ≤ π.ker`,
       `[Fintype π.ker]`, e.g. `π = (carrierOnto L).comp π_G`), `∃ z : π.ker, z ≠ 1` and
       `2 ≤ Fintype.card π.ker`. -/
theorem nontrivial_centralCover_ker_of_not_simplyConnected
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hnot_sc : ¬ SimplyConnectedSpace G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    [Fintype π_G.ker] :
    (∃ z : π_G.ker, z ≠ 1) ∧
    2 ≤ Fintype.card π_G.ker ∧
    (∀ {H : Type*} [Group H] (π : G_sc →* H) [Fintype π.ker],
      π_G.ker ≤ π.ker → (∃ z : π.ker, z ≠ 1) ∧ 2 ≤ Fintype.card π.ker) := by
  have hex_z : ∃ z : π_G.ker, z ≠ 1 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective π_G := fun a b hab ↦ by
      have hmem : a * b⁻¹ ∈ π_G.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
      have h1 : a * b⁻¹ = 1 := congrArg Subtype.val (hall ⟨a * b⁻¹, hmem⟩)
      exact mul_inv_eq_one.mp h1
    have hopen : IsOpenMap π_G := isOpenMap_of_continuous_surjective_hom π_G hπG_cont hπG_surj
    let e := Equiv.ofBijective π_G ⟨hinj, hπG_surj⟩
    have hinv_cont : Continuous e.symm :=
      continuous_def.mpr fun U hU ↦ by
        have himg : e.symm ⁻¹' U = π_G '' U := by
          ext y
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
            fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx⟩
        rw [himg]
        exact hopen U hU
    let homeo : G_sc ≃ₜ G :=
      { toEquiv := e
        continuous_toFun := hπG_cont
        continuous_invFun := hinv_cont }
    exact hnot_sc homeo.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨z₀, hz₀_ne⟩ := hex_z
  have hcard_ge2 : 2 ≤ Fintype.card π_G.ker :=
    Fintype.one_lt_card_iff.mpr ⟨z₀, 1, hz₀_ne⟩
  refine ⟨⟨z₀, hz₀_ne⟩, hcard_ge2, fun {H} _ π _ hle ↦ ?_⟩
  let z' : π.ker := ⟨z₀.1, hle z₀.2⟩
  have hz'_ne : z' ≠ 1 := fun h1 ↦ by
    have hv : z₀.1 = 1 := congrArg Subtype.val h1
    exact hz₀_ne (Subtype.ext hv)
  exact ⟨⟨z', hz'_ne⟩, Fintype.one_lt_card_iff.mpr ⟨z', 1, hz'_ne⟩⟩

/-- **`NTCB1c` (`tenQuotientFamilies_universalCover_monopole_and_tamed_rates` — zero open
    hypotheses):**
    For **every** one of the `10` non-simply-connected constructors `F : CompactSimpleGaugeFamily`
    (`2 ≤ F.pi1Order`), realizes `(G_F, L_F, F_faith)` together with its `[SimplyConnectedSpace
    G_sc]` universal cover `(G_sc, L_sc, F_sc, π_G : G_sc →* G_F, π : G_sc →* carrierRange L_F)`
    and proves:
    1. `¬ SimplyConnectedSpace G_F`, `∃ z : π_G.ker, z ≠ 1`, `2 ≤ Fintype.card π_G.ker`, and
       `2 ≤ Fintype.card π.ker`;
    2. `0 < centralKernelPlaqGap F_sc π_G` and `0 < centralKernelPlaqGap F_sc π`;
    3. `QMTD2b` 3-cube monopole `sheetWeight` suppression `6 * |π.ker| * exp(-α * (δ_Z_m / 2))`;
    4. `QCCD2b` unconditional even-torus `s_tamed` chessboard exponential decay `→ 0` along
       `(twoLoopBetaSchedule, freeAlphaSchedule)`. -/
theorem tenQuotientFamilies_universalCover_monopole_and_tamed_rates
    (F : CompactSimpleGaugeFamily) (hquot : 2 ≤ F.pi1Order) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
      (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
      (hπ_cent : π.ker ≤ Subgroup.center G_sc)
      (iFinG : Fintype π_G.ker) (iFinC : Fintype π.ker),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      ¬ SimplyConnectedSpace G_F ∧
      Continuous π_G ∧ Function.Surjective π_G ∧
      π_G.ker ≤ Subgroup.center G_sc ∧
      Measure.map π_G (probHaar G_sc) = probHaar G_F ∧
      Continuous π ∧ Function.Surjective π ∧
      (∀ u : G_sc, π u = carrierOnto L_F (π_G u)) ∧
      (∃ z : π_G.ker, z ≠ 1) ∧
      2 ≤ @Fintype.card π_G.ker iFinG ∧
      2 ≤ @Fintype.card π.ker iFinC ∧
      0 < @centralKernelPlaqGap G_sc G_F _ _ _ _ _ d_sc F_sc π_G iFinG ∧
      0 < @centralKernelPlaqGap G_sc (carrierRange L_F) _ _ _ _ _ d_sc F_sc π iFinC ∧
      (∃ (δ_lift_m δ_Z_m : ℝ), 0 < δ_lift_m ∧ 0 < δ_Z_m ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G_sc) {α : ℝ},
          0 ≤ α → ∀ (c : Cube4D N),
          (∀ i : Fin 6,
            (L_F.repDim : ℝ) - matrixPlaq L_F (π (plaquetteHolonomy4D U (cubeFacePlaq c i))) <
              δ_lift_m) →
          ∀ [DecidableEq (Additive π.ker)],
            let _ : Fintype π.ker := iFinC
            (∑ ω ∈ Finset.univ.filter (fun ω : Plaquette4D N → π.ker ↦
                cochainD2 π hπ_cent ω c ≠ 0),
              ∏ p : Plaquette4D N,
                sheetWeight F_sc π α ((ω p).1⁻¹ * plaquetteHolonomy4D U p)) ≤
              6 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z_m / 2)))) ∧
      (∃ C_tamed : ℝ, 0 < C_tamed ∧
        ∀ {δ_sc δ_lift : ℝ}, 0 < δ_sc → 0 < δ_lift →
        ∃ δ_eff : ℝ, 0 < δ_eff ∧
          ∀ (L_box : ℕ) {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ {a_lat : ℕ → ℝ}, (∀ m : ℕ, 0 < a_lat m) → Tendsto a_lat atTop (𝓝 0) →
          ∀ (q : ℕ),
          Tendsto (fun m : ℕ ↦
            let β_m := twoLoopBetaSchedule G_F L_F β_cross δβ m
            let δ_Z_c := @centralKernelPlaqGap G_sc (carrierRange L_F) _ _ _ _ _ d_sc F_sc π iFinC
            let α_m := freeAlphaSchedule δ_Z_c a_lat q m + (m : ℝ)
            ((24 * (L_box + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
              β_m ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
              (Real.exp (-(β_m * δ_eff)) + Real.exp (-(α_m * (δ_Z_c / 2)))))
            atTop (𝓝 0)) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    _, _, _, _, _, _, _, _, _, _, _,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π_G,
    hq, hnot_sc_imp, _, _, _, _, _, _, _, hcont_sc, hsurj_sc, hcent_sc, hfin_sc, hhaar_sc, _⟩ :=
    every_compactSimpleGaugeFamily_realized F
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  have hnot_sc : ¬ SimplyConnectedSpace G_F := hnot_sc_imp hquot
  obtain ⟨d_sc, ⟨F_sc⟩⟩ := exists_faithfulGaugeCarrier_of_simple G_sc L_sc
  let π : G_sc →* carrierRange L_F := (carrierOnto L_F).comp π_G
  have honto_cont : Continuous (carrierOnto L_F) :=
    Continuous.subtype_mk (continuous_repToUnitaryHom L_F.carrier.rep) _
  have honto_surj : Function.Surjective (carrierOnto L_F) :=
    (repToUnitaryHom L_F.carrier.rep).rangeRestrict_surjective
  have hπ_cont : Continuous π := honto_cont.comp hcont_sc
  have hπ_surj : Function.Surjective π := honto_surj.comp hsurj_sc
  have hπ_cent : π.ker ≤ Subgroup.center G_sc := by
    have hcl : IsClosed (π.ker : Set G_sc) := isClosed_eq hπ_cont continuous_const
    rcases L_sc.hClosedNormal_dichotomy π.ker (MonoidHom.normal_ker π) hcl with htop | hle
    · exfalso
      refine (carrierRangeGaugeCarrier L_F).not_mul_comm fun a b ↦ ?_
      obtain ⟨u, rfl⟩ := hπ_surj a
      obtain ⟨v, rfl⟩ := hπ_surj b
      have hu1 : π u = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top u)
      have hv1 : π v = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top v)
      rw [hu1, hv1]
    · exact hle
  have hπ_fin : (π.ker : Set G_sc).Finite := L_sc.hCenter_finite.subset hπ_cent
  let iFinG : Fintype π_G.ker := hfin_sc.fintype
  let iFinC : Fintype π.ker := hπ_fin.fintype
  have hle_ker : π_G.ker ≤ π.ker := fun u hu ↦ by
    change carrierOnto L_F (π_G u) = 1
    rw [MonoidHom.mem_ker.mp hu, map_one]
  have hker_nontriv := @nontrivial_centralCover_ker_of_not_simplyConnected G_sc G_F
    _ _ _ _ _ _ _ _ _ hnot_sc π_G hcont_sc hsurj_sc iFinG
  have hkerC := hker_nontriv.2.2 π hle_ker
  have hgapG : 0 < @centralKernelPlaqGap G_sc G_F _ _ _ _ _ d_sc F_sc π_G iFinG :=
    (@log_sheetWeight_smallField_neg_exp_bound G_sc G_F _ _ _ _ _ d_sc F_sc π_G iFinG).1
  have hgapC : 0 < @centralKernelPlaqGap G_sc (carrierRange L_F) _ _ _ _ _ d_sc F_sc π iFinC :=
    (@log_sheetWeight_smallField_neg_exp_bound G_sc (carrierRange L_F)
      _ _ _ _ _ d_sc F_sc π iFinC).1
  obtain ⟨δ_lift_m, δ_Z_m, hδl_m, hδZ_m, hmon⟩ :=
    @cube_monopole_sheetWeight_sum_le G_sc G_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      L_F d_sc F_sc π hπ_cont hπ_surj hπ_cent iFinC
  obtain ⟨C_tamed, hCt_pos, htamed_all⟩ :=
    @evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le G_sc G_F
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      d_sc F_sc L_F π hπ_cont hπ_surj hπ_cent iFinC
  refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
    π_G, π, hπ_cent, iFinG, iFinC,
    hq, hnot_sc, hcont_sc, hsurj_sc, hcent_sc, hhaar_sc,
    hπ_cont, hπ_surj, fun _ ↦ rfl,
    hker_nontriv.1, hker_nontriv.2.1, hkerC.2, hgapG, hgapC,
    ⟨δ_lift_m, δ_Z_m, hδl_m, hδZ_m, ?_⟩,
    ⟨C_tamed, hCt_pos, fun {δ_sc δ_lift} hδ_sc hδ_lift ↦ ?_⟩⟩
  · intro N _ U α hα c hsf _
    dsimp only
    exact hmon U hα c hsf
  · obtain ⟨δ_eff, hδ_eff, _, hlim⟩ := htamed_all hδ_sc hδ_lift
    exact ⟨δ_eff, hδ_eff, hlim⟩

/-!
## Section 2 (`NTCB2`): `n`-Uniform `superAlphaSchedule` & Boundary-Aligned Decomposition of Hybrid
`relBoxCondProbLF` Under `s_tamed`
-/

/-- Arity-independent (`n`-uniform) center-sheet penalty schedule
    `superAlphaSchedule δ_Z a_lat m := (2 / δ_Z) * ((Real.log (a_lat m))^2 + m^2 + m) + m`,
    simultaneously dominating `freeAlphaSchedule δ_Z a_lat q m + m` for **every** `q : ℕ` once
    `q ≤ m`. -/
def superAlphaSchedule (δ_Z : ℝ) (a_lat : ℕ → ℝ) (m : ℕ) : ℝ :=
  (2 / δ_Z) * ((Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 + (m : ℝ)) + (m : ℝ)

/-- **`NTCB2a` (`superAlphaSchedule_beats_all_freeAlpha_and_poly` — zero open hypotheses):**
    For every `0 < δ_Z` and positive spacing sequence `a_lat : ℕ → ℝ`:
    1. `0 ≤ superAlphaSchedule δ_Z a_lat m` for all `m : ℕ`;
    2. For **every** `q : ℕ` and `m ≥ q`,
       `freeAlphaSchedule δ_Z a_lat q m + (m : ℝ) ≤ superAlphaSchedule δ_Z a_lat m`;
    3. For **every** `q : ℕ`, `(a_lat m)^(-(q : ℤ)) * exp(-superAlphaSchedule ... * (δ_Z / 2)) → 0`
       as `m → ∞` (using a **single** `q`-independent `superAlphaSchedule`!);
    4. Along `(twoLoopBetaSchedule, superAlphaSchedule)`, `QCCD2b`'s even-torus `s_tamed` bound
       tends to `0` for every fixed `L_box : ℕ` and `k_dim : ℕ`. -/
theorem superAlphaSchedule_beats_all_freeAlpha_and_poly
    {δ_Z : ℝ} (hδZ : 0 < δ_Z) (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) :
    (∀ m : ℕ, 0 ≤ superAlphaSchedule δ_Z a_lat m) ∧
    (∀ (q m : ℕ), q ≤ m →
      freeAlphaSchedule δ_Z a_lat q m + (m : ℝ) ≤ superAlphaSchedule δ_Z a_lat m) ∧
    (∀ q : ℕ, Tendsto (fun m : ℕ ↦
        (a_lat m) ^ (-(q : ℤ)) *
          Real.exp (-(superAlphaSchedule δ_Z a_lat m * (δ_Z / 2))))
      atTop (𝓝 0)) := by
  have hnn : ∀ m : ℕ, 0 ≤ superAlphaSchedule δ_Z a_lat m := fun m ↦ by
    unfold superAlphaSchedule
    positivity
  have hdom : ∀ (q m : ℕ), q ≤ m →
      freeAlphaSchedule δ_Z a_lat q m + (m : ℝ) ≤ superAlphaSchedule δ_Z a_lat m := by
    intro q m hqm
    unfold freeAlphaSchedule superAlphaSchedule
    have hqm_r : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
    set x : ℝ := |Real.log (a_lat m)|
    have hx_sq : x ^ 2 = (Real.log (a_lat m)) ^ 2 := sq_abs _
    have hqx : (q : ℝ) * x ≤ (Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 := by
      rw [← hx_sq]
      by_cases hle : x ≤ (q : ℝ)
      · have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have h1 : (q : ℝ) * x ≤ (q : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hle hq_nn
        have h2 : (q : ℝ) * (q : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      · have hgt : (q : ℝ) ≤ x := le_of_not_ge hle
        have h1 : (q : ℝ) * x ≤ x * x := mul_le_mul_of_nonneg_right hgt (abs_nonneg _)
        nlinarith [sq_nonneg (m : ℝ)]
    have hm_le := mul_le_mul_of_nonneg_left
      (add_le_add_left hqx (m : ℝ)) (by positivity : 0 ≤ 2 / δ_Z)
    linarith
  refine ⟨hnn, hdom, fun q ↦ ?_⟩
  have hbase := (free_alpha_schedule_beats_all_polynomial_scales hδZ a_lat ha_pos q).2
  refine squeeze_zero' ?_ ?_ hbase
  · exact Eventually.of_forall fun m ↦
      mul_nonneg (zpow_nonneg (ha_pos m).le _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop q] with m hqm
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zpow_nonneg (ha_pos m).le _)
    have hd := hdom q m hqm
    have hm_r : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hle_f : freeAlphaSchedule δ_Z a_lat q m ≤ superAlphaSchedule δ_Z a_lat m := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle_f (half_pos hδZ).le
    linarith

/-- Exterior boundary-face cover-large-field event on `Link4D (cube4 M) → G_sc`: flags exterior
    3-cube boundary faces `cubeFacePlaq c i` (`c ∈ relBoxCubePred M L z₀`,
    `¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i)`) whose `F_sc.wilsonPlaq` deficit is `≥ δ_sc`. -/
def relBoxExtBdryLFSet
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (δ_sc : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    Set (Link4D (cube4 M) → G_sc) :=
  {W | ∃ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∃ i : Fin 6,
    ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) ∧
      δ_sc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D W (cubeFacePlaq c i))}

private lemma isClosed_relBoxExtBdryLFSet
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (δ_sc : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    IsClosed (relBoxExtBdryLFSet F_sc δ_sc M L z₀) := by
  classical
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have heq : relBoxExtBdryLFSet F_sc δ_sc M L z₀ =
      ⋃ (c : Cube4D (cube4 M)), ⋃ (i : Fin 6),
        if c ∈ Finset.univ.filter (relBoxCubePred M L z₀) ∧
            ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) then
          {W | δ_sc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D W (cubeFacePlaq c i))}
        else ∅ := by
    ext W
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc, i, hnp, hdef⟩
      refine ⟨c, i, ?_⟩
      split_ifs with hcond
      · exact hdef
      · exact absurd ⟨hc, hnp⟩ hcond
    · rintro ⟨c, i, hmem⟩
      split_ifs at hmem with hcond
      · exact ⟨c, hcond.1, i, hcond.2, hmem⟩
      · cases hmem
  rw [heq]
  refine isClosed_iUnion_of_finite fun c ↦ isClosed_iUnion_of_finite fun i ↦ ?_
  split_ifs
  · exact isClosed_le continuous_const (continuous_const.sub
      (hlaws.2.1.comp (continuous_plaquetteHolonomy4D G_sc _)))
  · exact isClosed_empty

/-- **`NTCB2b` (`evenTorus_hybrid_relBoxCondProbLF_split_le` — zero open hypotheses):**
    Resolves the hybrid `relBoxCondProbLF` decomposition noted in `QCCD2b`:
    1. `relBoxExtBdryLFSet F_sc δ_sc M L z₀` depends ONLY on exterior links
       `¬ relBoxLinkPred M L z₀` and satisfies `relBoxExtBdryLFSet ⊆ relBoxGlobalLargeFieldSet`;
    2. Pointwise across **every** `W : Link4D (cube4 M) → G_sc` (`2 ≤ L`, `L + 2 ≤ M`),
       `relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ≤
         (relBoxExtBdryLFSet F_sc δ_sc M L z₀).indicator (fun _ ↦ 1) W +
           (relBoxExtBdryLFSet F_sc δ_sc M L z₀)ᶜ.indicator
             (relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀) W`;
    3. On every even-side 4-torus `cube4 (2 * n_half)` (`1 ≤ β`, `0 ≤ α`), the `s_tamed` expectation
       of `relBoxCondProbLF` is bounded by the **unconditional** `QCCD2b` chessboard bound
       `24 * (L + 1)^4 * C_tamed * β^(8 * dim g) * (exp(-β * δ_eff) + exp(-α * (δ_Z / 2)))`
       (**tending to `0` along `superAlphaSchedule`**, killing `QSIB1a`'s `≥ 1 / 2` boundary-sheet
       floor!) plus `ymExpect4D G_sc s_tamed β (cube4 (2 * n_half)) (E_bdryᶜ.indicator
       relBoxQuotientCondProbLF)`. -/
theorem evenTorus_hybrid_relBoxCondProbLF_split_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_cent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker] :
    let δ_Z := centralKernelPlaqGap F_sc π
    ∃ C_tamed : ℝ, 0 < C_tamed ∧
      ∀ {δ_sc δ_lift : ℝ}, 0 < δ_sc → 0 < δ_lift →
      ∃ δ_eff : ℝ, 0 < δ_eff ∧
        (∀ {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
          ∀ (z₀ : Site4D (cube4 M)) (β : ℝ) (W : Link4D (cube4 M) → G_sc),
            (∀ W' : Link4D (cube4 M) → G_sc,
              (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → W e = W' e) →
                (W ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀ ↔
                  W' ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀)) ∧
            relBoxExtBdryLFSet F_sc δ_sc M L z₀ ⊆
              relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ ∧
            relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ≤
              (relBoxExtBdryLFSet F_sc δ_sc M L z₀).indicator (fun _ ↦ 1) W +
                (relBoxExtBdryLFSet F_sc δ_sc M L z₀)ᶜ.indicator
                  (relBoxQuotientCondProbLF L_grp π_G π δ_lift β M L z₀) W) ∧
        (∀ (n_half : ℕ) [NeZero n_half] {L : ℕ}, 2 ≤ L → L + 2 ≤ 2 * n_half →
          ∀ (z₀ : Site4D (cube4 (2 * n_half))) {β α : ℝ}, 1 ≤ β → 0 ≤ α →
          let _ : NeZero (2 * n_half) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
          let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
          let E_bdry := relBoxExtBdryLFSet F_sc δ_sc (2 * n_half) L z₀
          ymExpect4D G_sc s_tamed β (cube4 (2 * n_half))
              (E_bdry.indicator (fun _ ↦ 1)) ≤
            ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
              β ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
              (Real.exp (-(β * δ_eff)) + Real.exp (-(α * (δ_Z / 2))))) ∧
        (∀ (L : ℕ) {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L_grp ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L_grp ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ {a_lat : ℕ → ℝ}, (∀ m : ℕ, 0 < a_lat m) →
          Tendsto (fun m : ℕ ↦
            let β_m := twoLoopBetaSchedule G L_grp β_cross δβ m
            let α_m := superAlphaSchedule δ_Z a_lat m
            ((24 * (L + 1) ^ 4 : ℕ) : ℝ) * C_tamed *
              β_m ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
              (Real.exp (-(β_m * δ_eff)) + Real.exp (-(α_m * (δ_Z / 2)))))
            atTop (𝓝 0)) := by
  have _ := hcompat
  intro δ_Z
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π).1
  obtain ⟨C_tamed, hCt_pos, htamed⟩ :=
    evenTorus_sheetTamed_relBoxTamedCondProbLF_expect_le F_sc L_grp π hπ_cont hπ_surj hπ_cent
  refine ⟨C_tamed, hCt_pos, fun {δ_sc δ_lift} hδ_sc hδ_lift ↦ ?_⟩
  obtain ⟨δ_eff, hδ_eff, hbd_even, hlim_free⟩ := htamed hδ_sc hδ_lift
  refine ⟨δ_eff, hδ_eff, ?_, ?_, ?_⟩
  · intro M L iM hL hM z₀ β W
    have : NeZero M := iM
    have hext_iff : ∀ W' : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → W e = W' e) →
          (W ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀ ↔
            W' ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀) := by
      intro W' hWW'
      have hhol : ∀ (c : Cube4D (cube4 M)) (i : Fin 6),
          ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) →
          plaquetteHolonomy4D W (cubeFacePlaq c i) =
            plaquetteHolonomy4D W' (cubeFacePlaq c i) := by
        intro c i hnp
        have hno : ∀ j : Fin 4,
            ¬ relBoxLinkPred M L z₀ (plaqEdgeLink (cubeFacePlaq c i) j) :=
          fun j hj ↦ hnp ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ _).mp ⟨j, hj⟩)
        have h0 := hWW' _ (hno 0); have h1 := hWW' _ (hno 1)
        have h2 := hWW' _ (hno 2); have h3 := hWW' _ (hno 3)
        dsimp only [plaqEdgeLink] at h0 h1 h2 h3
        unfold plaquetteHolonomy4D
        dsimp only
        rw [h0, h1, h2, h3]
      constructor
      · rintro ⟨c, hc, i, hnp, hdef⟩
        exact ⟨c, hc, i, hnp, by rwa [← hhol c i hnp]⟩
      · rintro ⟨c, hc, i, hnp, hdef⟩
        exact ⟨c, hc, i, hnp, by rwa [hhol c i hnp]⟩
    have hsub_glob : relBoxExtBdryLFSet F_sc δ_sc M L z₀ ⊆
        relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ :=
      fun _ ⟨c, hc, i, hnp, hdef⟩ ↦ Or.inl ⟨c, hc, i, hnp, hdef⟩
    refine ⟨hext_iff, hsub_glob, ?_⟩
    by_cases hW : W ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀
    · have hWc : W ∉ (relBoxExtBdryLFSet F_sc δ_sc M L z₀)ᶜ := fun hc ↦ hc hW
      rw [Set.indicator_of_mem hW, Set.indicator_of_notMem hWc, add_zero]
      exact (ymExpect4D_relBoxCondProbLF_eq_prob F_sc L_grp π_G hπG_cont π hπ_cont
        δ_sc δ_lift β M L z₀).1 W |>.2
    · have hWc : W ∈ (relBoxExtBdryLFSet F_sc δ_sc M L z₀)ᶜ := hW
      rw [Set.indicator_of_notMem hW, Set.indicator_of_mem hWc, zero_add]
      -- On `W ∉ relBoxExtBdryLFSet`, `relBoxLargeFieldSet ... W ⊆ relBoxQuotientLFSet ... W`
      have hsub_lf : relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W ⊆
          relBoxQuotientLFSet L_grp π δ_lift M L z₀ W := by
        intro u_in hu
        rcases hu with ⟨c, hc, i, hnp, hdef⟩ | ⟨p, hp, hdef⟩
        · exfalso
          have hno : ∀ j : Fin 4,
              ¬ relBoxLinkPred M L z₀ (plaqEdgeLink (cubeFacePlaq c i) j) :=
            fun j hj ↦ hnp ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ _).mp ⟨j, hj⟩)
          have hhol_eq : plaquetteHolonomy4D (patchRelBoxLinks M L z₀ u_in W) (cubeFacePlaq c i) =
              plaquetteHolonomy4D W (cubeFacePlaq c i) := by
            have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
            dsimp only [plaqEdgeLink] at h0 h1 h2 h3
            unfold plaquetteHolonomy4D patchRelBoxLinks
            simp only [h0, h1, h2, h3, ↓reduceDIte]
          rw [hhol_eq] at hdef
          exact hW ⟨c, hc, i, hnp, hdef⟩
        · exact ⟨p, Or.inl (Finset.mem_filter.mp hp).2, hdef⟩
      let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
      have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
      have hpatch_c : Continuous (fun u_in : Subtype (relBoxLinkPred M L z₀) → G_sc ↦
          patchRelBoxLinks M L z₀ u_in W) :=
        continuous_pi fun e ↦ by
          unfold patchRelBoxLinks
          by_cases he : relBoxLinkPred M L z₀ e
          · simp only [he, ↓reduceDIte]
            exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))
          · simp only [he, ↓reduceDIte]; exact continuous_const
      have hB_c := (continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β).comp hpatch_c
      have : IsProbabilityMeasure (relBoxHaar G_sc M L z₀) := by
        unfold relBoxHaar; infer_instance
      have hint_B : Integrable
          (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W))
          (relBoxHaar G_sc M L z₀) :=
        hB_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hden_nn : 0 ≤ relBoxCondPartition G_sc s_pull β M L z₀ W :=
        integral_nonneg fun _ ↦ (Real.exp_pos _).le
      unfold relBoxCondProbLF relBoxQuotientCondProbLF
      exact div_le_div_of_nonneg_right
        (setIntegral_mono_set hint_B.integrableOn
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall hsub_lf)) hden_nn
  · intro n_half iNh L _hL _hM z₀ β α hβ hα
    dsimp only
    let M := 2 * n_half
    have : NeZero M := ⟨mul_ne_zero two_ne_zero (NeZero.ne n_half)⟩
    let s_tamed := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
    have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
      rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
      exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
    have hs_tamed : Continuous s_tamed :=
      (sheetTamedCoverPlaq_laws F_sc π hπ_cent hmat_cont
        (fun g h ↦ by
          rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
          exact charPlaq_conj (carrierRange L_grp) (carrierRangeRep L_grp) h g)
        (fun g ↦ by
          rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq]
          exact charPlaq_inv (carrierRange L_grp) (carrierRangeRep L_grp) g)).1 β α
    have hE_cl : IsClosed (relBoxExtBdryLFSet F_sc δ_sc M L z₀) :=
      isClosed_relBoxExtBdryLFSet F_sc δ_sc M L z₀
    let S_glob := relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀
    have hS_cl : IsClosed S_glob := by
      classical
      have hunion : S_glob = relBoxExtBdryLFSet F_sc δ_sc M L z₀ ∪
          (⋃ p : Plaquette4D (cube4 M),
            if p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀) then
              {U | δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p))}
            else ∅) := by
        ext U
        simp only [Set.mem_union, Set.mem_iUnion]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨p, hp, hd⟩; refine ⟨p, ?_⟩; simp only [hp, ↓reduceIte]; exact hd
        · rintro ⟨p, hm⟩; split_ifs at hm with hp
          · exact ⟨p, hp, hm⟩
          · cases hm
      rw [hunion]
      refine hE_cl.union (isClosed_iUnion_of_finite fun p ↦ ?_)
      split_ifs
      · exact isClosed_le continuous_const
          (continuous_const.sub (hmat_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))
      · exact isClosed_empty
    have hB_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_tamed β
    obtain ⟨u_max, _, hu_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_c.continuousOn
    have hintE : Integrable
        (fun U ↦ wilsonBoltzmann4D s_tamed β U *
          (relBoxExtBdryLFSet F_sc δ_sc M L z₀).indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G_sc (cube4 M)) :=
      Integrable.of_bound
        ((hB_c.stronglyMeasurable.mul
          (stronglyMeasurable_const.indicator hE_cl.measurableSet)).aestronglyMeasurable)
        (wilsonBoltzmann4D s_tamed β u_max)
        (Eventually.of_forall fun U ↦ by
          have hw : 0 < wilsonBoltzmann4D s_tamed β U := Real.exp_pos _
          by_cases hU : U ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀
          · simp only [Set.indicator_of_mem hU, mul_one, Real.norm_eq_abs, abs_of_pos hw]
            exact hu_max (Set.mem_univ U)
          · simp only [Set.indicator_of_notMem hU, mul_zero, norm_zero]
            exact hw.le.trans (hu_max (Set.mem_univ U)))
    have hintS : Integrable
        (fun U ↦ wilsonBoltzmann4D s_tamed β U * S_glob.indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G_sc (cube4 M)) :=
      Integrable.of_bound
        ((hB_c.stronglyMeasurable.mul
          (stronglyMeasurable_const.indicator hS_cl.measurableSet)).aestronglyMeasurable)
        (wilsonBoltzmann4D s_tamed β u_max)
        (Eventually.of_forall fun U ↦ by
          have hw : 0 < wilsonBoltzmann4D s_tamed β U := Real.exp_pos _
          by_cases hU : U ∈ S_glob
          · simp only [Set.indicator_of_mem hU, mul_one, Real.norm_eq_abs, abs_of_pos hw]
            exact hu_max (Set.mem_univ U)
          · simp only [Set.indicator_of_notMem hU, mul_zero, norm_zero]
            exact hw.le.trans (hu_max (Set.mem_univ U)))
    have hZ_pos := wilsonPartition4D_pos G_sc hs_tamed β (cube4 M)
    have hmono : ymExpect4D G_sc s_tamed β (cube4 M)
          ((relBoxExtBdryLFSet F_sc δ_sc M L z₀).indicator (fun _ ↦ 1)) ≤
        ymExpect4D G_sc s_tamed β (cube4 M) (S_glob.indicator (fun _ ↦ 1)) := by
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right (integral_mono hintE hintS fun U ↦ ?_) hZ_pos.le
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      by_cases hU : U ∈ relBoxExtBdryLFSet F_sc δ_sc M L z₀
      · have hUS : U ∈ S_glob := Or.inl (by exact hU)
        simp [hU, hUS]
      · by_cases hUS : U ∈ S_glob <;> simp [hU, hUS]
    have hqccd := hbd_even n_half L z₀ hβ hα
    exact hmono.trans (hqccd.1.symm.trans_le hqccd.2)
  · intro L β_cross hβc δβ hδ_lo hδ_zero a_lat _ha_pos
    have hlim0 := hlim_free L hβc hδ_lo hδ_zero
      (a_lat := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat 0
    have hβ_pos := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L_grp hβc hδ_lo).2.1
    refine squeeze_zero' ?_ ?_ hlim0
    · exact Eventually.of_forall fun m ↦ by
        have hb := (hβ_pos m).le
        positivity
    · refine Eventually.of_forall fun m ↦ ?_
      dsimp only
      have hb := (hβ_pos m).le
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.exp_le_exp.mpr ?_)) (by positivity)
      have hα_ge : freeAlphaSchedule δ_Z (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 0 m + (m : ℝ) ≤
          superAlphaSchedule δ_Z a_lat m := by
        unfold freeAlphaSchedule superAlphaSchedule
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hsq : 0 ≤ (2 / δ_Z) * ((Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2) := by positivity
        linarith
      have hm := mul_le_mul_of_nonneg_right hα_ge (half_pos hδZ_pos).le
      linarith

/-- **`NTCB2c` (`sheetTamedCoverPlaq_pi_eq_piG_of_ker_eq` — zero open hypotheses):**
    Whenever `π.ker = π_G.ker` (which holds whenever `L_grp.carrier` is faithful on `G`, covering
    `SO(3)`, `PSU(N)`, `SU(r+1)/ℤ_m`, `SO(2r+1)`, `PSp(r)`, `SO(4k+2)`, `PSO(4k+2)`, `SO(4k)`,
    `Ss(4k)`, `PSO(4k)`, `E₆/ℤ₃`, and `E₇/ℤ₂`), `sheetWeight F_sc π = sheetWeight F_sc π_G` and
    `sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) = sheetTamedCoverPlaq F_sc π_G
    L_grp.carrier.wilsonPlaq` identically across all `(β, α)`. -/
theorem sheetTamedCoverPlaq_pi_eq_piG_of_ker_eq
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L_grp)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    (hker_eq : π.ker = π_G.ker)
    [Fintype π.ker] [Fintype π_G.ker] :
    (∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π α u = sheetWeight F_sc π_G α u) ∧
    (∀ (β α : ℝ),
      sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α =
        sheetTamedCoverPlaq F_sc π_G L_grp.carrier.wilsonPlaq β α) := by
  have hsw : ∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π α u = sheetWeight F_sc π_G α u := by
    intro α u
    unfold sheetWeight
    congr 1
    let e : π.ker ≃ π_G.ker :=
      { toFun := fun z ↦ ⟨z.1, hker_eq ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, hker_eq.symm ▸ z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv e
      (fun z ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
      (fun z ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
      (fun _ ↦ rfl)
  refine ⟨hsw, fun β α ↦ funext fun u ↦ ?_⟩
  unfold sheetTamedCoverPlaq
  rw [hsw α u]
  congr 1
  rw [hcompat u, ← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]

/-!
## Section 3 (`NTCB3`): Small-Field Quartic + Sheet-Log Decomposition of `bridgeIIPlaqActionDiff` &
Good-Event `(d + 1)⁻⁶` Duhamel Shell Reduction
-/

/-- **`NTCB3a` (`bridgeIIPlaqActionDiff_smallField_and_quartic_laws` — zero open hypotheses):**
    Exact small-field decomposition of `bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
    β_sc g_sc` at the matched coupling `β_sc = killingCouplingRatio F_sc L * β_G + Δβ_1loop`
    (`0 < β_G`, `0 ≤ α`):
    1. **Exact constant-shifted decomposition:**
       `(bridgeIIPlaqActionDiff ... g_sc - (β_G * L.repDim - β_sc * d_sc)) =
         (β_sc * (d_sc - F_sc.wilsonPlaq g_sc) - β_G * (L.repDim - L.carrier.wilsonPlaq (π_G g_sc)))
           + Real.log (sheetWeight F_sc π_G α g_sc)`
       (note that `duhamelActionCovPair` is invariant under the additive constant
       `β_G * L.repDim - β_sc * d_sc`!);
    2. **Exact quadratic `O(β_G ‖X‖_F^2)` cancellation + quartic / `exp(-α δ_Z / 2)` bound:**
       Whenever `F_sc.rep.ρ g_sc = NormedSpace.exp X.1` (`X : F_sc.lieAlg`, `frobNorm X.1 ≤ 1`) and
       `(d_sc : ℝ) - F_sc.wilsonPlaq g_sc ≤ centralKernelPlaqGap F_sc π_G / 4`,
       `|(bridgeIIPlaqActionDiff ... g_sc - (β_G * L.repDim - β_sc * d_sc)) -
          (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2| ≤
         (β_G * (r_K * (d_sc / 24) * exp 1 + (L.repDim / 24) * exp (sqrt r_K) * r_K^2) +
           |Δβ_1loop| * (d_sc / 24) * exp 1) * frobNorm X.1 ^ 4 +
         ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2)))`. -/
theorem bridgeIIPlaqActionDiff_smallField_and_quartic_laws
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {β_G α β_sc Δβ_1loop : ℝ}
    (hβ : 0 < β_G) (hα : 0 ≤ α)
    (hβ_sc : β_sc = killingCouplingRatio F_sc L * β_G + Δβ_1loop) :
    let δ_Z := centralKernelPlaqGap F_sc π_G
    let r_K := killingCouplingRatio F_sc L
    (∀ u : G_sc,
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u -
          (β_G * (L.repDim : ℝ) - β_sc * (d_sc : ℝ)) =
        (β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) -
          β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u))) +
          Real.log (sheetWeight F_sc π_G α u)) ∧
    (∀ (X : F_sc.lieAlg), frobNorm X.1 ≤ 1 →
      ∀ {g_sc : G_sc}, F_sc.rep.ρ g_sc = NormedSpace.exp X.1 →
      (d_sc : ℝ) - F_sc.wilsonPlaq g_sc ≤ δ_Z / 4 →
      |(bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc g_sc -
          (β_G * (L.repDim : ℝ) - β_sc * (d_sc : ℝ))) -
          (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2| ≤
        (β_G * (r_K * ((d_sc : ℝ) / 24) * Real.exp 1 +
            ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) * r_K ^ 2) +
          |Δβ_1loop| * (((d_sc : ℝ) / 24) * Real.exp 1)) * frobNorm X.1 ^ 4 +
        ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2)))) := by
  intro δ_Z r_K
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π_G
  have hdecomp : ∀ u : G_sc,
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u -
          (β_G * (L.repDim : ℝ) - β_sc * (d_sc : ℝ)) =
        (β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) -
          β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u))) +
          Real.log (sheetWeight F_sc π_G α u) := by
    intro u
    unfold bridgeIIPlaqActionDiff
    have hl := hlog_bd.2.2 L.carrier.wilsonPlaq hβ α u
    linarith
  refine ⟨hdecomp, fun X hX1 {g_sc} hg_sc hsf ↦ ?_⟩
  rw [hdecomp g_sc]
  have hmat_eq : L.carrier.wilsonPlaq (π_G g_sc) = matrixPlaq L (π g_sc) := by
    rw [hcompat g_sc, ← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]
  rw [hmat_eq]
  let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  have hπ_exp : (((π g_sc).1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (Φ X).1 := by
    have h1 := hΦ_props.1 X g_sc 1 (by simpa only [one_smul] using hg_sc)
    simpa only [one_smul] using h1
  have hkm := killingMatched_plaq_deficit_quartic_diff F_sc L Φ hΦ_props.2.1 β_G X hX1 hg_sc hπ_exp
  dsimp only at hkm
  rw [abs_of_pos hβ] at hkm
  -- Also bound `Δβ_1loop * ((d_sc - F_sc.wilsonPlaq g_sc) - (1/2) ‖X‖^2)`
  have hsc_q := faithful_exp_plaq_deficit_quartic_bound F_sc X.2 hg_sc
  have hexp_le : Real.exp (frobNorm X.1) ≤ Real.exp 1 := Real.exp_le_exp.mpr hX1
  have hsc_q1 : |((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2| ≤
      ((d_sc : ℝ) / 24) * Real.exp 1 * frobNorm X.1 ^ 4 := by
    refine hsc_q.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (pow_nonneg (frobNorm_nonneg _) 4)
  have hΔ_part : |Δβ_1loop * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
        (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2| ≤
      |Δβ_1loop| * (((d_sc : ℝ) / 24) * Real.exp 1) * frobNorm X.1 ^ 4 := by
    have heq : Δβ_1loop * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
          (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2 =
        Δβ_1loop * (((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) - (1 / 2 : ℝ) * frobNorm X.1 ^ 2) := by
      ring
    rw [heq, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsc_q1 (abs_nonneg _)
  have hlog_abs : |Real.log (sheetWeight F_sc π_G α g_sc)| ≤
      ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2))) := by
    have hb := hlog_bd.2.1 hα g_sc hsf
    rw [abs_of_nonpos hb.2]
    linarith [hb.1]
  set T₁ : ℝ := (r_K * β_G) * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
    β_G * ((L.repDim : ℝ) - matrixPlaq L (π g_sc))
  set T₂ : ℝ := Δβ_1loop * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
    (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2
  set T₃ : ℝ := Real.log (sheetWeight F_sc π_G α g_sc)
  have hsplit_alg : ((β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
        β_G * ((L.repDim : ℝ) - matrixPlaq L (π g_sc))) + T₃) -
        (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2 =
      T₁ + T₂ + T₃ := by
    dsimp only [T₁, T₂, T₃]; rw [hβ_sc]; ring
  rw [hsplit_alg]
  have htri : |T₁ + T₂ + T₃| ≤
      |T₁| + |T₂| + ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2))) :=
    (abs_add_le (T₁ + T₂) T₃).trans (add_le_add (abs_add_le T₁ T₂) hlog_abs)
  refine htri.trans (add_le_add ?_ le_rfl)
  dsimp only [T₁, T₂, r_K, killingCouplingRatio]
  calc |F_sc.c_R / killingRatio L * β_G * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
          β_G * ((L.repDim : ℝ) - matrixPlaq L (π g_sc))| +
        |Δβ_1loop * ((d_sc : ℝ) - F_sc.wilsonPlaq g_sc) -
          (1 / 2 : ℝ) * Δβ_1loop * frobNorm X.1 ^ 2|
      ≤ β_G * (F_sc.c_R / killingRatio L * ((d_sc : ℝ) / 24) * Real.exp 1 +
            ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt (F_sc.c_R / killingRatio L)) *
              (F_sc.c_R / killingRatio L) ^ 2) * frobNorm X.1 ^ 4 +
          |Δβ_1loop| * (((d_sc : ℝ) / 24) * Real.exp 1) * frobNorm X.1 ^ 4 :=
        add_le_add hkm hΔ_part
    _ = (β_G * (F_sc.c_R / killingRatio L * ((d_sc : ℝ) / 24) * Real.exp 1 +
            ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt (F_sc.c_R / killingRatio L)) *
              (F_sc.c_R / killingRatio L) ^ 2) +
          |Δβ_1loop| * (((d_sc : ℝ) / 24) * Real.exp 1)) * frobNorm X.1 ^ 4 := by ring

/-- **`NTCB3b` (`duhamelCov_shell_of_goodEvent_and_badTail` — zero open hypotheses):**
    Combines `QCCD3c` (`goodEvent_duhamelActionCovPair_split_le`) and `QCCD3a`
    (`plaqDistShell_card_le_and_duhamelCov_sum_le`) to bound the `[0, 1]` Duhamel plaquette-sum
    integral with **zero `M^4` torus-volume factor** whenever each plaquette `p` has measurable
    good event `G_good p` with `(d + 1)⁻⁶` good-event covariance and `(d + 1)⁻⁶` bad-event tail. -/
theorem duhamelCov_shell_of_goodEvent_and_badTail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A₀ A₁ Ψ : Ω → ℝ}
    (hA₀_m : AEStronglyMeasurable A₀ μ) (hA₁_m : AEStronglyMeasurable A₁ μ)
    (hΨ_m : AEStronglyMeasurable Ψ μ)
    {B₀ B₁ B_Ψ B_Y : ℝ}
    (hA₀_b : ∀ ω, |A₀ ω| ≤ B₀) (hA₁_b : ∀ ω, |A₁ ω| ≤ B₁)
    (hΨ_b : ∀ ω, |Ψ ω| ≤ B_Ψ)
    {n M : ℕ} [NeZero M] (hn : 0 < n) (x : Fin n → Site4D (cube4 M))
    (Y_p : Plaquette4D (cube4 M) → Ω → ℝ)
    (hY_m : ∀ p, AEStronglyMeasurable (Y_p p) μ)
    (hY_b : ∀ (p : Plaquette4D (cube4 M)) (ω : Ω), |Y_p p ω| ≤ B_Y)
    (G_good : Plaquette4D (cube4 M) → Set Ω)
    (hG_meas : ∀ p, MeasurableSet (G_good p))
    {ε_good ε_tail : ℝ} (hε_good : 0 ≤ ε_good) (hε_tail : 0 ≤ ε_tail)
    (hgood_cov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M),
      |duhamelActionExpect μ A₀ A₁
        ((G_good p).indicator (fun ω ↦
          (Ψ ω - duhamelActionExpect μ A₀ A₁ Ψ t) *
            (Y_p p ω - duhamelActionExpect μ A₀ A₁ (Y_p p) t))) t| ≤
        ε_good / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6)
    (hbad_tail : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M),
      4 * B_Ψ * B_Y * duhamelActionExpect μ A₀ A₁ ((G_good p)ᶜ.indicator (fun _ ↦ 1)) t ≤
        ε_tail / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6) :
    |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t| ≤
      6 * (n : ℝ) *
        (∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6) *
        (ε_good + ε_tail) := by
  refine plaqDistShell_card_le_and_duhamelCov_sum_le.2.2 μ A₀ A₁ Ψ hn x Y_p
    (add_nonneg hε_good hε_tail) fun t ht p ↦ ?_
  have hsplit := goodEvent_duhamelActionCovPair_split_le μ hA₀_m hA₁_m hΨ_m (hY_m p)
    hA₀_b hA₁_b hΨ_b (hY_b p) (hG_meas p) t
  calc |duhamelActionCovPair μ A₀ A₁ Ψ (Y_p p) t|
      ≤ ε_good / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6 +
          ε_tail / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6 :=
        hsplit.trans (add_le_add (hgood_cov t ht p) (hbad_tail t ht p))
    _ = (ε_good + ε_tail) / ((plaqMinSiteDist M x p + 1 : ℕ) : ℝ) ^ 6 :=
        (add_div _ _ _).symm

/-!
## Section 4 (`NTCB4`): Bridge-II Operator Matching `ε_op` — Exact Cancellation of `Z_G - Z_sc`,
24-Face Quartic Residual `cubeQuarticDefectField`, and `n = 1` Duhamel + Cauchy–Schwarz Reduction
-/

/-- Uncentered 24-face dimension-8 curvature defect field `D_cube(x, U)` capturing the exact
    difference `(Z_G * plaqCubeCellField s_pull x U - Z_sc * plaqCubeCellField s_sc x U) -
    (Z_G - Z_sc)`, whose quadratic `O(a⁻⁴ ‖X_f‖_F^2)` continuum part vanishes identically. -/
def cubeQuarticDefectField
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G)
    (a : ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G_sc) : ℝ :=
  -(a⁻¹ ^ 4 / 24) * ∑ f : CubeFace4D,
    ((killingRatio L)⁻¹ *
        (1 - L.carrier.wilsonPlaq (π_G (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) /
          (L.repDim : ℝ)) -
      killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
        (1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) /
          (d_sc : ℝ))))

/-- **`NTCB4a` (`cubeQuarticDefectField_centering_and_quartic_bound` — zero open hypotheses):**
    1. **Exact uncentered split:**
       `Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) x U -
          Z_sc * plaqCubeCellField F_sc.wilsonPlaq x U =
         (Z_G - Z_sc) + cubeQuarticDefectField F_sc L π_G (a_lat m) x U`;
    2. **Exact cancellation of `Z_G - Z_sc` under `(F_sc.wilsonPlaq, β_sc)` centering:**
       `aff Z_G (fieldMean F_sc.wilsonPlaq β_sc N (plaqCubeCellField s_pull))
            (plaqCubeCellField s_pull) x U -
          faithfulRescaledCubeField F_sc Z_sc β_sc N x U =
         cubeQuarticDefectField F_sc L π_G (a_lat m) x U -
           fieldMean F_sc.wilsonPlaq β_sc N (cubeQuarticDefectField F_sc L π_G (a_lat m))`;
    3. **Exact 24-face quartic `O(a⁻⁴ ∑_f ‖X_f‖_F^4)` small-field bound (`QCUv1a`):**
       Whenever each face `f : CubeFace4D` at site `x` satisfies
       `F_sc.rep.ρ (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) = exp (X_f f).1` with
       `frobNorm (X_f f).1 ≤ 1`,
       `|cubeQuarticDefectField F_sc L π_G a x U| ≤
         (a⁻¹ ^ 4 / 24) * C_quart * ∑ f : CubeFace4D, frobNorm (X_f f).1 ^ 4`. -/
theorem cubeQuarticDefectField_centering_and_quartic_bound
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    let r_K := killingCouplingRatio F_sc L
    let C_quart : ℝ := ((L.repDim : ℝ) * killingRatio L)⁻¹ *
      (r_K * ((d_sc : ℝ) / 24) * Real.exp 1 +
        ((L.repDim : ℝ) / 24) * Real.exp (Real.sqrt r_K) * r_K ^ 2)
    (∀ (a_lat : ℕ → ℝ) (m : ℕ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G_sc),
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
      Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) x U -
          Z_sc * plaqCubeCellField F_sc.wilsonPlaq x U =
        (Z_G - Z_sc) + cubeQuarticDefectField F_sc L π_G (a_lat m) x U) ∧
    (∀ (a_lat : ℕ → ℝ) (m : ℕ) (β_sc : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      (x : Site4D N) (U : Link4D N → G_sc),
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
      let s_pull := L.carrier.wilsonPlaq ∘ π_G
      aff Z_G (fieldMean F_sc.wilsonPlaq β_sc N (plaqCubeCellField s_pull))
          (plaqCubeCellField s_pull) x U -
        faithfulRescaledCubeField F_sc Z_sc β_sc N x U =
      cubeQuarticDefectField F_sc L π_G (a_lat m) x U -
        fieldMean F_sc.wilsonPlaq β_sc N (cubeQuarticDefectField F_sc L π_G (a_lat m))) ∧
    (∀ (a : ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G_sc)
      (X_f : CubeFace4D → F_sc.lieAlg),
      (∀ f : CubeFace4D, frobNorm (X_f f).1 ≤ 1) →
      (∀ f : CubeFace4D,
        F_sc.rep.ρ (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) =
          NormedSpace.exp (X_f f).1) →
      |cubeQuarticDefectField F_sc L π_G a x U| ≤
        (|a|⁻¹ ^ 4 / 24) * C_quart * ∑ f : CubeFace4D, frobNorm (X_f f).1 ^ 4) := by
  intro r_K C_quart
  have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have hsG_1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) :=
    Aperanton.Peristrophe.wilsonPlaq_one L.carrier
  have hsF_1 : F_sc.wilsonPlaq 1 = (d_sc : ℝ) := (faithful_wilsonPlaq_laws F_sc).2.2.2.2.1
  have h1_split : ∀ (a_lat : ℕ → ℝ) (m : ℕ) {N : Fin 4 → ℕ} (x : Site4D N)
      (U : Link4D N → G_sc),
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
      Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) x U -
          Z_sc * plaqCubeCellField F_sc.wilsonPlaq x U =
        (Z_G - Z_sc) + cubeQuarticDefectField F_sc L π_G (a_lat m) x U := by
    intro a_lat m N x U Z_G Z_sc
    unfold plaqCubeCellField cubeQuarticDefectField
    dsimp only [Function.comp_apply, Z_G, Z_sc, canonicalCubeScale]
    rw [map_one, hsG_1, hsF_1]
    have h24 : (∑ _f : CubeFace4D, (1 : ℝ)) = 24 := by
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; norm_num
    have hdG_ne : (L.repDim : ℝ) ≠ 0 := hd_G_pos.ne'
    have hdF_ne : (d_sc : ℝ) ≠ 0 := hd_sc_pos.ne'
    set A : CubeFace4D → ℝ := fun f ↦
      1 - L.carrier.wilsonPlaq (π_G (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) /
        (L.repDim : ℝ)
    set B : CubeFace4D → ℝ := fun f ↦
      1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) / (d_sc : ℝ)
    have hp1 : (∑ f : CubeFace4D,
          L.carrier.wilsonPlaq (π_G (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) /
          (24 * (L.repDim : ℝ)) = 1 - (1 / 24 : ℝ) * ∑ f : CubeFace4D, A f := by
      have hA_sum : (∑ f : CubeFace4D, A f) = 24 - (∑ f : CubeFace4D,
          L.carrier.wilsonPlaq (π_G (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) /
          (L.repDim : ℝ) := by
        dsimp only [A]; rw [Finset.sum_sub_distrib, h24, ← Finset.sum_div]
      rw [hA_sum]; field_simp [hdG_ne]; ring
    have hp2 : (∑ f : CubeFace4D,
          F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) /
          (24 * (d_sc : ℝ)) = 1 - (1 / 24 : ℝ) * ∑ f : CubeFace4D, B f := by
      have hB_sum : (∑ f : CubeFace4D, B f) = 24 - (∑ f : CubeFace4D,
          F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) /
          (d_sc : ℝ) := by
        dsimp only [B]; rw [Finset.sum_sub_distrib, h24, ← Finset.sum_div]
      rw [hB_sum]; field_simp [hdF_ne]; ring
    have hsum_rhs : (∑ f : CubeFace4D, ((killingRatio L)⁻¹ * A f -
          killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * B f))) =
        (killingRatio L)⁻¹ * (∑ f : CubeFace4D, A f) -
          (killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹) * (∑ f : CubeFace4D, B f) := by
      have heq : (fun f : CubeFace4D ↦ (killingRatio L)⁻¹ * A f -
            killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * B f)) =
          fun f ↦ (killingRatio L)⁻¹ * A f -
            (killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹) * B f :=
        funext fun _ ↦ by ring
      rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4 * _ -
        killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (a_lat m)⁻¹ ^ 4) * _ =
      ((killingRatio L)⁻¹ * (a_lat m)⁻¹ ^ 4 -
        killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (a_lat m)⁻¹ ^ 4)) +
        -((a_lat m)⁻¹ ^ 4 / 24) * ∑ f : CubeFace4D,
          ((killingRatio L)⁻¹ * A f - killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * B f))
    rw [hp1, hp2, hsum_rhs]
    ring
  refine ⟨h1_split, ?_, ?_⟩
  · intro a_lat m β_sc N _ x U Z_G Z_sc s_pull
    have hsF_cont : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
    have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
    have hcG : Continuous (plaqCubeCellField s_pull (0 : Site4D N)) :=
      continuous_plaqCubeCellField hsP_cont 0
    have hcF : Continuous (plaqCubeCellField F_sc.wilsonPlaq (0 : Site4D N)) :=
      continuous_plaqCubeCellField hsF_cont 0
    have hD_eq : cubeQuarticDefectField F_sc L π_G (a_lat m) (0 : Site4D N) =
        fun V ↦ (Z_G * plaqCubeCellField s_pull 0 V -
          Z_sc * plaqCubeCellField F_sc.wilsonPlaq 0 V) - (Z_G - Z_sc) := by
      funext V
      have h0 := h1_split a_lat m (0 : Site4D N) V
      dsimp only [Z_G, Z_sc, s_pull] at h0 ⊢
      linarith
    have hmean_D : fieldMean F_sc.wilsonPlaq β_sc N (cubeQuarticDefectField F_sc L π_G (a_lat m)) =
        Z_G * fieldMean F_sc.wilsonPlaq β_sc N (plaqCubeCellField s_pull) -
          Z_sc * fieldMean F_sc.wilsonPlaq β_sc N (plaqCubeCellField F_sc.wilsonPlaq) -
          (Z_G - Z_sc) := by
      unfold fieldMean
      rw [hD_eq]
      have hsub1 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_sc N
        (F := fun V ↦ Z_G * plaqCubeCellField s_pull 0 V -
          Z_sc * plaqCubeCellField F_sc.wilsonPlaq 0 V)
        (F' := fun _ ↦ Z_G - Z_sc)
        ((continuous_const.mul hcG).sub (continuous_const.mul hcF)) continuous_const
      have hsub2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_sc N
        (F := fun V ↦ Z_G * plaqCubeCellField s_pull 0 V)
        (F' := fun V ↦ Z_sc * plaqCubeCellField F_sc.wilsonPlaq 0 V)
        (continuous_const.mul hcG) (continuous_const.mul hcF)
      have hc_const := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_cont β_sc N
        (Z_G - Z_sc)
      have hmG := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β_sc N
        Z_G (plaqCubeCellField s_pull 0)
      have hmF := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β_sc N
        Z_sc (plaqCubeCellField F_sc.wilsonPlaq 0)
      rw [hsub1, hsub2, hc_const, hmG, hmF]
    unfold faithfulRescaledCubeField aff
    have hx := h1_split a_lat m x U
    dsimp only [Z_G, Z_sc, s_pull] at hx ⊢
    rw [hmean_D]
    linarith
  · intro a N x U X_f hXf_le1 hXf_exp
    let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
    have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
    have hq_all := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).2.2.2 Φ hΦ_props.2.1
    unfold cubeQuarticDefectField
    rw [abs_mul, abs_neg, abs_div, abs_pow, abs_inv, show |(24 : ℝ)| = 24 by norm_num]
    have hsum_le : |∑ f : CubeFace4D,
          ((killingRatio L)⁻¹ *
              (1 - L.carrier.wilsonPlaq
                (π_G (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (L.repDim : ℝ)) -
            killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
              (1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) /
                (d_sc : ℝ))))| ≤
        C_quart * ∑ f : CubeFace4D, frobNorm (X_f f).1 ^ 4 := by
      calc |∑ f : CubeFace4D, _|
          ≤ ∑ f : CubeFace4D,
              |(killingRatio L)⁻¹ *
                  (1 - L.carrier.wilsonPlaq
                    (π_G (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) /
                      (L.repDim : ℝ)) -
                killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
                  (1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) /
                    (d_sc : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ f : CubeFace4D, C_quart * frobNorm (X_f f).1 ^ 4 := by
            refine Finset.sum_le_sum fun f _ ↦ ?_
            set u_f := plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)
            have hmat : L.carrier.wilsonPlaq (π_G u_f) = matrixPlaq L (π u_f) := by
              rw [hcompat u_f, ← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq,
                wilsonPlaq_carrierOnto]
            rw [hmat]
            have hπ_exp : (((π u_f).1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
                Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (Φ (X_f f)).1 := by
              have h1 := hΦ_props.1 (X_f f) u_f 1 (by simpa only [one_smul] using hXf_exp f)
              simpa only [one_smul] using h1
            exact hq_all (X_f f) (hXf_le1 f) (hXf_exp f) hπ_exp
        _ = C_quart * ∑ f : CubeFace4D, frobNorm (X_f f).1 ^ 4 := (Finset.mul_sum _ _ _).symm
    calc |a|⁻¹ ^ 4 / 24 * |∑ f : CubeFace4D, _|
        ≤ |a|⁻¹ ^ 4 / 24 * (C_quart * ∑ f : CubeFace4D, frobNorm (X_f f).1 ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = |a|⁻¹ ^ 4 / 24 * C_quart * ∑ f : CubeFace4D, frobNorm (X_f f).1 ^ 4 := by ring

private lemma ymExpect4D_mono_ntcb
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F F' : (Link4D N → G) → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hle : ∀ U, F U ≤ F' U) :
    ymExpect4D G s β N F ≤ ymExpect4D G s β N F' := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hB_w := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hiF : Integrable (fun U ↦ wilsonBoltzmann4D s β U * F U) (linkHaar4D G N) :=
    (hB_w.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiF' : Integrable (fun U ↦ wilsonBoltzmann4D s β U * F' U) (linkHaar4D G N) :=
    (hB_w.mul hF').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold ymExpect4D
  exact div_le_div_of_nonneg_right
    (integral_mono hiF hiF' fun U ↦ mul_le_mul_of_nonneg_left (hle U) (Real.exp_pos _).le)
    hZ_pos.le

private lemma ymExpect4D_abs_mul_le_sqrt_ntcb
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {A B : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B) :
    |ymExpect4D G s β N (fun U ↦ A U * B U)| ≤
      Real.sqrt (ymExpect4D G s β N (fun U ↦ (A U) ^ 2)) *
        Real.sqrt (ymExpect4D G s β N (fun U ↦ (B U) ^ 2)) := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hEA_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ (A U) ^ 2) :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
  have hEB_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ (B U) ^ 2) :=
    div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
  set EA := ymExpect4D G s β N (fun U ↦ (A U) ^ 2)
  set EB := ymExpect4D G s β N (fun U ↦ (B U) ^ 2)
  set EAB := |ymExpect4D G s β N (fun U ↦ A U * B U)|
  have hB_w := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hEAB_le : EAB ≤ ymExpect4D G s β N (fun U ↦ |A U| * |B U|) := by
    dsimp only [EAB]
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hi1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (A U * B U)) (linkHaar4D G N) :=
      (hB_w.mul (hA.mul hB)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (|A U| * |B U|)) (linkHaar4D G N) :=
      (hB_w.mul (hA.abs.mul hB.abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hn := norm_integral_le_integral_norm (f := fun U ↦ wilsonBoltzmann4D s β U * (A U * B U))
      (μ := linkHaar4D G N)
    rw [Real.norm_eq_abs] at hn
    exact hn.trans (integral_mono hi1.norm hi2 fun U ↦ by
      have hw : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw])
  have hbound_eps : ∀ {ε : ℝ}, 0 < ε → EAB ≤ Real.sqrt (EA + ε) * Real.sqrt (EB + ε) :=
    fun {ε} hε ↦ by
      set sA := Real.sqrt (EA + ε)
      set sB := Real.sqrt (EB + ε)
      have hsA : 0 < sA := Real.sqrt_pos.mpr (by linarith)
      have hsB : 0 < sB := Real.sqrt_pos.mpr (by linarith)
      have hpt : ∀ U, |A U| * |B U| ≤
          (sB / (2 * sA)) * (A U) ^ 2 + (sA / (2 * sB)) * (B U) ^ 2 := fun U ↦ by
        set u := Real.sqrt (sB / sA) * |A U|
        set v := Real.sqrt (sA / sB) * |B U|
        have hsq : 0 ≤ u ^ 2 - 2 * u * v + v ^ 2 := by rw [← sub_sq]; exact sq_nonneg _
        have hu2 : u ^ 2 = (sB / sA) * (A U) ^ 2 := by
          dsimp only [u]; rw [mul_pow, Real.sq_sqrt (div_pos hsB hsA).le, sq_abs]
        have hv2 : v ^ 2 = (sA / sB) * (B U) ^ 2 := by
          dsimp only [v]; rw [mul_pow, Real.sq_sqrt (div_pos hsA hsB).le, sq_abs]
        have hprod : Real.sqrt (sB / sA) * Real.sqrt (sA / sB) = 1 := by
          rw [← Real.sqrt_mul (div_pos hsB hsA).le,
            div_mul_div_cancel₀ hsA.ne', div_self hsB.ne', Real.sqrt_one]
        have huv : 2 * u * v = 2 * (|A U| * |B U|) := by
          dsimp only [u, v]
          calc 2 * (Real.sqrt (sB / sA) * |A U|) * (Real.sqrt (sA / sB) * |B U|)
              = 2 * (Real.sqrt (sB / sA) * Real.sqrt (sA / sB)) * (|A U| * |B U|) := by ring
            _ = 2 * (|A U| * |B U|) := by rw [hprod, mul_one]
        rw [hu2, hv2, huv] at hsq
        have hid : (sB / sA) * (A U) ^ 2 - 2 * (|A U| * |B U|) + (sA / sB) * (B U) ^ 2 =
            2 * ((sB / (2 * sA)) * (A U) ^ 2 + (sA / (2 * sB)) * (B U) ^ 2 - |A U| * |B U|) := by
          ring
        rw [hid] at hsq
        linarith
      have hm := ymExpect4D_mono_ntcb hs β (hA.abs.mul hB.abs)
        ((continuous_const.mul (hA.pow 2)).add (continuous_const.mul (hB.pow 2))) hpt
      have hlin : ymExpect4D G s β N
            (fun U ↦ (sB / (2 * sA)) * (A U) ^ 2 + (sA / (2 * sB)) * (B U) ^ 2) =
          (sB / (2 * sA)) * EA + (sA / (2 * sB)) * EB := by
        rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
          (F := fun U ↦ (sB / (2 * sA)) * (A U) ^ 2)
          (F' := fun U ↦ (sA / (2 * sB)) * (B U) ^ 2)
          (continuous_const.mul (hA.pow 2)) (continuous_const.mul (hB.pow 2)),
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
      have hle_eps : (sB / (2 * sA)) * EA + (sA / (2 * sB)) * EB ≤
          (sB / (2 * sA)) * (EA + ε) + (sA / (2 * sB)) * (EB + ε) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hEA_sq : EA + ε = sA ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have hEB_sq : EB + ε = sB ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have hrhs : (sB / (2 * sA)) * (EA + ε) + (sA / (2 * sB)) * (EB + ε) = sA * sB := by
        rw [hEA_sq, hEB_sq]; field_simp [hsA.ne', hsB.ne']; ring
      exact hEAB_le.trans ((hm.trans_eq hlin).trans (hle_eps.trans_eq hrhs))
  have hinv0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htA : Tendsto (fun k : ℕ ↦ Real.sqrt (EA + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (Real.sqrt EA)) := by
    have hsum : Tendsto (fun k : ℕ ↦ EA + 1 / ((k : ℝ) + 1)) atTop (𝓝 EA) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv0
    exact (Real.continuous_sqrt.tendsto EA).comp hsum
  have htB : Tendsto (fun k : ℕ ↦ Real.sqrt (EB + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (Real.sqrt EB)) := by
    have hsum : Tendsto (fun k : ℕ ↦ EB + 1 / ((k : ℝ) + 1)) atTop (𝓝 EB) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv0
    exact (Real.continuous_sqrt.tendsto EB).comp hsum
  exact ge_of_tendsto' (htA.mul htB) fun k ↦ hbound_eps (by positivity)

/-- **`NTCB4b` (`operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2` — zero open hypotheses):**
    Reduces the `n`-point Bridge-II operator-matching difference
    `|siteCorr F_sc.wilsonPlaq β_sc (cube4 M) a φ_tamed n y -
      siteCorr F_sc.wilsonPlaq β_sc (cube4 M) a (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 M))
      n y|`
    with **zero `M^4` torus-volume factor** and **zero `O(a^{-4(n-1)})` spectator sup-norms** to:
    1. `6 * S_inf * ε_cov1` from the `n = 1` `(d + 1)⁻⁶` Bridge-II Duhamel shell bound on
       `Z_G * plaqCubeCellField s_pull 0` (`QDBD3a` + `QCCD3a`);
    2. `Real.sqrt (E_{β_sc}[(D_cube 0 - E[D_cube 0])^2])` (using exact lattice translation
       invariance of `ymExpect4D` on `cube4 M`);
    3. `L^2` spectator bound `M_spec` on hybrid products of `φ_tamed` and
       `faithfulRescaledCubeField`. -/
theorem operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    [Fintype π_G.ker]
    (a_lat : ℕ → ℝ) (m : ℕ) (β_G α β_sc : ℝ)
    {M : ℕ} [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n)
    {ε_cov1 M_spec : ℝ} (hε_cov1 : 0 ≤ ε_cov1) (hM_spec : 0 ≤ M_spec)
    (hcov1_shell : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M),
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
      |duhamelActionCovPair (linkHaar4D G_sc (cube4 M))
        (wilsonAction4D F_sc.wilsonPlaq β_sc)
        (wilsonAction4D s_tamed β_G)
        (fun U ↦ Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U)
        (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
          (plaquetteHolonomy4D U p)) t| ≤
        ε_cov1 / ((plaqMinSiteDist M (fun _ : Fin 1 ↦ (0 : Site4D (cube4 M))) p + 1 : ℕ) : ℝ) ^ 6)
    (hspec_l2 : ∀ k : Fin n,
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
      let φ_tamed := aff Z_G (fieldMean s_tamed β_G (cube4 M)
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
      let φ_sc := faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 M)
      let x_y : Fin n → Site4D (cube4 M) := fun i ↦ idxSite (cube4 M) (cellIdx a n y i)
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (∏ i ∈ Finset.univ.erase k,
          (if i.1 < k.1 then φ_tamed (x_y i) U else φ_sc (x_y i) U)) ^ 2) ≤ M_spec ^ 2) :
    let Z_G := canonicalCubeScale (killingRatio L) a_lat m
    let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
    let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
    let φ_tamed := aff Z_G (fieldMean s_tamed β_G (cube4 M)
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
    let φ_sc := faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 M)
    let D_ctr : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
      fun z U ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) z U -
        fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (cubeQuarticDefectField F_sc L π_G (a_lat m))
    let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
    |siteCorr F_sc.wilsonPlaq β_sc (cube4 M) a φ_tamed n y -
      siteCorr F_sc.wilsonPlaq β_sc (cube4 M) a φ_sc n y| ≤
      (n : ℝ) * M_spec *
        (6 * S_inf * ε_cov1 +
          Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦ (D_ctr 0 U) ^ 2))) := by
  intro Z_G Z_sc s_tamed φ_tamed φ_sc D_ctr S_inf
  have hsF_cont : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
  have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
  -- Step 1: Bound the deterministic scalar mean shift `|δ_μ| ≤ 6 * S_inf * ε_cov1`
  let δ_μ : ℝ := Z_G * (fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull) -
    fieldMean s_tamed β_G (cube4 M) (plaqCubeCellField s_pull))
  have hδμ_le : |δ_μ| ≤ 6 * S_inf * ε_cov1 := by
    have hΨ1_cont : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
        Z_G * plaqCubeCellField s_pull 0 U) :=
      continuous_const.mul (continuous_plaqCubeCellField hsP_cont 0)
    have hduh1 := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
      F_sc π_G hsP_cont β_G α β_sc (M := M) hΨ1_cont
    dsimp only at hduh1
    have hexp_eq : ymExpect4D G_sc s_tamed β_G (cube4 M)
          (fun U ↦ Z_G * plaqCubeCellField s_pull 0 U) -
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun U ↦ Z_G * plaqCubeCellField s_pull 0 U) = -δ_μ := by
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
      dsimp only [δ_μ]; unfold fieldMean; ring
    rw [hexp_eq] at hduh1
    have h1_shell := plaqDistShell_card_le_and_duhamelCov_sum_le.2.2
      (linkHaar4D G_sc (cube4 M))
      (wilsonAction4D F_sc.wilsonPlaq β_sc)
      (wilsonAction4D s_tamed β_G)
      (fun U ↦ Z_G * plaqCubeCellField s_pull 0 U)
      Nat.one_pos (fun _ : Fin 1 ↦ (0 : Site4D (cube4 M)))
      (fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
        (plaquetteHolonomy4D U p))
      hε_cov1 hcov1_shell
    rw [Nat.cast_one, mul_one] at h1_shell
    have habs_eq : |δ_μ| = |∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M),
        duhamelActionCovPair (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D F_sc.wilsonPlaq β_sc)
          (wilsonAction4D s_tamed β_G)
          (fun U ↦ Z_G * plaqCubeCellField s_pull 0 U)
          (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
            (plaquetteHolonomy4D U p)) t| := by
      rw [← abs_neg δ_μ]
      exact congrArg abs hduh1
    rw [habs_eq]
    exact h1_shell
  -- Step 2: Pointwise identity `φ_tamed z U - φ_sc z U = δ_μ + D_ctr z U`
  have hcent := (cubeQuarticDefectField_centering_and_quartic_bound F_sc L π_G hπG_cont
    π hπ_cont hπ_surj hker_fin hcompat).2.1 a_lat m β_sc (N := cube4 M)
  have hdiff_pt : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      φ_tamed z U - φ_sc z U = δ_μ + D_ctr z U := by
    intro z U
    have hz := hcent z U
    dsimp only [φ_tamed, φ_sc, δ_μ, D_ctr, Z_G, Z_sc, s_pull] at hz ⊢
    unfold aff at hz ⊢
    linarith
  -- Step 3: Translation invariance of `E[(D_ctr z)^2] = E[(D_ctr 0)^2]` and `E[(δ_μ + D_ctr z)^2]`
  have hD_cont : ∀ z : Site4D (cube4 M), Continuous (D_ctr z) := fun z ↦ by
    dsimp only [D_ctr]
    unfold cubeQuarticDefectField
    refine (continuous_const.mul (continuous_finsetSum _ fun f _ ↦ ?_)).sub continuous_const
    exact (continuous_const.mul (continuous_const.sub
      ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
  have hD_shift : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      D_ctr z (shiftConfig z U) = D_ctr 0 U := by
    intro z U
    dsimp only [D_ctr]
    congr 1
    unfold cubeQuarticDefectField
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hsh : plaquetteHolonomy4D (shiftConfig z U) (cubeShiftSite z f.1.1, f.1.2) =
        plaquetteHolonomy4D U (cubeShiftSite 0 f.1.1, f.1.2) := by
      have hsite : cubeShiftSite z f.1.1 = cubeShiftSite (0 : Site4D (cube4 M)) f.1.1 + z := by
        rw [← cubeShiftSite_add, zero_add]
      rw [hsite, plaquetteHolonomy4D_shiftConfig]
    rw [hsh]
  have hD_l2_z : ∀ z : Site4D (cube4 M),
      Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ (δ_μ + D_ctr z U) ^ 2)) ≤
        |δ_μ| + Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (D_ctr 0 U) ^ 2)) := by
    intro z
    -- Since `E[D_ctr 0] = 0`, `E[(δ_μ + D_ctr z)^2] = δ_μ^2 + E[(D_ctr 0)^2]`.
    have hshift_exp : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (δ_μ + D_ctr z U) ^ 2) =
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (δ_μ + D_ctr 0 U) ^ 2) := by
      rw [← Aperanton.Peristrophe.ymExpect4D_shiftConfig F_sc.wilsonPlaq β_sc z
        (fun U ↦ (δ_μ + D_ctr z U) ^ 2)]
      exact congrArg (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M))
        (funext fun U ↦ by rw [hD_shift z U])
    rw [hshift_exp]
    -- Use `D_ctr 0` mean zero: `ymExpect4D ... (D_ctr 0) = 0`!
    have hD0_mean : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (D_ctr 0) = 0 := by
      dsimp only [D_ctr]
      have h0c : Continuous
          (cubeQuarticDefectField F_sc L π_G (a_lat m) (0 : Site4D (cube4 M))) := by
        unfold cubeQuarticDefectField
        refine continuous_const.mul (continuous_finsetSum _ fun f _ ↦ ?_)
        exact (continuous_const.mul (continuous_const.sub
          ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
          (continuous_const.mul (continuous_const.mul (continuous_const.sub
            ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_sc (cube4 M)
        h0c continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_cont β_sc (cube4 M)]
      unfold fieldMean; ring
    have hexpand : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
          (fun U ↦ (δ_μ + D_ctr 0 U) ^ 2) =
        δ_μ ^ 2 + ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ (D_ctr 0 U) ^ 2) := by
      have hpt : (fun U ↦ (δ_μ + D_ctr 0 U) ^ 2) =
          fun U ↦ (δ_μ ^ 2 + (2 * δ_μ) * D_ctr 0 U) + (D_ctr 0 U) ^ 2 :=
        funext fun _ ↦ by ring
      have hadd1 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hsF_cont β_sc (cube4 M)
        (F := fun U ↦ δ_μ ^ 2 + (2 * δ_μ) * D_ctr 0 U)
        (F' := fun U ↦ (D_ctr 0 U) ^ 2)
        (continuous_const.add (continuous_const.mul (hD_cont 0))) ((hD_cont 0).pow 2)
      have hadd2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hsF_cont β_sc (cube4 M)
        (F := fun _ ↦ δ_μ ^ 2)
        (F' := fun U ↦ (2 * δ_μ) * D_ctr 0 U)
        continuous_const (continuous_const.mul (hD_cont 0))
      have hc_d := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hsF_cont β_sc (cube4 M)
        (δ_μ ^ 2)
      have hm_d := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq
        β_sc (cube4 M) (2 * δ_μ) (D_ctr 0)
      rw [hpt, hadd1, hadd2, hc_d, hm_d, hD0_mean, mul_zero, add_zero]
    rw [hexpand]
    set V_D := ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ (D_ctr 0 U) ^ 2)
    have hVD_nn : 0 ≤ V_D :=
      div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (wilsonPartition4D_pos G_sc hsF_cont β_sc (cube4 M)).le
    have hrhs_nn : 0 ≤ |δ_μ| + Real.sqrt V_D := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hsq_r : (|δ_μ| + Real.sqrt V_D) ^ 2 =
        δ_μ ^ 2 + V_D + 2 * |δ_μ| * Real.sqrt V_D := by
      calc (|δ_μ| + Real.sqrt V_D) ^ 2
          = |δ_μ| ^ 2 + (Real.sqrt V_D) ^ 2 + 2 * |δ_μ| * Real.sqrt V_D := by ring
        _ = δ_μ ^ 2 + V_D + 2 * |δ_μ| * Real.sqrt V_D := by
            rw [sq_abs, Real.sq_sqrt hVD_nn]
    rw [hsq_r]
    have hcr : 0 ≤ 2 * |δ_μ| * Real.sqrt V_D := by positivity
    linarith
  -- Step 4: Hybrid telescope over `k = 0 .. n`
  let x_y : Fin n → Site4D (cube4 M) := fun i ↦ idxSite (cube4 M) (cellIdx a n y i)
  have hφt_cont : ∀ z, Continuous (φ_tamed z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsP_cont z).sub continuous_const)
  have hφs_cont : ∀ z, Continuous (φ_sc z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsF_cont z).sub continuous_const)
  let stageP : ℕ → (Link4D (cube4 M) → G_sc) → ℝ := fun r U ↦
    ∏ i : Fin n, (if i.1 < r then φ_tamed (x_y i) U else φ_sc (x_y i) U)
  set B_step : ℝ := M_spec *
    (6 * S_inf * ε_cov1 +
      Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ (D_ctr 0 U) ^ 2)))
  have hrec : ∀ r : ℕ, r ≤ n →
      |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r) -
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP 0)| ≤
        (r : ℝ) * B_step := by
    intro r
    induction r with
    | zero =>
        intro _; rw [sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ r ih =>
        intro hr1
        have hr : r < n := Nat.lt_of_succ_le hr1
        let k₀ : Fin n := ⟨r, hr⟩
        let Spec_r : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
          ∏ i ∈ Finset.univ.erase k₀,
            (if i.1 < r then φ_tamed (x_y i) U else φ_sc (x_y i) U)
        have hSpec_c : Continuous Spec_r :=
          continuous_finsetProd _ fun i _ ↦ by
            split_ifs
            · exact hφt_cont (x_y i)
            · exact hφs_cont (x_y i)
        have hst_diff : ∀ U, stageP (r + 1) U - stageP r U =
            (δ_μ + D_ctr (x_y k₀) U) * Spec_r U := fun U ↦ by
          dsimp only [stageP]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
          have hk1 : (if k₀.1 < r + 1 then φ_tamed (x_y k₀) U else φ_sc (x_y k₀) U) =
              φ_tamed (x_y k₀) U := by simp [k₀]
          have hk0 : (if k₀.1 < r then φ_tamed (x_y k₀) U else φ_sc (x_y k₀) U) =
              φ_sc (x_y k₀) U := by simp [k₀]
          have her : (∏ i ∈ Finset.univ.erase k₀,
                (if i.1 < r + 1 then φ_tamed (x_y i) U else φ_sc (x_y i) U)) = Spec_r U := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i.1 ≠ r := fun hv ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hv)
            have hiff : (i.1 < r + 1) ↔ (i.1 < r) := by omega
            by_cases hlt : i.1 < r
            · simp only [hlt, hiff.mpr hlt, ↓reduceIte]
            · have hnl : ¬ i.1 < r + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hnl, ↓reduceIte]
          rw [hk1, hk0, her, ← sub_mul, hdiff_pt (x_y k₀) U]
        have hexp_sub : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r) =
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              (fun U ↦ (δ_μ + D_ctr (x_y k₀) U) * Spec_r U) := by
          have hc1 : Continuous (stageP (r + 1)) :=
            continuous_finsetProd _ fun i _ ↦ by
              split_ifs
              · exact hφt_cont _
              · exact hφs_cont _
          have hc0 : Continuous (stageP r) :=
            continuous_finsetProd _ fun i _ ↦ by
              split_ifs
              · exact hφt_cont _
              · exact hφs_cont _
          rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_sc (cube4 M)
            hc1 hc0]
          exact congrArg (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)) (funext hst_diff)
        have hcs := ymExpect4D_abs_mul_le_sqrt_ntcb hsF_cont β_sc
          (A := fun U ↦ δ_μ + D_ctr (x_y k₀) U) (B := Spec_r)
          (continuous_const.add (hD_cont (x_y k₀))) hSpec_c
        have hsp_le : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦ (Spec_r U) ^ 2)) ≤ M_spec := by
          rw [← Real.sqrt_sq hM_spec]
          exact Real.sqrt_le_sqrt (hspec_l2 k₀)
        have hd_le : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦ (δ_μ + D_ctr (x_y k₀) U) ^ 2)) ≤
            6 * S_inf * ε_cov1 +
              Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                (fun U ↦ (D_ctr 0 U) ^ 2)) :=
          (hD_l2_z (x_y k₀)).trans (add_le_add hδμ_le le_rfl)
        have hstep_le : |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r)| ≤ B_step := by
          rw [hexp_sub]
          calc |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                (fun U ↦ (δ_μ + D_ctr (x_y k₀) U) * Spec_r U)|
              ≤ Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                  (fun U ↦ (δ_μ + D_ctr (x_y k₀) U) ^ 2)) *
                Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                  (fun U ↦ (Spec_r U) ^ 2)) := hcs
            _ ≤ (6 * S_inf * ε_cov1 +
                  Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                    (fun U ↦ (D_ctr 0 U) ^ 2))) * M_spec :=
                mul_le_mul hd_le hsp_le (Real.sqrt_nonneg _) (by positivity)
            _ = B_step := by dsimp only [B_step]; ring
        have hprev := ih hr.le
        have htri := (abs_sub_le
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)))
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r))
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP 0))).trans
          (add_le_add hstep_le hprev)
        exact htri.trans_eq (by push_cast; ring)
  have hsn : stageP n = fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  have hs0 : stageP 0 = fun U ↦ ∏ i : Fin n, φ_sc (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp
  unfold siteCorr siteCorrSites
  change |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U) -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (fun U ↦ ∏ i : Fin n, φ_sc (x_y i) U)| ≤ _
  rw [← hsn, ← hs0]
  exact (hrec n le_rfl).trans_eq (by dsimp only [B_step]; ring)

/-!
## Section 5 (`NTCB5`): Master Non-Simply-Connected Synthesis Weld into `QCCD4a` /
`Layer3AQuotientTransferContract`, All-10-Quotient-Family Package, and `29 / 48 ≠ 0` Foil
-/

/-- **`NTCB5a` (`nonTrivialCenter_layer3A_of_localized_collar_shell_and_quarticVar`):**
    Welds `superAlphaSchedule` (`NTCB2a`), `(d + 1)⁻⁶` good-event + bad-tail Duhamel shells
    (`NTCB3b`), and `n = 1` Duhamel + quartic `D_cube` variance operator matching (`NTCB4b`)
    directly into `QCCD4a` (`quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov`), yielding the
    full quarter-box `offDiagShell4D n δ` `siteCorr` transfer at
    `Δβ_1loop = hasenfratzOneLoopShift`. -/
theorem nonTrivialCenter_layer3A_of_localized_collar_shell_and_quarticVar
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
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_cent : π.ker ≤ Subgroup.center G_sc) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L))
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hloc_ntcb :
      let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
      let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
      let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₁ : ℕ} [NeZero M₁]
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
        (∃ L_box : ℕ,
          (∃ z : π_G.ker, z ≠ 1) →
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
                        Real.exp (-(freeAlphaSchedule δ_Z a_lat (4 * n) m * (δ_Z / 2))))) ∧
        (∃ ε_cov1 : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_cov1 m) ∧ Tendsto ε_cov1 atTop (𝓝 0) ∧
          (∀ᶠ m : ℕ in atTop,
            let N_m := twoLoopTorusSide M₁ K m
            let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
              L.carrier.wilsonPlaq (β_G m) (α_seq m)
            let Z_G := canonicalCubeScale (killingRatio L) a_lat m
            have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
              |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                (wilsonAction4D s_tamed (β_G m))
                (fun U ↦ Z_G * plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G) 0 U)
                (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                  L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
                  (plaquetteHolonomy4D U p)) t| ≤
                ε_cov1 m /
                  ((plaqMinSiteDist N_m (fun _ : Fin 1 ↦ (0 : Site4D (cube4 N_m))) p + 1 : ℕ) :
                    ℝ) ^ 6) ∧
          Tendsto (fun m : ℕ ↦
            let N_m := twoLoopTorusSide M₁ K m
            have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
              (fun U ↦ (cubeQuarticDefectField F_sc L π_G (a_lat m) 0 U -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (cubeQuarticDefectField F_sc L π_G (a_lat m))) ^ 2))
            atTop (𝓝 0)) ∧
        (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ (ε_cov : ℕ → ℝ) (M_spec : ℝ),
            (∀ m : ℕ, 0 ≤ ε_cov m) ∧ Tendsto ε_cov atTop (𝓝 0) ∧ 0 ≤ M_spec ∧
            (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
              let N_m := twoLoopTorusSide M₁ K m
              let s_tamed := @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                L.carrier.wilsonPlaq (β_G m) (α_seq m)
              let Z_G := canonicalCubeScale (killingRatio L) a_lat m
              let Z_sc := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
              let φ_tamed := aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
              let φ_sc := faithfulRescaledCubeField F_sc Z_sc (β_sc m) (cube4 N_m)
              let x_y : Fin n → Site4D (cube4 N_m) :=
                fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) n y i)
              have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
              (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
                |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
                  (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                  (wilsonAction4D s_tamed (β_G m))
                  (fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U)
                  (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
                    (plaquetteHolonomy4D U p)) t| ≤
                  ε_cov m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) ∧
              (∀ k : Fin n,
                ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                  (fun U ↦ (∏ i ∈ Finset.univ.erase k,
                    (if i.1 < k.1 then φ_tamed (x_y i) U else φ_sc (x_y i) U)) ^ 2) ≤
                  M_spec ^ 2)))) :
    ∃ Δβ_1loop : ℝ,
      ∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
        (_hδ_zero : Tendsto δβ atTop (𝓝 0))
        (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
        (_hcold_sc : ∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80),
        let β_G := twoLoopBetaSchedule G L β_cross δβ
        let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
        let Z_sc := fun m : ℕ ↦
          killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              (∀ i : Fin n,
                euclidNormSq4 (y i) ≤
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
              |siteCorr L.carrier.wilsonPlaq (β_G m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (β_G m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
  refine quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov L_sc F_sc L π_G π
    hπG_cont hπG_surj hπG_cent hπG_ker_fin hπG_haar
    hπ_cont hπ_surj hπ_cent hπ_ker_fin hπ_haar hcompat ?_
  intro Δβ_1loop iFinKerG δ_Z ℓ_conf hℓ M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold_sc
  have : NeZero M₁ := iM₁
  obtain ⟨⟨L_box, hbI⟩, ⟨ε_cov1, hε1_nn, hε1_zero, hcov1_ev, hvar_zero⟩, hbII_n⟩ :=
    hloc_ntcb hℓ hβc hδ_lo hδ_zero K hK_top hcold_sc
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let α_seq := superAlphaSchedule δ_Z a_lat
  refine ⟨L_box, α_seq, hbI, fun ⦃n⦄ hn {δ} hδ ↦ ?_⟩
  obtain ⟨ε_cov, M_spec, hε_cov_nn, hε_cov0, hM_spec_nn, hn_ev⟩ := hbII_n hn hδ
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  let varSeq : ℕ → ℝ := fun m ↦
    let N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    ymExpect4D G_sc F_sc.wilsonPlaq
      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
      (cube4 N_m)
      (fun U ↦ (cubeQuarticDefectField F_sc L π_G (a_lat m) 0 U -
        fieldMean F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (cube4 N_m) (cubeQuarticDefectField F_sc L π_G (a_lat m))) ^ 2)
  let ε_op : ℕ → ℝ := fun m ↦
    (n : ℝ) * M_spec * (6 * S_inf * ε_cov1 m + Real.sqrt (varSeq m))
  have hε_op0 : Tendsto ε_op atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ 6 * S_inf * ε_cov1 m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε1_zero.const_mul (6 * S_inf)
    have h2 : Tendsto (fun m ↦ Real.sqrt (varSeq m)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hvar_zero
      rw [Real.sqrt_zero] at hc
      exact hc
    have hsum := h1.add h2
    rw [add_zero] at hsum
    simpa only [mul_zero] using hsum.const_mul ((n : ℝ) * M_spec)
  refine ⟨ε_cov, ε_op, hε_cov_nn, hε_cov0, hε_op0, ?_, ?_⟩
  · filter_upwards [hn_ev] with m hm y hy_sh hy_bl
    exact (hm y hy_sh hy_bl).1
  · filter_upwards [hcov1_ev, hn_ev] with m hm1 hm_n y hy_sh hy_bl
    let N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    exact @operatorMatch_siteCorr_of_meanDuhamel_and_quarticL2 G_sc G
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      d_sc F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat iFinKerG
      a_lat m (twoLoopBetaSchedule G L β_cross δβ m) (α_seq m)
      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
      N_m _ (a_lat m) n y (ε_cov1 m) M_spec (hε1_nn m) hM_spec_nn
      hm1 (hm_n y hy_sh hy_bl).2

/-- **`NTCB5b` (`tenQuotientFamilies_layer3A_localized_synthesis`):**
    Instantiates `NTCB1` + `NTCB5a` across **all `10` non-simply-connected constructors
    `F : CompactSimpleGaugeFamily` (`2 ≤ F.pi1Order`)**, providing `(G_F, L_F, G_sc, L_sc, F_sc,
    π_G, π)` with `2 ≤ Fintype.card π_G.ker`, `0 < centralKernelPlaqGap`, exact
    `hasenfratzOneLoopShift` 1-loop cancellation, and the localized `NTCB5a` reduction of
    `Layer3AQuotientTransferContract`. -/
theorem tenQuotientFamilies_layer3A_localized_synthesis
    (F : CompactSimpleGaugeFamily) (hquot : 2 ≤ F.pi1Order) :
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
      (_hπG_cont : Continuous π_G) (_hπG_surj : Function.Surjective π_G)
      (_hπG_cent : π_G.ker ≤ Subgroup.center G_sc) (_hπG_fin : (π_G.ker : Set G_sc).Finite)
      (_hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G_F)
      (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
      (_hπ_cent : π.ker ≤ Subgroup.center G_sc) (hπ_fin : (π.ker : Set G_sc).Finite)
      (_hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L_F)),
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      ¬ SimplyConnectedSpace G_F ∧
      (∀ u : G_sc, π u = carrierOnto L_F (π_G u)) ∧
      (∃ z : π_G.ker, z ≠ 1) ∧
      (∀ {β_G : ℝ}, 0 < β_G → ∀ (X : F_sc.lieAlg),
        let Φ := coverLieEquiv F_sc L_F π hπ_cont hπ_surj hπ_fin
        (1 / 2 : ℝ) * hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin *
            frobNorm X.1 ^ 2 -
          (β_G / 24) * (1 / (2 * β_G)) *
            (∑ i : Fin (Aperanton.KillingBasisForceIdentity4D.lieDim L_F),
              (killingCouplingRatio F_sc L_F *
                  (Matrix.trace (quarticTadpoleCross X.1
                    ((Φ.symm (canonicalLieBasis L_F i)).1))).re -
                (Matrix.trace (quarticTadpoleCross (Φ X).1
                  (canonicalLieBasis L_F i).1)).re)) = 0) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, _,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
    π_G, π, hπ_cent, iFinG, iFinC,
    hq, hnot_sc, hπG_cont, hπG_surj, hπG_cent, hπG_haar,
    hπ_cont, hπ_surj, hcompat, hex_z, _, _, _, _, _, _⟩ :=
    tenQuotientFamilies_universalCover_monopole_and_tamed_rates F hquot
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
  let _ := iFinG; let _ := iFinC
  have hπG_fin : (π_G.ker : Set G_sc).Finite := Set.toFinite _
  have hπ_fin : (π.ker : Set G_sc).Finite := Set.toFinite _
  have honto_cont : Continuous (carrierOnto L_F) :=
    Continuous.subtype_mk (continuous_repToUnitaryHom L_F.carrier.rep) _
  have honto_surj : Function.Surjective (carrierOnto L_F) :=
    (repToUnitaryHom L_F.carrier.rep).rangeRestrict_surjective
  have honto_haar : Measure.map (carrierOnto L_F) (probHaar G_F) = probHaar (carrierRange L_F) :=
    probHaar_map_of_continuous_surjective (carrierOnto L_F) honto_cont honto_surj
  have hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L_F) := by
    have hcomp : (π : G_sc → carrierRange L_F) = carrierOnto L_F ∘ π_G := funext hcompat
    rw [hcomp, ← Measure.map_map honto_cont.measurable hπG_cont.measurable, hπG_haar, honto_haar]
  refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
    π_G, π, hπG_cont, hπG_surj, hπG_cent, hπG_fin, hπG_haar,
    hπ_cont, hπ_surj, hπ_cent, hπ_fin, hπ_haar,
    hq, hnot_sc, hcompat, hex_z, fun {β_G} hβ X ↦
      feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift F_sc L_F π hπ_cont hπ_surj hπ_fin
        hβ X⟩

/-- **`NTCB5c` (`su2_so3_wrong_amplitudeRatio_quadratic_noncancel_foil` — zero open hypotheses):**
    Two-sided control on `SU(2) → SO(3)` (`F₂ = sunFaithfulGaugeCarrier 2 le_rfl`,
    `L₃ = so3IsCompactConnectedSimpleLieGroup`, `killingAmplitudeRatio F₂ L₃ = 32 / 3 ≠ 1`):
    1. With `killingAmplitudeRatio F₂ L₃ = 32 / 3`, the quadratic Lie-algebra difference
       `(killingRatio L₃)⁻¹ * ((1 / 2) * frobNorm (Φ X).1 ^ 2 / 3) -
         killingAmplitudeRatio F₂ L₃ * ((F₂.c_R)⁻¹ * ((1 / 2) * frobNorm X.1 ^ 2 / 2))`
       cancels identically (`= 0`) for every `X : F₂.lieAlg`;
    2. Replacing `killingAmplitudeRatio F₂ L₃ = 32 / 3` by naive unit amplitude `1` leaves the
       exact non-zero quadratic residual `(29 / 48 : ℝ) * frobNorm X.1 ^ 2 ≠ 0` on every `X ≠ 0`
       in `F₂.lieAlg`. -/
theorem su2_so3_wrong_amplitudeRatio_quadratic_noncancel_foil :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    let hp := sun2ToSO3Carrier_continuous_surjective_finiteKer
    let Φ := coverLieEquiv F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2
    killingAmplitudeRatio F₂ L₃ = 32 / 3 ∧
    (∀ X : F₂.lieAlg,
      (killingRatio L₃)⁻¹ * (((1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2) / (L₃.repDim : ℝ)) -
        killingAmplitudeRatio F₂ L₃ *
          ((F₂.c_R)⁻¹ * (((1 / 2 : ℝ) * frobNorm X.1 ^ 2) / (2 : ℝ))) = 0) ∧
    (∀ X : F₂.lieAlg,
      (killingRatio L₃)⁻¹ * (((1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2) / (L₃.repDim : ℝ)) -
        1 * ((F₂.c_R)⁻¹ * (((1 / 2 : ℝ) * frobNorm X.1 ^ 2) / (2 : ℝ))) =
          (29 / 48 : ℝ) * frobNorm X.1 ^ 2) ∧
    (∀ X : F₂.lieAlg, X.1 ≠ 0 →
      (killingRatio L₃)⁻¹ * (((1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2) / (L₃.repDim : ℝ)) -
        1 * ((F₂.c_R)⁻¹ * (((1 / 2 : ℝ) * frobNorm X.1 ^ 2) / (2 : ℝ))) ≠ 0) := by
  intro F₂ L₃ hp Φ
  have hso3 := so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3
  have hkL : killingRatio L₃ = 1 := hso3.1
  have hcR : F₂.c_R = 4 := hso3.2.1
  have hamp : killingAmplitudeRatio F₂ L₃ = 32 / 3 := hso3.2.2.1
  have hd3 : (L₃.repDim : ℝ) = 3 := rfl
  have hΦ_props := coverLieEquiv_exp_and_commutator F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2
  have hsq : ∀ X : F₂.lieAlg, frobNorm (Φ X).1 ^ 2 = 4 * frobNorm X.1 ^ 2 := fun X ↦ by
    have hm := hΦ_props.2.2 X X
    change F₂.c_R * frobInner X.1 X.1 = killingRatio L₃ * frobInner (Φ X).1 (Φ X).1 at hm
    rw [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq, hcR, hkL] at hm
    linarith
  have hwrong : ∀ X : F₂.lieAlg,
      (killingRatio L₃)⁻¹ * (((1 / 2 : ℝ) * frobNorm (Φ X).1 ^ 2) / (L₃.repDim : ℝ)) -
        1 * ((F₂.c_R)⁻¹ * (((1 / 2 : ℝ) * frobNorm X.1 ^ 2) / (2 : ℝ))) =
          (29 / 48 : ℝ) * frobNorm X.1 ^ 2 := fun X ↦ by
    rw [hkL, hcR, hd3, hsq X]; ring
  refine ⟨hamp, fun X ↦ ?_, hwrong, fun X hX_ne ↦ ?_⟩
  · rw [hkL, hcR, hamp, hd3, hsq X]; ring
  · rw [hwrong X]
    have hfn_ne : frobNorm X.1 ≠ 0 := fun h0 ↦ hX_ne (frobNorm_eq_zero.mp h0)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hfn_ne)

end

end Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
