/-
  Aperanton/GroundedCubeScheduleWeld4D.lean

  ONE CONDITIONAL WELD: FROM THE TWO CROSSOVER BUNDLES AND THE TRANSFER BUNDLE ALONG A COLD CUBE
  SCHEDULE TO A CONTINUUM SCHWINGER LIMIT WITH `TimeGapWall` AND `OSHasMassGap`.

  Serves Wall I (Step 1A.5) of the Delta-to-Proven Architecture.  Written 2026-11-17 (desk agy-r2);
  reduced to its one statement about the lattice measure on 2026-11-21.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES.
    GC3 `grounded_cube_schedule_timeGap_of_crossover`: a composition of three theorems of the
        library.  `CrossoverClusterBridge4D.unboundedCold_of_uvCone_and_betaStar_crossover` turns
        `UVDriftConeOnBetaStar G L` and `NeutralAndFluxCrossoverAtBetaStar G L` into
        `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`;
        `unboundedCold_simultaneous_cold_positive_cube_schedule` (`Q27`) turns that into a schedule
        with `β_lat → +∞`, `swapDefect4D < 1 / 80` and `0 < latVar` on `plaqCubeCellField`;
        `OffDiagTimeGapCarrier4D.carrier_cube_timeGapWall_ball` turns the schedule and the bundle
        `UVTransferAlongColdCubeSchedule` into a limit `S` with `EuclideanFields`, `O(4)`
        invariance, reality on real functions, `TimeGapWall S`, `OSHasMassGap` and a nonzero
        vector orthogonal to the vacuum.

  WHAT IT TAKES AS HYPOTHESES.  All three bundles.  `UVDriftConeOnBetaStar` with
  `NeutralAndFluxCrossoverAtBetaStar` gives `(UNB)`.  `UVTransferAlongColdCubeSchedule` holds `hoffB`,
  `hrot` and `hgap`, and `hgap` is the decay of the two-point form at the rate `Δ` along the
  schedule: the gap of the limit is an input of this statement.  The file proves none of the three.
  `(UNB)` is not proved.  The four-dimensional continuum gap is not proved.

  WHAT WAS REMOVED ON 2026-11-21.  Six declarations that named no object of the lattice theory and
  that no module used: `log79_gt_four`, `physicalGapInv79`, `physicalGapInv79_gt_four_div` and
  `spectral_ratio_decay_of_inv79_pinch` (inequalities of real numbers; the last one read: if
  `0 ≤ μ` and `μ ^ N ≤ 1 / 79` then `μ ^ k ≤ exp (-(log 79 / (N a)) (k a))`, for a free real `μ`);
  `hyperoctJet2D`, `pythagorean_345_hyperoctahedral_jet_anisotropy` (a polynomial identity) and
  `tendsto_const_mul_div_sq_zero` (a limit of real sequences); and
  `su2_2d_torus_haar_partition_and_casimir_gap`, a restatement of
  `AntiphonaMasseySatake.su2_2d_lattice_torus_partition_eq_zeta` (a two-dimensional statement,
  still a theorem there) with two evaluations of `su2CasimirTag2`.
-/
import Aperanton.CrossoverClusterBridge4D
import Aperanton.OffDiagTimeGapCarrier4D
import Aperanton.OffDiagOSWightmanWeld4D
import Aperanton.AntiphonaMasseySatake

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

namespace Aperanton.GroundedCubeScheduleWeld4D

open Set Filter Topology Real MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagWrap Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.OffDiagTimeGap Aperanton.OffDiagOSWightmanWeld4D
open Aperanton.UnboundedCold Aperanton.VerticalCurvatureConstruct Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CrossoverClusterBridge4D

noncomputable section

/-! ### GC3: the weld of the two crossover bundles and the transfer bundle -/

/-- **GC3 (`grounded_cube_schedule_timeGap_of_crossover`).**
A conditional statement.  From `UVDriftConeOnBetaStar G L`, `NeutralAndFluxCrossoverAtBetaStar G L`
and, on every cold cube schedule of positive variance, `UVTransferAlongColdCubeSchedule` (`htransfer`),
there are a schedule `(N_lat, β_lat)`, a subsequence `ν` and a limit `S` of the lattice Schwinger
functions of the cube field `plaqCubeCellField` with:
  1. `Tendsto β_lat atTop atTop` and `swapDefect4D < 1 / 80` at every rung;
  2. `EuclideanFields S`, `O(4)` invariance, and reality on real functions;
  3. `TimeGapWall S`; and
  4. `OSHasMassGap (osDataOfOffDiag hS) Δ` with a nonzero vector orthogonal to the vacuum.
The first two hypotheses give `(UNB)`; the third holds the decay rate `Δ` (`hgap`). -/
theorem grounded_cube_schedule_timeGap_of_crossover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (U_uv : UVDriftConeOnBetaStar G L)
    (X_cross : NeutralAndFluxCrossoverAtBetaStar G L)
    (a_lat : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (x : Aperanton.ClaySpecFieldAlgebra4D.Sym) {R t₀ Δ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (htransfer : ∀ (N_lat : ℕ → ℕ) [hNe : ∀ m : ℕ, NeZero (N_lat m)] (β_lat : ℕ → ℝ),
      (∀ m : ℕ, Even (N_lat m)) →
      Tendsto β_lat atTop atTop →
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop →
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (N_lat m) < 1 / 80) →
      (∀ m : ℕ, 0 < @latVar G _ _ _ _ _ _ _ _
        L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (by intro _; exact hNe m) (a_lat m)
        (plaqCubeCellField L.carrier.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) →
      UVTransferAlongColdCubeSchedule L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos Δ) :
    ∃ (N_lat : ℕ → ℕ) (hNe : ∀ m : ℕ, NeZero (N_lat m)) (β_lat : ℕ → ℝ) (ν : ℕ → ℕ),
      Tendsto β_lat atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (N_lat m) < 1 / 80) ∧
      StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        ∃ C_euc : ℝ,
          EuclideanFields S C_euc 8 ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F) = S n F) ∧
          (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
            (∀ z : SpacetimeN r, (F.1 z).im = 0) → (S r F).im = 0) ∧
          TimeGapWall S ∧
          ∃ hS : OffDiagOSHyp S,
            Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
            ∃ ψ : OSHilbert (osDataOfOffDiag hS),
              inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  have hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    unboundedCold_of_uvCone_and_betaStar_crossover U_uv X_cross
  obtain ⟨N_lat, hNe, β_lat, hEven, _hgt, hβ_tend, _ha0, hIR, hcold, hV⟩ :=
    unboundedCold_simultaneous_cold_positive_cube_schedule L.carrier hU a_lat ha ha_zero x hR ht₀
      hbdd hpos hre htight h2
  haveI : ∀ m : ℕ, NeZero (N_lat m) := hNe
  let U := htransfer N_lat β_lat hEven hβ_tend hIR hcold hV
  obtain ⟨ν, hν, S, _hconv, _hlaws, ho4, hEuc, hreal, hTG, hS, hgapD, hψ⟩ :=
    carrier_cube_timeGapWall_ball L.carrier N_lat hEven a_lat ha ha_zero hIR β_lat
      R hR t₀ ht₀ x.1 x.2.1 hbdd hpos hV U.C₀ U.hC₀ U.hoffB U.hrot U.hΔ U.hgap
  exact ⟨N_lat, hNe, β_lat, ν, hβ_tend, hcold, hν, S, U.C₀ * (2 ^ 16 * Real.pi ^ 4),
    hEuc, ho4, hreal, hTG, hS, hgapD, hψ⟩

end

end Aperanton.GroundedCubeScheduleWeld4D
