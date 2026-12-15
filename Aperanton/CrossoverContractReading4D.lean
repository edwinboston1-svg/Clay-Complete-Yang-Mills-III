/-
  Aperanton/CrossoverContractReading4D.lean -- WHAT THE OPEN CONTRACT OF THE CROSSOVER ASKS: IT IS INHABITED
  EXACTLY WHEN EVERY COUPLING OF THE BAND HAS A COLD BOX.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 35 (staked before this module, commit 3a5bef7816).  Seat iii-6f, 2026-11-17.

  A theorem about the contract `CrossoverClusterBridge4D.NeutralAndFluxCrossoverAtBetaStar` of desk
  agy-r2.  It proves no cold box.
    CR1 `band_cold_of_crossover`: from the contract, every coupling of the band has a cold box.
    CR2 `crossover_of_band_cold`: from a cold box at every coupling of the band, the contract, with
        `bcross = fun _ ↦ 0`, `ε_flux = ε_neutral = 8/2800` and `K₀` the uniform side of Q12.
    CR3 `crossover_iff_band_cold`: the equivalence.
    CR4 `unboundedCold_of_uvCone_and_band_cold`: with the contract of the drift cone, (UNB).

  WHAT THIS IS NOT.  A cold box at any coupling of the band.  Either contract.  (UNB).  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CrossoverClusterBridge4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

namespace Aperanton.CrossoverContractReading4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.VerticalCurvatureConstruct Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CrossoverClusterBridge4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

/-- **CR1.** From the contract, every coupling of the band has a cold box: the box of side
`13 ^ K₀ * (64 * N₀)`, with `N₀` the side of the kernel's strong-coupling certificate. -/
theorem band_cold_of_crossover (X : NeutralAndFluxCrossoverAtBetaStar G L) :
    Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ⊆ coldCouplings L.carrier := by
  obtain ⟨S2⟩ := stage2_unconditional_at_strong_threshold L.carrier
  have hall700 := (stage2_implies_compact_window_cold S2).2.1
  intro b hb
  have hNc : 0 < 64 * S2.N_0 := Nat.mul_pos (by decide) S2.hN_0
  have h2 := X.hcrossover_defect b hb (64 * S2.N_0) hNc
  have hbc : X.bcross b ∈ Set.Icc 0 (1 / (430 * (L.repDim : ℝ))) := X.hbcross_in b hb
  have h3 := hall700 (X.bcross b) hbc
  have h4 := X.hε_flux_le
  have h5 := X.hε_neutral_le
  show ∃ N : ℕ, 0 < N ∧ swapDefect4D G L.carrier.wilsonPlaq b N ≤ 1 / 80
  exact ⟨13 ^ X.K₀ * (64 * S2.N_0), Nat.mul_pos (pow_pos (by decide) _) hNc, by linarith⟩

/-- **CR2.** From a cold box at every coupling of the band, the contract. -/
theorem crossover_of_band_cold
    (h : Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ⊆
      coldCouplings L.carrier) :
    Nonempty (NeutralAndFluxCrossoverAtBetaStar G L) := by
  obtain ⟨Nstar, -, hN⟩ := uniform_side_of_isCompact L.carrier isCompact_Icc h
  refine ⟨{
    K₀ := Nstar
    ε_flux := 8 / 2800
    ε_neutral := 8 / 2800
    hε_flux_nn := by norm_num
    hε_flux_le := le_rfl
    hε_neutral_nn := by norm_num
    hε_neutral_le := le_rfl
    bcross := fun _ ↦ 0
    hbcross_in := fun _ _ ↦ ⟨le_rfl, (strongStage2Threshold_pos_and_lt_band G L).1.le⟩
    hcrossover_defect := fun b hb N hNp ↦ ?_ }⟩
  have hside : Nstar ≤ 13 ^ Nstar * N :=
    calc Nstar ≤ 13 ^ Nstar := le_thirteen_pow Nstar
      _ = 13 ^ Nstar * 1 := (mul_one _).symm
      _ ≤ 13 ^ Nstar * N := Nat.mul_le_mul_left _ hNp
  have h700 := hN b hb (13 ^ Nstar * N) hside
  show swapDefect4D G L.carrier.wilsonPlaq b (13 ^ Nstar * N) ≤
    swapDefect4D G L.carrier.wilsonPlaq 0 N + (8 / 2800 + 8 / 2800)
  rw [swapDefect4D_beta_zero]
  linarith

/-- **CR3.** The contract of the crossover is inhabited exactly when every coupling of the band has a
cold box. -/
theorem crossover_iff_band_cold (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) :
    Nonempty (NeutralAndFluxCrossoverAtBetaStar G L) ↔
      Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ⊆
        coldCouplings L.carrier :=
  ⟨fun ⟨X⟩ ↦ band_cold_of_crossover X, crossover_of_band_cold⟩

/-- **CR4.** Wall I at its two open statements: the contract of the drift cone and a cold box at
every coupling of the band give (UNB). -/
theorem unboundedCold_of_uvCone_and_band_cold (U : UVDriftConeOnBetaStar G L)
    (h : Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ⊆
      coldCouplings L.carrier) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨X⟩ := crossover_of_band_cold h
  exact unboundedCold_of_uvCone_and_betaStar_crossover U X

end

end Aperanton.CrossoverContractReading4D

#print axioms Aperanton.CrossoverContractReading4D.band_cold_of_crossover
#print axioms Aperanton.CrossoverContractReading4D.crossover_of_band_cold
#print axioms Aperanton.CrossoverContractReading4D.crossover_iff_band_cold
#print axioms Aperanton.CrossoverContractReading4D.unboundedCold_of_uvCone_and_band_cold
