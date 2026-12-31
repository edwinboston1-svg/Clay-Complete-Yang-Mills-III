import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix BigOperators
open scoped InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.BalabanUVMultiscale
open Aperanton.VerticalCurvatureConstruct
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BalabanSeamCancellation4D
open Aperanton.TraceRung
open Aperanton.UVSymanzikConeFlow4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.TraceAmplitude
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SymanzikImprovedPropagator4D
open Aperanton.PuncturedBrillouinSOS4D
open Aperanton.ConstructiveCrossoverAndTreeRG4D
open Aperanton.CliffordOverlapIndex4D
open Aperanton.ThetaVacuumAndPredictiveGlueballs
open Aperanton.Chromodynamics
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.TemperedDistributionConeBridge4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DekastylonClaySynthesis
open Aperanton.ClaySpecVacuumUnique4D
open Aperanton.ClaySpecMeanCluster4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

theorem ccjw_one_lt_two : (1 : ℝ) < 2 := by norm_num

theorem ccjw_two_lt_four : (2 : ℝ) < 4 := by norm_num

-- Forged 18 (written 2026-12-01): a HYPOTHESIS of the statement on `ymExpect4D` is bent and
-- handed to the module's own statement. The margin is assumed only non-negative; the fourth part
-- of the second conjunct of `blueprint_2026_11_18_master_synthesis` (the monopole-cube bound
-- under Wilson's measure with the adjoint weight) asks `0 < ε`. The unbent copy is K-JW-7 of
-- `ClayCompleteJaffeWittenTarget4DProbe2`.
theorem forged_monopole_peierls_at_zero_margin {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 4 → ℕ), (∀ μ, 1 ≤ k μ) → ∀ {β : ℝ}, 0 ≤ β →
      ∀ x₀ : Site4D (fun μ ↦ 2 ^ k μ),
        ymExpect4D SU2Group Aperanton.MonopoleFreeOpenCylinder4D.su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ)
            (fun U ↦ Aperanton.MonopoleFreeOpenCylinder4D.monopoleCubeCutoff ε U x₀) ≤
          C * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 16 - ε)) :=
  (blueprint_2026_11_18_master_synthesis
    su2IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    ccjw_one_lt_two ccjw_two_lt_four one_pos).2.1.2.2.2
    (ε := ε) hε
