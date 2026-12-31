import Aperanton.ClayCompleteJaffeWittenTarget4D

/-!
  ClayCompleteJaffeWittenTarget4DProbe2.lean (written 2026-12-01).

  A second positive text for `ClayCompleteJaffeWittenTarget4D`. The first probe keeps four small
  parts of `blueprint_2026_11_18_master_synthesis` (a count, an irrationality, a count, one
  identity of fractions). This text keeps WHOLE the three parts of that statement that bind
  Wilson's measure:

    K-JW-5  the fifth part of its third conjunct: (UNB) for SU(2) GIVEN a rung-3 interface from
            zero whose step grows by a fixed amount;
    K-JW-6  the sixth part of its third conjunct: (UNB) for SU(2) GIVEN the slope bound on the
            band up to `1 / 75` from the last cold coupling on;
    K-JW-7  the fourth part of its second conjunct: the monopole-cube bound under Wilson's
            measure with the adjoint weight.

  Each is the unbent copy of one control (`ClayJWForged16`, `ClayJWForged17`, `ClayJWForged18`).
  Nothing here proves (UNB): K-JW-5 and K-JW-6 are conditional forms, as the library's are.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.ClayCompleteJaffeWittenTarget4DProbe2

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

/-- The scales handed to the master synthesis are `Λ = 1`, `μ_F = 2`, `Q_scale = 4`, `r = 1`. -/
theorem ccjw_one_lt_two : (1 : ℝ) < 2 := by norm_num

/-- The second scale inequality. -/
theorem ccjw_two_lt_four : (2 : ℝ) < 4 := by norm_num

/-- **K-JW-5:** the fifth part of the third conjunct of the master synthesis, kept whole. -/
theorem kat_master_synthesis_rung3_bridge_kept
    (R3 : InterfaceIRung3 (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) 0)
    {δ_step : ℝ} (hδ : 0 < δ_step) (hgrow : ∀ b : ℝ, 0 ≤ b → b + δ_step ≤ R3.step b) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) :=
  (blueprint_2026_11_18_master_synthesis
    su2IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    ccjw_one_lt_two ccjw_two_lt_four one_pos).2.2.1.2.2.2.2.1
    R3 hδ hgrow

/-- **K-JW-6:** the sixth part of the third conjunct of the master synthesis, kept whole. -/
theorem kat_master_synthesis_slope_bridge_kept
    {M : ℕ} {C_slope : ℝ} (hM : 0 < M) (hC : 0 < C_slope)
    (hslope : ∀ (k : ℕ) (β : ℝ),
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf SU2Group
          su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
        1 / 75 →
      Aperanton.Klitys.defectSlope
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
        C_slope * Real.log (2 * ((2 ^ k * M : ℕ) : ℝ))) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (blueprint_2026_11_18_master_synthesis
    su2IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    ccjw_one_lt_two ccjw_two_lt_four one_pos).2.2.1.2.2.2.2.2
    hM hC hslope

/-- **K-JW-7:** the fourth part of the second conjunct of the master synthesis, kept whole. -/
theorem kat_master_synthesis_monopole_peierls_kept {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 4 → ℕ), (∀ μ, 1 ≤ k μ) → ∀ {β : ℝ}, 0 ≤ β →
      ∀ x₀ : Site4D (fun μ ↦ 2 ^ k μ),
        ymExpect4D SU2Group Aperanton.MonopoleFreeOpenCylinder4D.su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ)
            (fun U ↦ Aperanton.MonopoleFreeOpenCylinder4D.monopoleCubeCutoff ε U x₀) ≤
          C * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 16 - ε)) :=
  (blueprint_2026_11_18_master_synthesis
    su2IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    ccjw_one_lt_two ccjw_two_lt_four one_pos).2.1.2.2.2
    (ε := ε) hε

end Aperanton.ClayCompleteJaffeWittenTarget4DProbe2

#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe2.kat_master_synthesis_rung3_bridge_kept
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe2.kat_master_synthesis_slope_bridge_kept
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe2.kat_master_synthesis_monopole_peierls_kept
