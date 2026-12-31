import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Filter Topology
open Aperanton
open Aperanton.ClayMillenniumSpec4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 7 (Section 66.3 & CP-7b): Tries to pass `lambdaYM_unique_and_twoLoop_ratio` (`¬ Tendsto ...`)
-- as `2 * jw2.Λ_YM` satisfying the same constant-term two-loop asymptotic as `jw2.Λ_YM`.
theorem forged_rescaled_two_lambdaYM
    (core : GroundedYangMills4DCore SU3Group su3IsCompactConnectedSimpleLieGroup)
    (jw2 : ShortDistanceAsymptoticFreedomClause4D SU3Group su3IsCompactConnectedSimpleLieGroup core) :
    Tendsto
      (fun m : ℕ ↦
        core.β_lat m -
          oneLoopBetaSlope4D SU3Group su3IsCompactConnectedSimpleLieGroup *
            Real.log (1 / ((2 * jw2.Λ_YM) * core.a_lat m)) -
          oneLoopBetaSlope4D SU3Group su3IsCompactConnectedSimpleLieGroup *
            (Hyperbaino.ymBeta1 (su3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (su3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / ((2 * jw2.Λ_YM) * core.a_lat m))))
      atTop (𝓝 0) :=
  (lambdaYM_unique_and_twoLoop_ratio jw2).2.2
