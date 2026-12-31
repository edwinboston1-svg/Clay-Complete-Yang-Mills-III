import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open Filter Topology
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 15 (Section 103, BP-X3): Tries to pass `clayComplete_refutes_gff_by_ursell4_and_af_log`
-- (`¬ Tendsto ...`) as a proof that an `M = 18, Δ_φ = 2` power-law GFF matches `Q.jw2_asymptotic_freedom.c_AF`.
theorem forged_powerLaw_gff_matches_clayComplete_af
    (Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) :
    Tendsto
      (fun s : ℝ ↦ s ^ 8 * (Real.log (1 / s)) ^ 2 *
        gffTwoPoint 18 (fun t ↦ 1 * t ^ (-2 * (2 : ℝ))) s)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Q.jw2_asymptotic_freedom.c_AF) :=
  (clayComplete_refutes_gff_by_ursell4_and_af_log Q one_pos).2.1 18 one_pos 2
