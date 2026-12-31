/-
  OptionsForged127.lean -- forgery G127, beside the known answers K50 to K53.

  Row K3 of the Clay spec page's section 65: in a cold box of side `L` the sector of the trivial
  character of THAT box has the weight at least `exp (−ε)`.  Here the box that is cold has another
  side `L'`.

  Expected: refused; LEAN_RC=1, one error, an application type mismatch at the argument `hcold`.
-/
import Aperanton.ColdBoxCompanionSpecs4D

open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs

example {β : ℝ} (hβ : 0 ≤ β) (L L' : ℕ) [NeZero L] [NeZero L'] {ε : ℝ}
    (hcold : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L' ≤ ε) :
    Real.exp (-ε) ≤ weight (secH SU2Group su2FundRep β L su2Twist) 0 :=
  weight_zero_ge_of_cold SU2Group su2FundRep hβ L su2SignTwists hcold
