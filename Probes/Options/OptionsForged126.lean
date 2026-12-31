/-
  OptionsForged126.lean -- forgery G126, beside the known answers K50 to K53.

  Row K5 of the Clay spec page's section 65: for a BLIND carrier the test sector by sector is the
  full test.  SU(2) with its fundamental character is not blind
  (`CentreFluxSU2Sectors4D.not_blind`).  Here the theorem is applied to the eight twists of SU(2),
  with the law of the SIGN CHANGE (`charPlaq_negOne_mul`) offered where blindness is asked.

  Expected: refused; LEAN_RC=1, one error, an application type mismatch at the argument
  `charPlaq_negOne_mul`.
-/
import Aperanton.ColdBoxCompanionSpecs4D

open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs

example {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (ε : ℝ) :
    SectorwiseCold (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) ε ↔
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ ε :=
  sectorwiseCold_iff_cold_of_blind SU2Group su2FundRep L su2SignTwists charPlaq_negOne_mul hβ ε
