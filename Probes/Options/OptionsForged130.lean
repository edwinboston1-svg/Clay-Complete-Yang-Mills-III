/-
  OptionsForged130.lean -- G130 (the Clay spec page's section 74): K7.4 handed the weighted test
  at ANOTHER side.  `neutral_purity_ge_of_weightedCold` bounds the purity of the trivial sector
  of the box of side `L` from (W) on that box; here (W) is known on the box of side `L'`.
  Expected: REFUSED, one error, an application type mismatch at `hW`.
-/
import Aperanton.ColdBoxWeightedHotEnd4D

open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs

theorem forged130 {β : ℝ} (hβ : 0 ≤ β) (L L' : ℕ) [NeZero L] [NeZero L'] {ε : ℝ}
    (hW : WeightedCold (secH SU2Group su2FundRep β L' su2Twist)
      (secF SU2Group su2FundRep β L' su2Twist) ε) :
    1 - (Fintype.card SU2Twists : ℝ) * ε ≤
      secPurity (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) 0 :=
  neutral_purity_ge_of_weightedCold SU2Group su2FundRep hβ L su2SignTwists hW
