/-
  OptionsForged131.lean -- G131 (the Clay spec page's section 74): K8 used as if its hot end began
  at `β = 1`.  `su2_not_weightedCold_hot` gives SOME coupling `β₀` above which the box is not cold
  in the weighted mean; here the proof `1 ≤ 1` is handed where `β₀ ≤ 1` is asked.
  Expected: REFUSED, one error, an application type mismatch at `le_refl 1`.
-/
import Aperanton.ColdBoxWeightedHotEnd4D

open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs

theorem forged131 (L : ℕ) [NeZero L] :
    ¬ WeightedCold (secH SU2Group su2FundRep 1 L su2Twist)
      (secF SU2Group su2FundRep 1 L su2Twist) (1 / 16) :=
  (su2_not_weightedCold_hot L (ε := 1 / 16) (by norm_num)).choose_spec 1 (le_refl (1 : ℝ))
