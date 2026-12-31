import Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D

open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D

#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.tail_sandwich
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.chance_bounds
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.defect_le_of_chance
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.chance_of_margin
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.high_excluded
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.chance_at_high
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.quarter_at_high
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.reading_shift
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.rare_pairs_near_initial
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.throughout_short_stop
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.chance
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.period
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.wide
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.scale
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.reading
#print axioms Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D.pairChance

-- A stricter exponent cannot be read off the proved comparison.
example (t : ℝ) (m : ℕ) (hh : 0.10652 * scale m < reading t m) :
    pairChance t m < Real.exp (-(0.04652 * scale m)) := by
  fail_if_success
    have wrong : pairChance t m < Real.exp (-(0.04653 * scale m)) := chance_at_high t m hh
  exact chance_at_high t m hh
