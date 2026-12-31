import Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D

open Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D

#print axioms Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D.narrower
#print axioms Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D.positive_wave
#print axioms Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D.unit_wave
#print axioms Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D.wilson_wave

open MeasureTheory Aperanton.LatticeGaugeModel4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D

-- Test unit energy on the actual layer. Reject a change to two.
example (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) :
    ∃ v : (Link3D S → SU2Group) → ℝ, energy (sliceHaar3D SU2Group S) v = 1 := by
  obtain ⟨_,v,_,_,_,hn,_,_⟩ := wilson_wave S t
  fail_if_success
    have wrong : energy (sliceHaar3D SU2Group S) v = 2 := hn
  exact ⟨v,hn⟩
