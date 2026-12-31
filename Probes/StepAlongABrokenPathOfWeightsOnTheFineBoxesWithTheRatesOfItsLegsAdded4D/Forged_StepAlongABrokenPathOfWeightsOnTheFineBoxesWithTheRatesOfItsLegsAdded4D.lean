import Aperanton.StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D

/-!
# A forged claim, staked to be refused

`weightPath_mix_leg` with the rate of the leg dropped: a path of the rate `κ` that goes on by a
segment of the rate `κ'` claimed to have the rate `κ` still, in the place of `κ + κ'`. Staked
before the run: `LEAN_RC=1`, one error (a type mismatch of the term with the stated path).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : ℕ) [NeZero N]
    {Ph : (Link4D (boxHalf4D (2 * N)) → G) → ℝ} {Pf : (Link4D (boxFull4D (2 * N)) → G) → ℝ}
    {κ κ' u τ du dτ : ℝ}
    (hpath : WeightPath G Ph Pf κ
      (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s u τ)
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s u τ))
    (hκ' : 0 ≤ κ')
    (hleg : LegRate G (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s u τ)
      (mixEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s du dτ)
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s u τ)
      (mixEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s du dτ) κ') :
    WeightPath G Ph Pf κ
      (mixWeight G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s (u + du) (τ + dτ))
      (mixWeight G (boxFull4D N) (Nf := boxFull4D (2 * N)) s (u + du) (τ + dτ)) :=
  weightPath_mix_leg G hs N hpath hκ' hleg
