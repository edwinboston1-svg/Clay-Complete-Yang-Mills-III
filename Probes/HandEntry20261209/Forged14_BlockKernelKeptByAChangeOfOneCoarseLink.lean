import Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D

/- FORGED CONTROL. A false claim that must be rejected: the stapled block kernel claimed to be
   kept by a change of one coarse link. ARGUED at the module's law (`stapledBlockKer_update`):
   the kernel is multiplied by the ratio of the two values of that link's kernel. At the unit
   fine field every stapled path is the unit, the link action at the value `v` is `a s(v)` (the
   sum of `s(v)` over the 192 paths, divided by 192, times `a`) and the normaliser does not
   read `v`, so the ratio is `exp (a (s(g) − s(V ℓ)))`: for the character of the group of the
   unit quaternions, `a > 0`, `g` the unit and `V ℓ` minus the unit it is `exp (4 a)`, not `1`.
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) (ℓ : Link4D Nc)
    (g : G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V := by
  have htrue := stapledBlockKer_update G hs a U V ℓ g
  exact htrue
