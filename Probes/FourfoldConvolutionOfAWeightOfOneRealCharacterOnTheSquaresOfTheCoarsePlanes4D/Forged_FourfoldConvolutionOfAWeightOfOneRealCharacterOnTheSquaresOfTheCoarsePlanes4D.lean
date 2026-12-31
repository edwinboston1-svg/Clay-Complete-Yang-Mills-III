import Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D

/-!
# A forged claim on
`FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D`

The closed form of the fourfold convolution of `a + b s` with no hypothesis that the integral
of `s` is zero. The claim is false: the constant function `s = 1` has `s ⋆ s = s`, and the
fourfold convolution of the constant `a + b` is `(a + b) ^ 4`, which is not `a ^ 4 + b ^ 4`.
Staked before the run: the kernel refuses it with one error, an application type mismatch at
the argument where the integral of `s` is asked to be zero.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (hconv)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {κ : ℝ}
    (hss : ∀ x : G, hconv G s s x = κ * s x) (a b : ℝ) (x : G) :
    conv4 (fun g : G ↦ a + b * s g) x = a ^ 4 + b ^ 4 * κ ^ 3 * s x :=
  conv4_affine hs hss hs a b x
