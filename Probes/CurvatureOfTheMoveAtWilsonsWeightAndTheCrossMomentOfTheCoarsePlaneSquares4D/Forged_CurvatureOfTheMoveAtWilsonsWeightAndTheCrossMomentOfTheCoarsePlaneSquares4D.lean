import Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D

/-!
# A forged claim on
`CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D`

The quarter of the cross moment claimed with the sum over the squares of the coarse planes in
the place of the function that the translations leave. The module asks a function `H` with
`H (shiftConfig v U) = H U` at every site `v`; the sum over the squares of the coarse planes is
left by the translations by doubled sites only. The claim is false: at the setting `β = 0`,
for `f = g` continuous of Haar integral zero and not zero, two different fine squares are not
correlated, so both means are the number of the squares of the coarse planes times the Haar
integral of `f²`, and the claim would make that number a quarter of itself.
Staked before the run: the kernel refuses it with one error, an application type mismatch at
the argument that says that the translations leave the function (the invariance of `plaqSum g`
given where the invariance of `coarsePlaneSum Nc g` is expected).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
open Aperanton.CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D
open Aperanton.Klitys (plaqSum)
open Aperanton.Peristrophe (shiftConfig)

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hS : ∀ (v : Site4D Nf) (U : Link4D Nf → G), plaqSum g (shiftConfig v U) = plaqSum g U) :
    ymExpect4D G s β Nf (fun U ↦ coarsePlaneSum Nc f U * coarsePlaneSum Nc g U) =
      ymExpect4D G s β Nf (fun U ↦ plaqSum f U * coarsePlaneSum Nc g U) / 4 :=
  ymExpect4D_coarsePlaneSum_mul hNf hs β hf (continuous_coarsePlaneSum hg) hS
