import Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

/-!
# A forged claim, staked to be refused

`comparison_step_rpow_law_of_relative_shift` called for the bound `w ^ exp (-κ)`, with the rate
`κ` of the hypothesis itself in the exponent, in the place of `w ^ exp (-κ')` for a `κ' > κ`.
Staked before the run: `LEAN_RC=1`, one error (a type mismatch of the term with the stated
bound).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D (relRate)
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf w κ κ' ū : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + Eh V) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V)
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-swapDefect4D G s y N) ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hū : w ^ Real.exp (-κ') ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < envDefect G (coarseBoltzmann4D G Qh s y) Eh (coarseBoltzmann4D G Qf s y) Ef t →
      1 - Real.exp (-envDefect G (coarseBoltzmann4D G Qh s y) Eh
        (coarseBoltzmann4D G Qf s y) Ef t) ≤ ū →
      2 * tiltMean G (coarseBoltzmann4D G Qh s y) Eh t -
          tiltMean G (coarseBoltzmann4D G Qf s y) Ef t ≤
        κ * relRate (envDefect G (coarseBoltzmann4D G Qh s y) Eh
          (coarseBoltzmann4D G Qf s y) Ef t)) :
    1 - Real.exp (-(swapDefect4D G s y' (2 * N) - (2 * κh - κf))) ≤ w ^ Real.exp (-κ) :=
  comparison_step_rpow_law_of_relative_shift hs hy hy' N hKh hKhn hKf hKfn hQh hQhn hQh0 hQf
    hQfn hQf0 hEhc hEfc hup hlo hw0 hw1 h0 hκ hκ' hū h
