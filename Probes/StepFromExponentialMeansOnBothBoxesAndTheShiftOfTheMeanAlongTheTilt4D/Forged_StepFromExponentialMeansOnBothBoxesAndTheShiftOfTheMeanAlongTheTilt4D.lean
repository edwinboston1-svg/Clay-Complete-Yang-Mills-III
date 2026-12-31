import Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

/-!
# A forged claim, staked to be refused

`comparison_step_le_of_weight_bounds_and_two_exp_means` called for a budget in which the
logarithm of the exponential mean of the FULL box is taken off twice: `- 2 * Real.log (...)` in
the place of `- Real.log (...)`. Staked before the run: `LEAN_RC=1`, one error (a type mismatch
of the term with the stated bound).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D

example {Ξh Ξf : Type} [MeasurableSpace Ξh] [MeasurableSpace Ξf]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    (μh : Measure Ξh) (μf : Measure Ξf) {Wh Ph Eh : Ξh → ℝ} {Wf Pf Ef : Ξf → ℝ}
    (h1h : ∫ V, Wh V ∂μh = wilsonPartition4D G s y (boxHalf4D N))
    (h1f : ∫ V, Wf V ∂μf = wilsonPartition4D G s y (boxFull4D N))
    (hIh : ∫ V, Ph V ∂μh = wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hIf : ∫ V, Pf V ∂μf = wilsonPartition4D G s y' (boxFull4D (2 * N)))
    {κh κf : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * Wh V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * Wf V ≤ Pf V)
    (hWEh : Integrable (fun V ↦ Real.exp (Eh V) * Wh V) μh)
    (hWEf : Integrable (fun V ↦ Real.exp (Ef V) * Wf V) μf)
    (hJf : 0 < ∫ V, Real.exp (Ef V) * Wf V ∂μf) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (Eh V) * Wh V ∂μh) / ∫ V, Wh V ∂μh) -
        2 * Real.log ((∫ V, Real.exp (Ef V) * Wf V ∂μf) / ∫ V, Wf V ∂μf)) :=
  comparison_step_le_of_weight_bounds_and_two_exp_means hs hy hy' N μh μf h1h h1f hIh hIf
    hup hlo hWEh hWEf hJf
