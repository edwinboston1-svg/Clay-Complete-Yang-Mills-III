import Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D

/-!
# A forged claim, staked to be refused

`comparison_step_le_of_energy_bounds_slope_and_curvature` claimed with a quarter of the bound of
the curvature, `w / 4`, in the place of `w / 2`. Staked before the run: `LEAN_RC=1`, one error
(a type mismatch).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung (slice4)
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {Ph Eh : (Link4D (cons4 (2 * N) (slice4 N)) → G) → ℝ}
    {Pf Ef : (Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) → ℝ}
    (hIh : ∫ V, Ph V ∂(linkHaar4D G (cons4 (2 * N) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxHalf4D (2 * (2 * N))))
    (hIf : ∫ V, Pf V ∂(linkHaar4D G (cons4 (2 * (2 * N)) (slice4 N))) =
      wilsonPartition4D G (charPlaq G R) y' (boxFull4D (2 * (2 * N))))
    (hEh : Continuous Eh) (hEf : Continuous Ef) {κh κf w : ℝ}
    (hup : ∀ V, Ph V ≤ Real.exp (κh + Eh V) * wilsonBoltzmann4D (charPlaq G R) y V)
    (hlo : ∀ V, Real.exp (κf + Ef V) * wilsonBoltzmann4D (charPlaq G R) y V ≤ Pf V)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltVar G (wilsonBoltzmann4D (charPlaq G R) y) Eh t -
        tiltVar G (wilsonBoltzmann4D (charPlaq G R) y) Ef t ≤ w) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) y (2 * N) +
        (2 * κh - κf + (2 * ymExpect4D G (charPlaq G R) y (cons4 (2 * N) (slice4 N)) Eh -
          ymExpect4D G (charPlaq G R) y (cons4 (2 * (2 * N)) (slice4 N)) Ef) + w / 4) :=
  comparison_step_le_of_energy_bounds_slope_and_curvature G R hy hy' N hIh hIf hEh hEf hup hlo
    hw
