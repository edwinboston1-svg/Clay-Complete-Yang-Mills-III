import Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

/-!
# A forged claim, staked to be refused

`unboundedCold_of_two_deep_step_along_schedule` claimed for a schedule that is only
nondecreasing, `b k ≤ b (k + 1)` at every stage, in the place of a schedule that is unbounded
above. A constant schedule in the cold window is nondecreasing and meets the step along itself,
so the claim would give cold boxes at unbounded couplings from the cold window alone. Staked
before the run: `LEAN_RC=1`, one error (an application type mismatch at the argument on the
schedule).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (J : ℕ → ℕ → ℕ) (b : ℕ → ℝ) {M₀ : ℕ} (hM₀ : 0 < M₀) (hb : ∀ k : ℕ, b k ≤ b (k + 1))
    (hbase : swapDefect4D G C.wilsonPlaq (b 0) M₀ ≤ 1 / 80)
    (hstep : ∀ (k N : ℕ), 32 * M₀ ≤ N →
      swapDefect4D G C.wilsonPlaq (b k) (2 ^ J k N * N) ≤ deepBar (J k N) →
      swapDefect4D G C.wilsonPlaq (b k) (2 * (2 ^ J k N * N)) ≤ deepBar (J k N + 1) →
      swapDefect4D G C.wilsonPlaq (b (k + 1)) (2 * (2 * (2 ^ J k N * N))) ≤ 1 / 45) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_two_deep_step_along_schedule C J b hM₀ hb hbase hstep
