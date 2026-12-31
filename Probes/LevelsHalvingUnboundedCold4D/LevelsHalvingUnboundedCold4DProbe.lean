import Aperanton.LevelsHalvingUnboundedCold4D

/-! Known answers of `LevelsHalvingUnboundedCold4D`:
LH0 for the constant function `1/2` with `γ = 0` on `[0, 1]` (the answer `(1/2)² ≤ 1/2` is true
by hand); `levelsHalve_self` into LH1 at one coupling, which is the classical
`normTrace (2n) ≤ normTrace n`. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
open Aperanton.LevelsHalvingUnboundedCold4D

/-- LH0 for the constant `1/2`, `γ = 0`, on `[0, 1]`. -/
example : ((1 : ℝ) / 2) ^ 2 ≤ 1 / 2 :=
  sq_le_of_oneSided_rate (q := fun _ ↦ (1 : ℝ) / 2) (q' := fun _ ↦ (0 : ℝ))
    (β₀ := 0) (β₁ := 1) (γ := 0) zero_le_one
    (by rw [zero_mul]; exact Real.log_nonneg one_le_two)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun b _ ↦ hasDerivAt_const b _) (fun _ _ ↦ by simp)

/-- `levelsHalve_self` into LH1: at one coupling the trace at the doubled time is at most the
    trace at the time. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (K n : ℕ) :
    normTrace G M R β K (2 * n) ≤ normTrace G M R β K n :=
  normTrace_double_le_of_levelsHalve G M R (levelsHalve_self G M R hβ K) n
