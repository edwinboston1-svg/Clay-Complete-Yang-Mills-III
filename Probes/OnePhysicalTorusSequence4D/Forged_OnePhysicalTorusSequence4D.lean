import Aperanton.OnePhysicalTorusSequence4D

/-!
# A forged claim on OnePhysicalTorusSequence4D

THE CLAIM: the finite-size factor wins at the constant torus sequence K(m) = 0, where the
factor is the constant 17/20 and the normalisation of the cube field grows without bound.  The
module asks m ≤ K(m) at every rung.

STAKED BEFORE THE RUN: one error, a type mismatch at the argument of the growth of K (a proof
of 0 ≤ m where m ≤ 0 is asked).
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.OnePhysicalTorusSequence4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

example (L : IsCompactConnectedSimpleLieGroup G) {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} [NeZero M]
    {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ 0) *
      (1 + |canonicalCubeScale c (twoLoopSpacing ℓ M) m|) ^ p) atTop (𝓝 0) :=
  diagonal_decay L hℓ hc (fun _ ↦ 0) (fun m ↦ Nat.zero_le m) p

end
