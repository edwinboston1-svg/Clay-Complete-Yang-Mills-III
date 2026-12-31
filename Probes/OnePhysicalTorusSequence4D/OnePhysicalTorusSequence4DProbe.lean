import Aperanton.OnePhysicalTorusSequence4D

/-!
# Known answers for OnePhysicalTorusSequence4D

K1. At the torus sequence K(m) = m the finite-size factor (17/20)^(2^m) times every power of
    the normalisation of the cube field tends to zero.
K2. The same at K(m) = m + 5.
K3. The four scalar statements on one sequence of tori hold the match of the two-point function
    of the cube field with the form of two loops on that sequence.
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

-- K1
example (L : IsCompactConnectedSimpleLieGroup G) {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} [NeZero M]
    {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ m) *
      (1 + |canonicalCubeScale c (twoLoopSpacing ℓ M) m|) ^ p) atTop (𝓝 0) :=
  diagonal_decay L hℓ hc (fun m ↦ m) (fun _ ↦ le_rfl) p

-- K2
example (L : IsCompactConnectedSimpleLieGroup G) {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℕ} [NeZero M]
    {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ (m + 5)) *
      (1 + |canonicalCubeScale c (twoLoopSpacing ℓ M) m|) ^ p) atTop (𝓝 0) :=
  diagonal_decay L hℓ hc (fun m ↦ m + 5) (fun m ↦ Nat.le_add_right m 5) p

-- K3
example (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ) (h : FourScalarBounds L F ℓ M K β) :
    WilsonTwoLoopTwoPointMatch L ℓ M K β :=
  h.2.2.2

end
