import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

/-! Known answers of `ColdTiltTransferBetweenTwoWeightPairs4D`:
CT1 on the function `t ↦ ε t`; CT4 with the direction zero (the defect does not move);
the positivity of a twice-blocked Wilson theory. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

/-- CT1 on the line of slope `ε`. -/
example {ε : ℝ} (hε : 0 ≤ ε) : ε * 1 ≤ ε * 0 + ε :=
  le_add_of_slope_le_under_bar (f := fun t : ℝ ↦ ε * t) (f' := fun _ ↦ ε) (bar := ε + 1)
    (fun t ↦ by
      have h := (hasDerivAt_id' t).const_mul ε
      rw [mul_one] at h
      exact h)
    hε (by show ε * 0 + ε < ε + 1; linarith [mul_zero ε]) (fun _ _ _ ↦ le_rfl)

/-- CT4 with the direction zero. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] {Sh : (Link4D (boxHalf4D L) → G) → ℝ}
    {Sf : (Link4D (boxFull4D L) → G) → ℝ} (hSh : Continuous Sh) (hSf : Continuous Sf) :
    logPairDefect G (fun V ↦ Sh V + 0) (fun V ↦ Sf V + 0) ≤ logPairDefect G Sh Sf + 0 :=
  logPairDefect_le_of_tiltSlope_at_cold G (Rh := fun _ ↦ 0) (Rf := fun _ ↦ 0)
    (bar := logPairDefect G Sh Sf + 1) hSh continuous_const hSf continuous_const le_rfl
    (by linarith) (fun t _ _ ↦ by simp [tiltPairSlope, expMean])

/-- A twice-blocked Wilson theory has positive weights. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a a' β : ℝ) (L : ℕ) [NeZero L]
    (U : Link4D (boxHalf4D L) → G) :
    0 < (blockAlong G hs [a, a'] (wilsonTheory G hs β) L).half U :=
  (posTheory_blockAlong G hs [a, a'] (posTheory_wilsonTheory G hs β) L).1 U
