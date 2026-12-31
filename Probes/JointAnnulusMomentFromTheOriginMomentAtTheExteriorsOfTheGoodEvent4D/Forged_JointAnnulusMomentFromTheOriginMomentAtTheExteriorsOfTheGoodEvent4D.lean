/-
  A forged claim against root 1634,
  JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D. STAKED 2026-12-20
  BEFORE THE RUN: the claim below says that the bound at every exterior of the larger ball
  follows when the set `T` is contained in the event `A`. The module holds the hypothesis
  `A ⊆ T`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at the argument
  `hTA`.
-/
import Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.JointAnnulusMomentFromTheOriginMomentAtTheExteriorsOfTheGoodEvent4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

example (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R) {A T : Set Ω}
    (hA : MeasurableSet A) (hTA : T ⊆ A)
    (hT : ∀ (U : Ω) (u : Subtype (ballLinkPred M r 0) → G),
      patchBallLinks M r 0 u U ∈ T ↔ U ∈ T)
    {E : Ω → ℝ} (hE : Continuous E) (hE0 : ∀ U, 0 ≤ E U) {C : ℝ} (hC : 0 ≤ C)
    (hgood : ∀ U ∈ T, ballCondExpect G s β M r 0 (A.indicator E) U ≤ C) (W : Ω) :
    ballCondExpect G s β M R 0 (A.indicator E) W ≤ C :=
  ball_le_of_bound_at_the_exteriors_of_the_event hs β hr hA hTA hT hE hE0 hC hgood W

end
