/-
  A forged claim against root 1670,
  JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D. STAKED 2026-12-20
  BEFORE THE RUN: the claim below says that the exponential moment holds at the exponent
  `expRate B`. The module holds the exponents `c ≤ expRate B / 2`. The compile is to end with
  LEAN_RC=1 and one error, a type mismatch at the last argument.
-/
import Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

example (hs : Continuous s) (β : ℝ) (r : ℕ) {S : Set Ω} (hS : MeasurableSet S)
    {X : Ω → ℝ} (hX : Measurable X) (hx : ∀ U, 0 ≤ X U) {n : ℕ} (hb : ∀ U, X U ≤ 2 * n)
    {B : ℝ} (hB : 1 ≤ B) (W : Ω)
    (ho : Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ X (patchBallLinks M r 0 u W)) n B) :
    ballCondExpect G s β M r 0 (S.indicator fun U ↦ Real.exp (expRate B * X U)) W ≤
      1 + Real.sqrt 2 :=
  ball_exp_le_of_orders hs β r hS hX hx hb hB W ho (rate_pos hB) le_rfl

end
