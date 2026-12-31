/-
  A forged claim against root 1673,
  AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D. STAKED 2026-12-20
  BEFORE THE RUN: the claim below says that the moment bounds pass to a variable below
  the SUM of the terms. The module holds a variable below their average. The compile is to
  end with LEAN_RC=1 and one error, a type mismatch at the argument `hle`.
-/
import Aperanton.AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D
open Aperanton.AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D

noncomputable section

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}
    {n : ℕ} {B : ℝ} (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) {R : ℕ} (hR : 0 < R)
    {X : Ω → ℝ} {Xj : Fin R → Ω → ℝ} (hXm : ∀ j, Measurable (Xj j))
    (hx : ∀ j x, 0 ≤ Xj j x) (hb : ∀ j x, Xj j x ≤ 2 * n) (hX0 : ∀ x, 0 ≤ X x)
    (hle : ∀ x, X x ≤ ∑ j : Fin R, Xj j x)
    (ho : ∀ j, Orders μ w (Xj j) n B) : Orders μ w X n B :=
  orders_of_average hw hp hR hXm hx hb hX0 hle ho

end
