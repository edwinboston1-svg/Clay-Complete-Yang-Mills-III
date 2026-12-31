/-
  A forged claim against root 1577,
  GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates. STAKED 2026-12-19 BEFORE THE
  RUN: the claim below says that the gauge fixing holds as soon as the own end of an edge is not
  the first end of an edge of rank at most its own. The module holds the hypothesis that the own
  end is neither end of such an edge. The compile is to end with LEAN_RC=1 and one error, a type
  mismatch at the argument `hord`.
-/
import Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem forged_integral_eq_integral_fixOn_of_act {T : Type*} (src tgt : S → T)
    {H : (S → G) → ℝ} {K : ℝ} (hH : Measure.Obs H K)
    (hinv : ∀ (γ : T → G) (u : S → G), H (act src tgt γ u) = H u)
    (own : S → T) (rank : S → ℕ) (A : Finset S)
    (hown : ∀ e ∈ A, (own e = src e ∧ tgt e ≠ src e) ∨ (own e = tgt e ∧ src e ≠ tgt e))
    (hord : ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e →
      own e ≠ src e') :
    ∫ u, H u ∂(Measure.conf (probHaar G)) =
      ∫ u, H (fixOn A u) ∂(Measure.conf (probHaar G)) :=
  integral_eq_integral_fixOn_of_act src tgt hH hinv own rank A hown hord
