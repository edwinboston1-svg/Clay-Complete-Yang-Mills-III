/-
  A forged claim against the module EachZoomOfTheBoxStandsAlone4D. STAKED 2026-12-24 BEFORE THE RUN:
  the claim below says that a step may lose anything under a fifth. The module holds this for
  `21/200` and for no larger number. The compile is to end with LEAN_RC=1 and one error, a type
  mismatch at the term of the claim.
-/
import Aperanton.EachZoomOfTheBoxStandsAlone4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.EachZoom4D

theorem forged_a_fifth {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s s' : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u))
    (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s') :
    Cold s ↔ ∃ c ℓ : ℝ, ℓ < 1 / 5 ∧ ∃ᶠ N : ℕ in atTop,
      swapDefect4D G s 1 (2 * N) ≤ c * swapDefect4D G s' 1 N + ℓ :=
  cold_back_iff hs hs' h
