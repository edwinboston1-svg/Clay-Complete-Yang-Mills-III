/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallConditionalTowerLaw4D

/-!
# Forged control 2: `W2` from a null MEAN

`eq_zero_of_ymExpect4D_sq_eq_zero` asks the Wilson expectation of the SQUARE of the function to
be `0`. Here only the expectation of the function is `0`: a bent hypothesis on `ymExpect4D`.
-/
set_option autoImplicit false

namespace Aperanton.NestedBallConditionalTowerLaw4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D

noncomputable section

theorem forged2_zero_from_a_null_mean
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {D : (Link4D N → G) → ℝ} (hD : Continuous D)
    (h0_bad : ymExpect4D G s β N (fun U ↦ D U) = 0) (U : Link4D N → G) : D U = 0 :=
  eq_zero_of_ymExpect4D_sq_eq_zero G hs β N (D := D) hD h0_bad U

end

end Aperanton.NestedBallConditionalTowerLaw4DForged2
