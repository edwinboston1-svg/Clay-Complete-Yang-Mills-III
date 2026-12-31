/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Forged control 2: `S2` with the continuity of ANOTHER function

`ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments` asks the continuity of `Φ`. Here the
continuity of another function `Ψ` is given.
-/
set_option autoImplicit false

namespace Aperanton.ConditionalVarianceShellDecomposition4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ConditionalVarianceShellDecomposition4D

noncomputable section

theorem forged2_shell_sum_for_a_function_not_known_continuous
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ Ψ : (Link4D (cube4 M) → G) → ℝ} (hΦ_bad : Continuous Ψ) (c : ℝ) (R n : ℕ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M (R + n) z Φ U - c) ^ 2) +
        ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + i) z Φ U -
            ballCondExpect G s β M (R + (i + 1)) z Φ U) ^ 2) :=
  ymExpect4D_sq_ballCondExpect_sub_const_eq_sum_increments G hs β z (Φ := Φ) hΦ_bad c R n

end

end Aperanton.ConditionalVarianceShellDecomposition4DForged2
