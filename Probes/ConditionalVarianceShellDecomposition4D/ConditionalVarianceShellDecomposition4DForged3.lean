/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Forged control 3: `S3` with a ball that is one shell short of the cover

`ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments` asks `M ≤ R + n`. Here only
`M ≤ R + n + 1`.
-/
set_option autoImplicit false

namespace Aperanton.ConditionalVarianceShellDecomposition4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ConditionalVarianceShellDecomposition4D

noncomputable section

theorem forged3_shell_sum_one_shell_short
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (R n : ℕ)
    (hcov_bad : M ≤ R + n + 1) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R z Φ U - ymExpect4D G s β (cube4 M) Φ) ^ 2) =
      ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M (R + i) z Φ U -
          ballCondExpect G s β M (R + (i + 1)) z Φ U) ^ 2) :=
  ymExpect4D_sq_ballCondExpect_sub_mean_eq_sum_increments G hs β z hΦ R n hcov_bad

end

end Aperanton.ConditionalVarianceShellDecomposition4DForged3
