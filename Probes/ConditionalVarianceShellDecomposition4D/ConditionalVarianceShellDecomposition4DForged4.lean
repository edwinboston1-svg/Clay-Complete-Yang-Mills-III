/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Forged control 4: `S4` at a radius that may be zero

`ymExpect4D_sq_annulusCondCentred_eq_weighted_shells` asks `1 ≤ R`. Here only `0 ≤ R`.
-/
set_option autoImplicit false

namespace Aperanton.ConditionalVarianceShellDecomposition4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ConditionalVarianceShellDecomposition4D

noncomputable section

theorem forged4_weighted_shells_at_radius_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR_bad : 0 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) (n : ℕ)
    (hcov : M ≤ R + R + n) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2) =
      ∑ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 *
          ymExpect4D G s β (cube4 M)
            (fun U ↦ (ballCondExpect G s β M (R + i) 0 (ψ 0) U -
              ballCondExpect G s β M (R + (i + 1)) 0 (ψ 0) U) ^ 2) +
        ∑ i ∈ Finset.range n, ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + R + i) 0 (ψ 0) U -
            ballCondExpect G s β M (R + R + (i + 1)) 0 (ψ 0) U) ^ 2) :=
  ymExpect4D_sq_annulusCondCentred_eq_weighted_shells G hs β (R := R) hR_bad hψ n hcov

end

end Aperanton.ConditionalVarianceShellDecomposition4DForged4
