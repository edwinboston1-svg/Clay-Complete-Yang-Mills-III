/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D

/-!
# Control `Forged1` for `Aperanton.QuotientContinuumUniversality4D`

Bends the lattice-coupling positivity hypothesis `0 < β` of
`antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed` to `hβ_bad : 0 ≤ β` (at `β = 0`, `β * β⁻¹ = 0
≠ 1`, so `sheetTamedCoverPlaq` collapses to `s ∘ π_G` without `sheetWeight`). Lean must refuse
`hβ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientContinuumUniversality4DForged1

open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D

theorem forged1_sheetTamed_gibbs_identity_with_nonneg_beta
    {G_sc G : Type*}
    [iG1 : Group G_sc] [iT1 : TopologicalSpace G_sc] [iTG1 : IsTopologicalGroup G_sc]
    [iC1 : CompactSpace G_sc] [iH1 : T2Space G_sc] [iS1 : SecondCountableTopology G_sc]
    [iM1 : MeasurableSpace G_sc] [iB1 : BorelSpace G_sc] [iG2 : Group G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hcent : π_G.ker ≤ Subgroup.center G_sc) [iFin : Fintype π_G.ker]
    (s : G → ℝ) (β : ℝ) (hβ_bad : 0 ≤ β) (α : ℝ) (n : ℕ) [iN : NeZero n]
    (Φ : (Link4D (cube4 (2 * n)) → G_sc) → ℝ) :
    antipodalTwistExpect F_sc π_G hcent s β α n 0 Φ =
      ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s β α) β (cube4 (2 * n)) Φ :=
  (@antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed G_sc G
    iG1 iT1 iTG1 iC1 iH1 iS1 iM1 iB1 iG2 d_sc
    F_sc π_G hcent iFin s β hβ_bad α n iN Φ).2

end Aperanton.QuotientContinuumUniversality4DForged1
