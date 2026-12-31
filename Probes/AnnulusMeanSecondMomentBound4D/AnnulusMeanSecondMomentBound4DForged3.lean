/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentBound4D

/-!
# Forged control 3: `Y1` with the continuity of ANOTHER function

`ymExpect4D_sq_sub_const_eq_ballCondExpect_split` asks the function `Φ` to be continuous. Here
the continuity given is that of another function `Ψ`.
-/
set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentBound4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.AnnulusMeanSecondMomentBound4D

noncomputable section

theorem forged3_total_variance_of_a_function_not_known_continuous
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ Ψ : (Link4D (cube4 M) → G) → ℝ} (hΦ_bad : Continuous Ψ)
    (c : ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ (Φ U - c) ^ 2) =
      ymExpect4D G s β (cube4 M) (fun U ↦ (ballCondExpect G s β M R z Φ U - c) ^ 2) +
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (Φ U - ballCondExpect G s β M R z Φ U) ^ 2) :=
  ymExpect4D_sq_sub_const_eq_ballCondExpect_split G hs β (R := R) z (Φ := Φ) hΦ_bad c

end

end Aperanton.AnnulusMeanSecondMomentBound4DForged3
