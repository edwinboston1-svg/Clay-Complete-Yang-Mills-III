/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

/-!
# Forged control 4: `C4` with the bound under Wilson's measure asked at ONE step only

`annulusMoment_order_two_of_condSecondMoment_decay` asks the bound of the conditional second
moment under Wilson's measure eventually along the schedule. Here it is given at one step `m₀`.
-/
set_option autoImplicit false

namespace Aperanton.TwoPointTruncatedBoundByConditionalVariance4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

noncomputable section

theorem forged4_order_two_moment_from_one_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R C_ann C_span κ δ_uv : ℝ} (a_lat β_lat : ℕ → ℝ) (m₀ : ℕ)
    (hv_bad : ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m₀ ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m₀) (cube4 (N_lat m₀))
          (fun U ↦ (ballCondExpect G s (β_lat m₀) (N_lat m₀) R 0 (plaqCubeCellField s 0) U -
            fieldMean s (β_lat m₀) (cube4 (N_lat m₀)) (plaqCubeCellField s)) ^ 2) ≤
        (c_R * C_ann) ^ 2 * (Nat.factorial 2 : ℝ) * ((R : ℝ)⁻¹) ^ (4 * 2) +
          C_span * Real.exp (-(κ * (R : ℝ)))) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R
            (plaqCubeCellField s) 0 U| ^ 2) ≤
        (c_R * C_ann) ^ 2 * (Nat.factorial 2 : ℝ) * ((R : ℝ)⁻¹) ^ (4 * 2) +
          C_span * Real.exp (-(κ * (R : ℝ))) :=
  annulusMoment_order_two_of_condSecondMoment_decay G hs N_lat a_lat β_lat hv_bad

end

end Aperanton.TwoPointTruncatedBoundByConditionalVariance4DForged4
