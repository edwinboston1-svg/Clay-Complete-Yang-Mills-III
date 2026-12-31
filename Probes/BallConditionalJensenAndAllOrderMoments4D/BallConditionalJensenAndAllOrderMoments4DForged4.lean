/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallConditionalJensenAndAllOrderMoments4D

/-!
# Forged control 4: `J4` with the moment bound under Wilson's measure asked at fewer radii

`faithful_annulusMoments_of_ballCondExpect_moments` asks the moment bound of the centred
conditional expectation at every radius `1 ≤ R` of the window. Here it is given only at the
radii `2 ≤ R`.

The control staked first for this slot (the bound at the radius `2 * R` in the place of `R`)
stopped on a timeout of the unifier, not on a type mismatch, so as written it tested nothing; it
is replaced by this one.
-/
set_option autoImplicit false

namespace Aperanton.BallConditionalJensenAndAllOrderMoments4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

noncomputable section

theorem forged4_annulus_moments_from_fewer_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann δ_uv : ℝ} {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hκ_bad : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        2 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
                (plaqCubeCellField F.wilsonPlaq)| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))) :=
  faithful_annulusMoments_of_ballCondExpect_moments F K β_lat hκ_bad

end

end Aperanton.BallConditionalJensenAndAllOrderMoments4DForged4
