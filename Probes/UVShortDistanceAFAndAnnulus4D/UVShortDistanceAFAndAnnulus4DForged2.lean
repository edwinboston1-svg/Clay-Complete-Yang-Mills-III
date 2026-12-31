/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D

/-!
# Forged Probe 2: Missing `(R : ℝ) ^ 4` Scaling in `ymExpect4D` Sub-Exponential MGF (`LEAN_RC=1`)

Hands `hmgf_bad` on `ymExpect4D` omitting the `(R : ℝ) ^ 4` dimension-4 scaling factor to
`hann_uv_of_subexp_mgf_and_largeField_event` (must fail with a type mismatch at `hmgf_bad`).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D

theorem forged2_missing_R4_in_ymExpect4D_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R C_ann₀ M_mgf C_lf κ δ_uv : ℝ}
    (hcR : 0 < c_R) (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (a_lat β_lat : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (N_lat m)) → G))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hmgf_bad : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp ((c_R * C_ann₀)⁻¹ *
            |annulusCondCentred G s (β_lat m) (N_lat m) R (plaqCubeCellField s) 0 U|))) ≤ M_mgf)
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤ C_lf * Real.exp (-(κ * (R : ℝ)))) :
    let C_ann := M_mgf * C_ann₀
    1 ≤ C_ann ∧
    ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
        ymExpect4D G s (β_lat m) (cube4 (N_lat m))
            (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R
              (plaqCubeCellField s) 0 U| ^ k) ≤
          (c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(κ * (R : ℝ))) :=
  hann_uv_of_subexp_mgf_and_largeField_event G hs habs hs1 N_lat hcR hC₀ hM_mgf
    a_lat β_lat G_good hG_meas hmgf_bad hlf
