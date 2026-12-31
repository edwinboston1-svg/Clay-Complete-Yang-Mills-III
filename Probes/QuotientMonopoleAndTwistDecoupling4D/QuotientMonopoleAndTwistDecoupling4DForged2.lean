/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientMonopoleAndTwistDecoupling4D

/-!
# Control `Forged2` for `Aperanton.QuotientMonopoleAndTwistDecoupling4D`

The probe's `K4` with one bent piece: supplies `hoffB_bad` on `L.carrier.wilsonPlaq` at `β_G`
where `quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff` asks for `hoffB_sc` on the
universal-cover action `F_sc.wilsonPlaq` at `β_sc`. Lean must refuse `hoffB_bad` with a single
type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientMonopoleAndTwistDecoupling4DForged2

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D

theorem forged2_quotient_hoffB_transfer_given_quotient_instead_of_cover
    {G_sc G : Type*}
    [iG1 : Group G_sc] [iT1 : TopologicalSpace G_sc] [iTG1 : IsTopologicalGroup G_sc]
    [iC1 : CompactSpace G_sc] [iH1 : T2Space G_sc] [iS1 : SecondCountableTopology G_sc]
    [iM1 : MeasurableSpace G_sc] [iB1 : BorelSpace G_sc]
    [iG2 : Group G] [iT2 : TopologicalSpace G] [iTG2 : IsTopologicalGroup G]
    [iC2 : CompactSpace G] [iH2 : T2Space G] [iS2 : SecondCountableTopology G]
    [iM2 : MeasurableSpace G] [iB2 : BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [iN : ∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G Z_G β_sc Z_sc : ℕ → ℝ)
    {C₀_sc : ℝ} (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_bad : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (Z_G m) (β_G m) (cube4 (N_lat m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 (N_lat m))) k y| ≤
            ε_seq m) :
    1 ≤ C₀_sc + 1 :=
  (@quotient_hoffB_and_schwinger_of_cover_and_siteCorr_diff G_sc G
    iG1 iT1 iTG1 iC1 iH1 iS1 iM1 iB1
    iG2 iT2 iTG2 iC2 iH2 iS2 iM2 iB2
    d_sc F_sc L N_lat iN a_lat hIR β_G Z_G β_sc Z_sc C₀_sc hC₀_sc hoffB_bad
    hsite_diff_ge2).1

end Aperanton.QuotientMonopoleAndTwistDecoupling4DForged2
